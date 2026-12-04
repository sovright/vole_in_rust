//! FAEST v3 One-Tree Batched All-But-One Vector Commitment (BAVC) for 128f:
//! `secpar = 128`, `TAU = 17`, `DELTA_BITS = 120`, `T_OPEN = 105`, `prg = aes_ctr`, `leaf_hash = aes_ctr`.

use crate::aes_prg::aes_ctr_prg_blocks;
use crate::crt_tables::{DELTA_BITS, MAX_K, MIN_K, NUM_MAX_K, NUM_MIN_K, SECPAR_BYTES, TAU};
use crate::shake::Shake;

pub const BATCH_VEC_LONG_LEN: usize = 1 << MAX_K; // 256
pub const BATCH_VEC_SHORT_LEN: usize = 1 << MIN_K; // 128
pub const COMMIT_LEAVES: usize = NUM_MAX_K * BATCH_VEC_LONG_LEN + NUM_MIN_K * BATCH_VEC_SHORT_LEN; // 2304
pub const COMMIT_NODES: usize = 2 * COMMIT_LEAVES - 1; // 4607
pub const LEAF_HASH_LEN: usize = 2 * SECPAR_BYTES; // 32
pub const OPENING_SEEDS_THRESHOLD: usize = 105;
pub const OPEN_SIZE: usize = TAU * LEAF_HASH_LEN + OPENING_SEEDS_THRESHOLD * SECPAR_BYTES; // 2224

#[inline]
pub const fn vec_k(vec_index: usize) -> usize {
    if vec_index < NUM_MAX_K {
        MAX_K
    } else {
        MIN_K
    }
}

#[inline]
pub const fn vec_len(vec_index: usize) -> usize {
    1 << vec_k(vec_index)
}

#[inline]
pub const fn batch_vec_pos_in_tree(vec_index: usize, leaf_index: usize) -> usize {
    let start_of_leaves = COMMIT_LEAVES - 1;
    if leaf_index < BATCH_VEC_SHORT_LEN {
        start_of_leaves + TAU * leaf_index + vec_index
    } else {
        start_of_leaves + NUM_MIN_K * BATCH_VEC_SHORT_LEN + NUM_MAX_K * leaf_index + vec_index
    }
}

#[inline]
pub const fn batch_vec_hash_pos_in_output(vec_index: usize, leaf_index: usize) -> usize {
    if vec_index < NUM_MAX_K {
        vec_index * BATCH_VEC_LONG_LEN + leaf_index
    } else {
        NUM_MAX_K * BATCH_VEC_LONG_LEN + (vec_index - NUM_MAX_K) * BATCH_VEC_SHORT_LEN + leaf_index
    }
}

/// Prover BAVC commit: expands the one-tree from `seed` and `iv`.
/// Produces:
/// - `tree`: `COMMIT_NODES` 16-byte nodes
/// - `leaves`: `COMMIT_LEAVES` 16-byte leaf keys (unpermuted, grouped by vector `0..TAU`)
/// - `hashed_leaves`: `COMMIT_LEAVES` 32-byte leaf hashes (grouped by vector `0..TAU`)
pub fn bavc_commit(
    seed: &[u8; 16],
    iv: &[u8; 16],
) -> (Vec<[u8; 16]>, Vec<[u8; 16]>, Vec<[u8; LEAF_HASH_LEN]>) {
    let mut tree = vec![[0u8; 16]; COMMIT_NODES];
    tree[0] = *seed;

    for p in 0..(COMMIT_LEAVES - 1) {
        let mut children = [[0u8; 16]; 2];
        aes_ctr_prg_blocks(&tree[p], iv, p as u32, 0, &mut children);
        tree[2 * p + 1] = children[0];
        tree[2 * p + 2] = children[1];
    }

    let mut leaves = vec![[0u8; 16]; COMMIT_LEAVES];
    let mut hashed_leaves = vec![[0u8; LEAF_HASH_LEN]; COMMIT_LEAVES];

    let mut out_offset = 0;
    for vec_index in 0..TAU {
        let tweak = (vec_index + COMMIT_LEAVES - 1) as u32;
        let len = vec_len(vec_index);
        for leaf_index in 0..len {
            let key = tree[batch_vec_pos_in_tree(vec_index, leaf_index)];
            let mut h_blocks = [[0u8; 16]; 2];
            aes_ctr_prg_blocks(&key, iv, tweak, 0, &mut h_blocks);
            leaves[out_offset + leaf_index] = key;
            hashed_leaves[out_offset + leaf_index][0..16].copy_from_slice(&h_blocks[0]);
            hashed_leaves[out_offset + leaf_index][16..32].copy_from_slice(&h_blocks[1]);
        }
        out_offset += len;
    }

    (tree, leaves, hashed_leaves)
}

/// Hash all `hashed_leaves` into the 32-byte commitment check `com` (FAEST `hash_hashed_leaves`).
pub fn hash_hashed_leaves(hashed_leaves: &[[u8; LEAF_HASH_LEN]]) -> [u8; 32] {
    let mut outer = Shake::new_128();
    let mut offset = 0;
    for vec_index in 0..TAU {
        let len = vec_len(vec_index);
        let mut inner = Shake::new_128();
        for h in &hashed_leaves[offset..offset + len] {
            inner.update(h);
        }
        inner.update_byte(1);
        let tree_hash: [u8; 32] = inner.finalize_array();
        outer.update(&tree_hash);
        offset += len;
    }
    outer.update_byte(1);
    outer.finalize_array()
}

/// Parse `delta` (120 bits in little-endian byte order) into `TAU` leaf indices.
pub fn parse_delta_indices(delta: &[u8; 16]) -> [usize; TAU] {
    let mut out = [0usize; TAU];
    let mut bit_off = 0;
    for vec_index in 0..TAU {
        let depth = vec_k(vec_index);
        let mut idx = 0usize;
        for d in (0..depth).rev() {
            let b = (delta[(bit_off + d) / 8] >> ((bit_off + d) % 8)) & 1;
            idx = (idx << 1) | (b as usize);
        }
        out[vec_index] = idx;
        bit_off += depth;
    }
    debug_assert_eq!(bit_off, DELTA_BITS);
    out
}

/// Try to open the BAVC at `delta`. Returns `true` on success and writes `OPEN_SIZE` bytes to `opening`.
pub fn bavc_open(
    tree: &[[u8; 16]],
    hashed_leaves: &[[u8; LEAF_HASH_LEN]],
    delta: &[u8; 16],
    opening: &mut [u8; OPEN_SIZE],
) -> bool {
    let mut dont_reveal = vec![false; COMMIT_NODES];
    let delta_parsed = parse_delta_indices(delta);
    let mut num_hidden_nodes = 0usize;

    for (vec_index, &delta_i) in delta_parsed.iter().enumerate() {
        let mut pos = batch_vec_pos_in_tree(vec_index, delta_i);
        dont_reveal[pos] = true;
        num_hidden_nodes += 1;
        while pos > 0 && !dont_reveal[(pos - 1) / 2] {
            pos = (pos - 1) / 2;
            dont_reveal[pos] = true;
            num_hidden_nodes += 1;
        }
    }

    if num_hidden_nodes - 2 * TAU + 1 > OPENING_SEEDS_THRESHOLD {
        return false;
    }

    let mut written = 0usize;
    for (vec_index, &delta_i) in delta_parsed.iter().enumerate() {
        let hash_pos = batch_vec_hash_pos_in_output(vec_index, delta_i);
        opening[written..written + LEAF_HASH_LEN].copy_from_slice(&hashed_leaves[hash_pos]);
        written += LEAF_HASH_LEN;
    }

    for i in (0..(COMMIT_NODES - COMMIT_LEAVES)).rev() {
        let left = dont_reveal[2 * i + 1];
        let right = dont_reveal[2 * i + 2];
        dont_reveal[i] = left || right;
        if left ^ right {
            let reveal_child = 2 * i + 1 + usize::from(left);
            opening[written..written + SECPAR_BYTES].copy_from_slice(&tree[reveal_child]);
            written += SECPAR_BYTES;
        }
    }

    opening[written..].fill(0);
    true
}

/// Verifier BAVC reconstruct. Returns `None` if the opening is malformed.
/// On success, returns `(leaves, hashed_leaves)` where for each `vec_index`,
/// `leaves[offset + delta_i]` is zeroed (unknown) and `hashed_leaves` has all `COMMIT_LEAVES` hashes.
pub fn bavc_verify(
    iv: &[u8; 16],
    opening: &[u8; OPEN_SIZE],
    delta: &[u8; 16],
) -> Option<(Vec<[u8; 16]>, Vec<[u8; LEAF_HASH_LEN]>)> {
    let delta_parsed = parse_delta_indices(delta);
    let mut tree = vec![[0u8; 16]; COMMIT_NODES];
    let mut seed_in_opening = vec![false; COMMIT_NODES];
    let mut dont_reveal = vec![false; COMMIT_NODES];

    for (vec_index, &delta_i) in delta_parsed.iter().enumerate() {
        dont_reveal[batch_vec_pos_in_tree(vec_index, delta_i)] = true;
    }

    let mut opening_pos = TAU * LEAF_HASH_LEN;
    for i in (0..(COMMIT_LEAVES - 1)).rev() {
        let left = dont_reveal[2 * i + 1];
        let right = dont_reveal[2 * i + 2];
        dont_reveal[i] = left || right;
        if left ^ right {
            if opening_pos + SECPAR_BYTES > OPEN_SIZE {
                return None;
            }
            let reveal_child = 2 * i + 1 + usize::from(left);
            seed_in_opening[reveal_child] = true;
            tree[reveal_child].copy_from_slice(&opening[opening_pos..opening_pos + SECPAR_BYTES]);
            opening_pos += SECPAR_BYTES;
        }
    }

    // Remaining padding bytes must be zero.
    if opening[opening_pos..].iter().any(|&b| b != 0) {
        return None;
    }

    // Expand tree top-down, skipping nodes already filled from opening.
    // Note: tree[0] is never known; start from p = 1.
    for p in 1..(COMMIT_LEAVES - 1) {
        let mut children = [[0u8; 16]; 2];
        aes_ctr_prg_blocks(&tree[p], iv, p as u32, 0, &mut children);
        if !seed_in_opening[2 * p + 1] {
            tree[2 * p + 1] = children[0];
        }
        if !seed_in_opening[2 * p + 2] {
            tree[2 * p + 2] = children[1];
        }
    }

    let mut leaves = vec![[0u8; 16]; COMMIT_LEAVES];
    let mut hashed_leaves = vec![[0u8; LEAF_HASH_LEN]; COMMIT_LEAVES];

    let mut out_offset = 0;
    for vec_index in 0..TAU {
        let tweak = (vec_index + COMMIT_LEAVES - 1) as u32;
        let len = vec_len(vec_index);
        let delta_i = delta_parsed[vec_index];
        for leaf_index in 0..len {
            if leaf_index == delta_i {
                leaves[out_offset + leaf_index] = [0u8; 16];
                hashed_leaves[out_offset + leaf_index].copy_from_slice(
                    &opening[vec_index * LEAF_HASH_LEN..(vec_index + 1) * LEAF_HASH_LEN],
                );
            } else {
                let key = tree[batch_vec_pos_in_tree(vec_index, leaf_index)];
                let mut h_blocks = [[0u8; 16]; 2];
                aes_ctr_prg_blocks(&key, iv, tweak, 0, &mut h_blocks);
                leaves[out_offset + leaf_index] = key;
                hashed_leaves[out_offset + leaf_index][0..16].copy_from_slice(&h_blocks[0]);
                hashed_leaves[out_offset + leaf_index][16..32].copy_from_slice(&h_blocks[1]);
            }
        }
        out_offset += len;
    }

    Some((leaves, hashed_leaves))
}

/// Grind `ctr` until `H_2^3(... || ctr)` has 8 trailing zero bits AND `bavc_open` succeeds.
pub fn grind_and_open(
    tree: &[[u8; 16]],
    hashed_leaves: &[[u8; LEAF_HASH_LEN]],
    base_hasher: &Shake,
    delta_out: &mut [u8; 16],
    opening_out: &mut [u8; OPEN_SIZE],
) -> Option<u32> {
    for counter in 0u32..=u32::MAX {
        let mut h = base_hasher.clone();
        let mut suffix = [0u8; 5];
        suffix[0..4].copy_from_slice(&counter.to_le_bytes());
        suffix[4] = 8 + 3; // H_2^3
        h.update(&suffix);
        let delta: [u8; 16] = h.finalize_array();

        // Check that top W_GRIND = 8 bits (last byte) are zero.
        if delta[15] != 0 {
            continue;
        }

        if bavc_open(tree, hashed_leaves, &delta, opening_out) {
            *delta_out = delta;
            return Some(counter);
        }
    }
    None
}
