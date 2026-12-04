//! FAEST AES-128-CTR PRG (`aes_ctr_prg<s128>`).

use aes::cipher::{BlockEncrypt, KeyInit};
use aes::{Aes128, Block};

/// Generate `out.len()` 16-byte blocks using FAEST's AES-128-CTR PRG:
/// block `j` is `AES128_Enc(key, iv +32 [counter + j, 0, 0, tweak])`.
#[inline]
pub fn aes_ctr_prg_blocks(
    key: &[u8; 16],
    iv: &[u8; 16],
    tweak: u32,
    start_counter: u32,
    out: &mut [[u8; 16]],
) {
    let cipher = Aes128::new(key.into());
    let iv0 = u32::from_le_bytes(iv[0..4].try_into().unwrap());
    let iv1 = u32::from_le_bytes(iv[4..8].try_into().unwrap());
    let iv2 = u32::from_le_bytes(iv[8..12].try_into().unwrap());
    let iv3 = u32::from_le_bytes(iv[12..16].try_into().unwrap()).wrapping_add(tweak);

    let mut blk_bytes = [0u8; 16];
    blk_bytes[4..8].copy_from_slice(&iv1.to_le_bytes());
    blk_bytes[8..12].copy_from_slice(&iv2.to_le_bytes());
    blk_bytes[12..16].copy_from_slice(&iv3.to_le_bytes());

    for (j, dst) in out.iter_mut().enumerate() {
        let c = iv0.wrapping_add(start_counter.wrapping_add(j as u32));
        blk_bytes[0..4].copy_from_slice(&c.to_le_bytes());
        let mut block = Block::from(blk_bytes);
        cipher.encrypt_block(&mut block);
        dst.copy_from_slice(&block);
    }
}

/// Generate `out.len()` bytes (must be a multiple of 16) using FAEST's AES-128-CTR PRG.
#[inline]
pub fn aes_ctr_prg_bytes(key: &[u8; 16], iv: &[u8; 16], tweak: u32, out: &mut [u8]) {
    debug_assert_eq!(out.len() % 16, 0);
    let cipher = Aes128::new(key.into());
    let iv0 = u32::from_le_bytes(iv[0..4].try_into().unwrap());
    let iv1 = u32::from_le_bytes(iv[4..8].try_into().unwrap());
    let iv2 = u32::from_le_bytes(iv[8..12].try_into().unwrap());
    let iv3 = u32::from_le_bytes(iv[12..16].try_into().unwrap()).wrapping_add(tweak);

    let mut blk_bytes = [0u8; 16];
    blk_bytes[4..8].copy_from_slice(&iv1.to_le_bytes());
    blk_bytes[8..12].copy_from_slice(&iv2.to_le_bytes());
    blk_bytes[12..16].copy_from_slice(&iv3.to_le_bytes());

    for (j, chunk) in out.chunks_exact_mut(16).enumerate() {
        let c = iv0.wrapping_add(j as u32);
        blk_bytes[0..4].copy_from_slice(&c.to_le_bytes());
        let mut block = Block::from(blk_bytes);
        cipher.encrypt_block(&mut block);
        chunk.copy_from_slice(&block);
    }
}
