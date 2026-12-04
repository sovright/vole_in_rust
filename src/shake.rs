//! Pure-Rust Keccak-f[1600] and SHAKE128 / SHAKE256 incremental XOF.

const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

#[inline]
pub fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &RC {
        let mut bc = [0u64; 5];
        for i in 0..5 {
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        }
        for i in 0..5 {
            let t = bc[(i + 4) % 5] ^ bc[(i + 1) % 5].rotate_left(1);
            for j in (0..25).step_by(5) {
                st[j + i] ^= t;
            }
        }

        let mut t = st[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = st[j];
            st[j] = t.rotate_left(RHO[i]);
            t = tmp;
        }

        for j in (0..25).step_by(5) {
            for i in 0..5 {
                bc[i] = st[j + i];
            }
            for i in 0..5 {
                st[j + i] ^= (!bc[(i + 1) % 5]) & bc[(i + 2) % 5];
            }
        }

        st[0] ^= rc;
    }
}

/// Incremental SHAKE128 or SHAKE256 sponge.
#[derive(Clone)]
pub struct Shake {
    state: [u64; 25],
    rate: usize,
    pos: usize,
    squeezing: bool,
}

impl Shake {
    pub const fn new_128() -> Self {
        Self {
            state: [0u64; 25],
            rate: 168,
            pos: 0,
            squeezing: false,
        }
    }

    pub const fn new_256() -> Self {
        Self {
            state: [0u64; 25],
            rate: 136,
            pos: 0,
            squeezing: false,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        debug_assert!(!self.squeezing);
        while !data.is_empty() {
            let take = data.len().min(self.rate - self.pos);
            for (i, &b) in data[..take].iter().enumerate() {
                let p = self.pos + i;
                self.state[p / 8] ^= (b as u64) << (8 * (p % 8));
            }
            self.pos += take;
            data = &data[take..];
            if self.pos == self.rate {
                keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }
    }

    #[inline]
    pub fn update_byte(&mut self, b: u8) {
        self.update(&[b]);
    }

    pub fn finalize_xof(&mut self) {
        if !self.squeezing {
            self.state[self.pos / 8] ^= 0x1fu64 << (8 * (self.pos % 8));
            let last = self.rate - 1;
            self.state[last / 8] ^= 0x80u64 << (8 * (last % 8));
            keccak_f1600(&mut self.state);
            self.pos = 0;
            self.squeezing = true;
        }
    }

    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        self.finalize_xof();
        while !out.is_empty() {
            if self.pos == self.rate {
                keccak_f1600(&mut self.state);
                self.pos = 0;
            }
            let take = out.len().min(self.rate - self.pos);
            for (i, dst) in out[..take].iter_mut().enumerate() {
                let p = self.pos + i;
                *dst = (self.state[p / 8] >> (8 * (p % 8))) as u8;
            }
            self.pos += take;
            out = &mut out[take..];
        }
    }

    pub fn finalize_into(mut self, out: &mut [u8]) {
        self.squeeze(out);
    }

    pub fn finalize_array<const N: usize>(mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.squeeze(&mut out);
        out
    }
}
