//! Hashers for tables whose keys are small, or are hashes already, and that nothing untrusted
//! can flood.

use std::hash::{BuildHasherDefault, Hasher};

use dashmap::DashMap;

use crate::ast::Ud;

/// Multiplicative hasher (as in rustc's FxHash): far cheaper than SipHash for small keys, and
/// nothing in the analyses needs DoS resistance.
#[derive(Default)]
pub struct FxHasher(u64);

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(*b as u64);
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

pub type FxBuild = BuildHasherDefault<FxHasher>;

/// For `Ud` keys. A `Ud` is a SipHash of the name plus its first character, so its first field
/// is already uniformly distributed and hashing it again is wasted work.
#[derive(Default)]
pub struct UdHasher(u64);

impl Hasher for UdHasher {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ *b as u64;
        }
    }
    fn write_usize(&mut self, n: usize) {
        self.0 ^= n as u64;
    }
    fn write_u32(&mut self, n: u32) {
        self.0 ^= n as u64;
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

/// Interned name -> text, shared by every parser thread.
pub type Names = DashMap<Ud, String, BuildHasherDefault<UdHasher>>;
