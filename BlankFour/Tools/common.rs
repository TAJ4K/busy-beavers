// Common serialization for the untrusted search and grammar generators.
use std::fmt::Write as _;
use std::path::PathBuf;

// Eight instructions in state-major order. Values 0..15 encode
// 4*destination + 2*right + write. Value 16 means not yet assigned.
type Table = [u8; 8];

fn mcode(m: &Table) -> u64 {
    let mut code = 0;
    for (j, &a) in m.iter().enumerate() {
        if a < 16 {
            code |= (a as u64 + 16) << (5 * j);
        }
    }
    code
}

fn parse(txt: &str) -> Vec<u8> {
    txt.split(", ").map(|x| x.parse().unwrap()).collect()
}

fn table_line(line: &str) -> (Table, &str) {
    let (left, rest) = line.split_once("] ").unwrap();
    (parse(&left[1..]).try_into().unwrap(), rest)
}

fn output_dir() -> PathBuf {
    let base = PathBuf::from(std::env::args_os().nth(1).expect("supply output directory"));
    std::fs::create_dir_all(base.join("BlankFour/Data")).unwrap();
    base
}

// Pack fields from least to most significant. Lean consumes these as
// natural numbers, using shifts to access the fields during reduction.
#[derive(Default)]
struct Bits {
    raw: Vec<u8>,
    ptr: usize,
}

impl Bits {
    fn add(&mut self, mut n: u64, len: usize) {
        for _ in 0..len {
            if self.ptr % 4 == 0 {
                self.raw.push(0);
            }
            self.raw[self.ptr / 4] |= ((n & 1) as u8) << (self.ptr % 4);
            n >>= 1;
            self.ptr += 1;
        }
        assert_eq!(n, 0);
    }

    fn hex(&self) -> String {
        let mut s = String::from("0x");
        for v in self.raw.iter().rev() {
            write!(s, "{:x}", v).unwrap();
        }
        s
    }
}
