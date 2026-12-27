// Deterministic constructor for the four-state first-use tree.
// The generated proofs are checked by Lean. This program is not trusted.
include!("common.rs");
use std::collections::{BTreeMap, BTreeSet, HashMap};
const W: usize = 20;
// Direct simulation horizon. Larger witnesses use the auxiliary routing file.
const LIM: usize = 114;
#[derive(Default, Clone, Copy, Debug)]
struct F {
    l: u128,
    r: u128,
    x: i32,
    q: usize,
}
impl F {
    fn slot(self) -> usize {
        2 * self.q + (self.r as usize & 1)
    }
    fn go(self, v: u8) -> F {
        let w = (v & 1) as u128;
        if v & 2 != 0 {
            F {
                l: self.l * 2 + w,
                r: self.r / 2,
                x: self.x + 1,
                q: v as usize / 4,
            }
        } else {
            F {
                l: self.l / 2,
                r: (self.r >> 1) * 4 + w * 2 + (self.l & 1),
                x: self.x - 1,
                q: v as usize / 4,
            }
        }
    }
    fn matches(self, y: F, lo: i32, hi: i32) -> bool {
        if self.q != y.q {
            return false;
        }
        if self.x <= y.x {
            self.r == y.r && ((self.l ^ y.l) & ((1 << (self.x - lo)) - 1) == 0)
        } else {
            self.l == y.l && ((self.r ^ y.r) & ((1 << (hi + 1 - self.x)) - 1) == 0)
        }
    }
}
// Compute the union of the indicated transition rows.
fn combine(mut src: u64, row: &[u64]) -> u64 {
    let mut res = 0;
    while src != 0 {
        let i = src.trailing_zeros() as usize;
        src &= src - 1;
        res |= row[i];
    }
    res
}
type Cert = ([u64; 64], [u64; 64], u64);
// Saturate a regular overapproximation of configurations from which
// a future erasure might be possible. Two extra states accept, respectively,
// all-zero tails and arbitrary tails. See BlankFour/Automaton.lean.
fn far(m: &Table, dfa: &[u8], flip: bool) -> Option<Cert> {
    let k = dfa.len() / 2;
    let bad = 4 * k;
    let mut a = [[0u64; 64]; 2];
    a[0][bad] = 1 << bad;
    a[0][bad + 1] = 1 << (bad + 1);
    a[1][bad + 1] = 1 << (bad + 1);
    let mut left = [(0usize, 0usize, 0usize); 8];
    let mut lcnt = 0;
    for (key, v) in m.iter().enumerate() {
        let b = key & 1;
        let q = key / 2;
        let w = (v & 1) as usize;
        let r = (*v as usize) >> 2;
        if *v == 16 {
            for i in 0..k {
                a[b][q * k + i] = 1 << (bad + 1);
            }
        } else if (*v & 2 != 0) != flip {
            for i in 0..k {
                if dfa[i * 2 + w] < 99 {
                    a[b][q * k + i] = 1 << (r * k + dfa[i * 2 + w] as usize);
                }
            }
        } else {
            left[lcnt] = (key, r * k, w);
            lcnt += 1;
        }
    }
    for q in 0..4 {
        if m[2 * q + 1] & 1 == 0 {
            a[1][q * k] |= 1 << bad;
        }
    }
    let mut ends = 3 << bad;
    loop {
        let mut change = false;
        for (key, r, w) in &left[..lcnt] {
            let q = *key / 2 * k;
            let b = *key & 1;
            for j in 0..k {
                for d in 0..2 {
                    if dfa[2 * j + d] == 99 {
                        continue;
                    }
                    let mask = combine(a[d][r + j], &a[*w]);
                    let pos = q + dfa[2 * j + d] as usize;
                    if mask & !a[b][pos] != 0 {
                        a[b][pos] |= mask;
                        change = true;
                    }
                }
            }
        }
        for p in 0..bad {
            if a[0][p] & ends != 0 && ends & (1 << p) == 0 {
                ends |= 1 << p;
                change = true;
            }
        }
        if ends & 1 != 0 {
            return None;
        }
        if !change {
            return Some((a[0], a[1], ends));
        }
    }
}
// Enumerate small canonical left-side DFAs. State zero absorbs padding.
fn dfas(k: usize) -> Vec<Vec<u8>> {
    let mut all = vec![];
    fn more(k: usize, x: &mut Vec<u8>, mx: usize, all: &mut Vec<Vec<u8>>) {
        if x.len() == 2 * k {
            if mx == k {
                all.push(x.clone());
            }
            return;
        }
        for i in 0..k.min(mx + 1) {
            x.push(i as u8);
            more(k, x, mx.max(i + 1), all);
            x.pop();
        }
    }
    more(k, &mut vec![0], 1, &mut all);
    all
}

// Invert the last d steps. Each candidate final erasure scans a single 1.
fn back(m: &Table, z: F, dep: usize, n: &mut usize) -> bool {
    if z.l == 0 && z.r == 0 {
        return z.q != 0;
    }
    *n += 1;
    if dep == 0 || *n > 90 {
        return false;
    }
    for (key, a) in m.iter().enumerate() {
        if (*a >> 2) as usize != z.q {
            continue;
        }
        let mut u = F::default();
        u.q = key / 2;
        if (*a & 2) != 0 {
            if (*a & 1) as u128 != z.l & 1 {
                continue;
            }
            u.l = z.l >> 1;
            u.r = z.r * 2 + (key & 1) as u128;
        } else {
            if (*a & 1) as u128 != (z.r >> 1) & 1 {
                continue;
            }
            u.l = z.l * 2 + (z.r & 1);
            u.r = (z.r >> 2) * 2 + (key & 1) as u128;
        }
        if !back(m, u, dep - 1, n) {
            return false;
        }
    }
    true
}
fn backtest(m: &Table, dep: usize) -> Option<usize> {
    let mut n = 0;
    for q in 0..4 {
        if m[2 * q + 1] & 1 == 0
            && !back(
                m,
                F {
                    q,
                    l: 0,
                    r: 1,
                    x: 0,
                },
                dep,
                &mut n,
            )
        {
            return None;
        }
    }
    Some(n)
}

// Serialize the given prefix DFA and the saturated suffix automaton.
fn pack(m: &Table, dfa: &[u8], flip: bool) -> String {
    let (a, b, c) = far(m, dfa, flip).unwrap();
    let k = dfa.len() / 2;
    let width = 4 * k + 2;
    let mut bits = Bits::default();
    bits.add(k as u64, 4);
    bits.add(flip as u64, 1);
    for i in dfa {
        bits.add(*i as u64, 4)
    }
    bits.add(c, width);
    for i in 0..width {
        bits.add(a[i], width);
        bits.add(b[i], width);
    }
    bits.hex()
}

enum Sol {
    Auto(String),
    Rare,
    Time(usize),
}

fn read() -> HashMap<Table, Sol> {
    let mut ans = HashMap::new();
    for line in std::fs::read_to_string("routing.txt").unwrap().lines() {
        let (m, rest) = table_line(line);
        let sol = if rest == "rare" {
            Sol::Rare
        } else if let Some(value) = rest.strip_prefix("time ") {
            let t = value.parse().unwrap();
            if t > 2566 {
                Sol::Rare
            } else {
                Sol::Time(t)
            }
        } else {
            let dfa = parse(&rest[rest.find('[').unwrap() + 1..rest.len() - 1]);
            Sol::Auto(pack(&m, &dfa, rest.starts_with("true")))
        };
        assert!(ans.insert(m, sol).is_none());
    }
    ans
}
#[derive(Debug, Default, Clone, Copy)]
struct Counts {
    branch: usize,
    short: usize,
    ray: usize,
    back: usize,
    backnodes: usize,
    far: usize,
    rare: usize,
    steps: usize,
}
impl std::ops::AddAssign for Counts {
    fn add_assign(&mut self, that: Self) {
        self.branch += that.branch;
        self.short += that.short;
        self.ray += that.ray;
        self.back += that.back;
        self.backnodes += that.backnodes;
        self.far += that.far;
        self.rare += that.rare;
        self.steps += that.steps
    }
}
#[derive(Default)]
struct File {
    buf: String,
    n: Counts,
}
#[derive(Default)]
struct Output {
    files: BTreeMap<String, File>,
    decisions: HashMap<Table, Sol>,
    ds: Vec<Vec<Vec<u8>>>,
    longer: Vec<(usize, String)>,
    certs: BTreeSet<u64>,
    witnesses: BTreeMap<usize, (u64, usize, usize)>,
    depth: [Counts; 9],
}
enum Answer {
    Branch(usize, F), // local step count, end configuration
    Ray(usize, usize, bool),
    Stop(usize),
    Back(usize, usize),
    Dfa(String),
    Rare,
}
impl Output {
    // A successful heuristic only proposes a proof. Each returned answer
    // is checked independently in the Lean branch checker.
    fn solve(&self, m: &Table, d: usize, t: usize, start: F) -> Answer {
        if d == 8 {
            for dep in [0, 1, 2, 3, 4, 6, 10, 30] {
                if let Some(n) = backtest(m, dep) {
                    return Answer::Back(dep, n);
                }
            }
        }
        let mut prev = [F::default(); LIM];
        let mut z = start;
        for i in 0..LIM - t {
            if z.l == 0 && z.r == 0 {
                return Answer::Stop(i);
            }
            let a = m[z.slot()];
            if a == 16 {
                return Answer::Branch(i, z);
            }
            let mut lo = z.x;
            let mut hi = z.x;
            let mut low = i;
            let mut high = i;
            for j in (0..i).rev() {
                let old = prev[j];
                if old.x <= lo {
                    lo = old.x;
                    low = j
                }
                if old.x >= hi {
                    hi = old.x;
                    high = j
                }
                if old.matches(z, lo, hi) {
                    let flip = old.x > z.x;
                    let pos = if flip { high } else { low };
                    let u = prev[pos];
                    let mut x = u;
                    for h in pos + 1..=pos + i - j {
                        let a = m[x.slot()];
                        assert_ne!(a, 16);
                        x = x.go(a);
                        if x.l == 0 && x.r == 0 {
                            return Answer::Stop(h);
                        }
                        assert!(if flip { x.x <= u.x } else { x.x >= u.x });
                    }
                    assert!(
                        u.q == x.q
                            && if flip {
                                (u.l, u.r % 2) == (x.l, x.r % 2)
                            } else {
                                u.r == x.r
                            }
                    );
                    return Answer::Ray(pos, i - j, flip);
                }
            }
            prev[i] = z;
            z = z.go(a);
        }
        if let Some(sol) = self.decisions.get(m) {
            return match sol {
                Sol::Auto(s) => Answer::Dfa(s.clone()),
                Sol::Rare => Answer::Rare,
                Sol::Time(j) => Answer::Stop(*j - t),
            };
        }
        for level in &self.ds {
            for dfa in level {
                for flip in [false, true] {
                    if far(m, dfa, flip).is_some() {
                        return Answer::Dfa(pack(m, dfa, flip));
                    }
                }
            }
        }
        panic!("Unresolved {m:?} at {t}")
    }
    // Split only on the first unresolved table entry. The first two
    // search levels give the names of separate Lean modules.
    fn go(
        &mut self,
        m: &mut Table,
        d: usize,
        k: usize,
        t: usize,
        z: F,
        name: &str,
    ) -> (String, String) {
        let tag = format!("plan{name}");
        let file = if d < 3 {
            "Tree".into()
        } else {
            name[..3].to_string()
        };
        let mut children = Vec::new();
        let mut steps = Vec::new();
        let mut words = Bits::default();
        for a in 0..4 * (k.min(3) + 1) {
            let key = z.slot();
            assert_eq!(m[key], 16);
            m[key] = a as u8;
            let new_k = k.max(1 + a / 4);
            let mut n = Counts::default();
            let mut pf = String::from("(by decide +kernel)");
            let extra = children.len() << 15;
            let desc = match self.solve(m, d + 1, t, z) {
                Answer::Branch(i, f) => {
                    assert!(i > 0 && d < 7);
                    let (plan, th) = self.go(m, d + 1, new_k, t + i, f, &format!("{name}{a:x}"));
                    if d < 4 {
                        pf=format!("(via (part:={}) (u:={}) (v:={}) (s:={}) (x:={}) (y:={}) (j:={}) rfl (by decide +kernel) {})",plan,mcode(m),new_k,f.q,f.l,f.r,t+i,th)
                    }
                    children.push(plan);
                    n.branch += 1;
                    n.steps += i;
                    extra + i
                }
                Answer::Ray(pos, per, flip) => {
                    n.ray += 1;
                    n.steps += pos + per;
                    assert!(pos < 128 && per > 0 && per <= 113);
                    pos + ((per + (if flip { 128 } else { 0 })) << 7)
                }
                Answer::Stop(i) => {
                    assert!(i > 0 && t + i <= 2566);
                    let nsrc = (0..4)
                        .take_while(|q| m[2 * q] != 16 || m[2 * q + 1] != 16)
                        .count();
                    assert!(t + i <= 8 || nsrc >= 3);
                    assert!(t + i <= 34 || nsrc == 4);
                    assert!(t + i <= 169 || d == 7);
                    n.short += 1;
                    n.steps += i;
                    if t + i >= 48 {
                        self.longer.push((t + i, format!("{:#x}", mcode(m))));
                    }
                    let entry = self.witnesses.entry(t + i).or_insert((mcode(m), d + 1, 0));
                    entry.2 += 1;
                    if entry.1 > d + 1 {
                        entry.1 = d + 1;
                        entry.0 = mcode(m)
                    }
                    if i < 128 {
                        (127 << 7) + i
                    } else {
                        children.push(format!("(.row {i} [])"));
                        extra + (254 << 7)
                    }
                }
                Answer::Back(dep, count) => {
                    n.back += 1;
                    n.backnodes += count;
                    (128 << 7) + dep
                }
                Answer::Dfa(s) => {
                    n.far += 1;
                    children.push(format!("(.row {s} [])"));
                    extra + (255 << 7)
                }
                Answer::Rare => {
                    n.rare += 1;
                    self.certs.insert(mcode(m));
                    children.push("(.row 0 [])".into());
                    extra + (255 << 7)
                }
            };
            self.depth[d + 1] += n;
            self.files.entry(file.clone()).or_default().n += n;
            steps.push(pf);
            words.add(desc as u64, W);
            m[key] = 16;
        }
        let pl = format!("(.row {} [{}])", words.hex(), children.join(",\n  "));
        if d > 4 {
            return (pl, "".into());
        }
        let out = &mut self.files.entry(file).or_default().buf;
        writeln!(out, "def {tag} : Plan := {pl}\n").unwrap();
        writeln!(
            out,
            "theorem ok{name} : search {} {tag} {} {k} {} {} {} {t}=true := by",
            8 - d,
            mcode(m),
            z.q,
            z.l,
            z.r
        )
        .unwrap();
        if d == 4 {
            writeln!(out, "  decide +kernel\n").unwrap()
        } else {
            writeln!(out, "  refine search_more rfl ?_").unwrap();
            for pf in steps.iter().rev() {
                writeln!(out, "  refine all_more ?_ ?_\n  · exact {pf}").unwrap();
            }
            writeln!(out, "  rfl\n").unwrap();
        }
        (tag, format!("ok{name}"))
    }
}
fn main() {
    let root = output_dir();
    let mut out = Output {
        decisions: read(),
        ds: (1..=4).map(dfas).collect(),
        ..Default::default()
    };
    let mut m = [16; 8];
    m[0] = 7;
    out.go(&mut m, 1, 2, 1, F::default().go(7), "R");
    for (d, c) in out.depth.iter().enumerate() {
        println!("{d}: {c:?}")
    }
    let mut imports = String::new();
    for (name, file) in &out.files {
        println!("{name} {} {:?}", file.buf.len(), file.n);
        let header = if name == "Tree" {
            imports.clone()
        } else {
            writeln!(&mut imports, "import BlankFour.Data.{name}").unwrap();
            "import BlankFour.Glue\n".to_string()
        };
        let text=format!("{header}\n/-! First-use search tree, checked by kernel reduction. -/\n\nnamespace BusyBeaver.BlankFour\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n{}end BusyBeaver.BlankFour\n",file.buf);
        std::fs::write(root.join(format!("BlankFour/Data/{name}.lean")), text).unwrap();
    }
    let mut mask = Bits::default();
    let mut s = String::new();
    for t in 0..=2566 {
        if let Some((m, d, c)) = out.witnesses.get(&t) {
            writeln!(&mut s, "{t} {m:#x} {d} {c}").unwrap();
            mask.add(1, 1)
        } else {
            mask.add(0, 1)
        }
    }
    out.longer.sort_unstable();
    out.longer.reverse();
    let entries = out
        .longer
        .iter()
        .map(|(t, m)| format!("({t}, {m})"))
        .collect::<Vec<_>>()
        .join(",\n    ");
    let table=format!("import BlankFour.Index\n\n/-! Packed partial tables for all first returns between 48 and 2,566 steps.\nThe search proves coverage. Separate computations derive their endpoint\nproperties and give all complete tables scoring more than 169.\n-/\nnamespace BusyBeaver.BlankFour\n\ndef longer : List (Nat × Nat) :=\n  [ {entries} ]\n\nend BusyBeaver.BlankFour\n");
    std::fs::write(root.join("BlankFour/Longer.lean"), table).unwrap();
    std::fs::write(root.join("scores.txt"), s).unwrap();
    std::fs::write(root.join("mask.txt"), mask.hex()).unwrap();
    std::fs::write(
        root.join("wild.txt"),
        out.certs
            .into_iter()
            .map(|m| format!("{m:#x}\n"))
            .collect::<String>(),
    )
    .unwrap();
}
