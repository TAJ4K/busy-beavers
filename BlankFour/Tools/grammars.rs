// Construct finite two-stack grammars. The choice of abstraction can
// change without changing the Lean checker or its soundness theorem.
include!("common.rs");
use std::collections::{HashMap, HashSet};

type Label = u128;
type Ctx = (usize, [Label; 2]);

struct Grammar {
    history: Vec<Ctx>,
    edges: [HashMap<Label, Vec<Label>>; 2],
    push: Vec<Label>,
}

enum Recipe {
    // Two possibly asymmetric windows. A tag of 255 remembers a full
    // instruction key. Other nonzero tags store one bit from a key mask.
    Bits {
        k: [usize; 2],
        tag: u8,
    },
    // A bit window and residues of the number of marks and/or stack width.
    Residue {
        k: usize,
        modulus: u128,
        weight: u8,
    },
    // Windows of runs, with sufficiently long runs represented periodically.
    Runs {
        k: usize,
        tag: bool,
        threshold: u128,
        modulus: [u128; 2],
    },
}

impl Recipe {
    fn parse(line: &str) -> Self {
        let mut words = line.split_whitespace();
        let kind = words.next().unwrap();
        let fields = words
            .map(|x| x.parse::<usize>().unwrap())
            .collect::<Vec<_>>();
        match (kind, fields.as_slice()) {
            ("cps", &[l, r, t]) => Self::Bits {
                k: [l, r],
                tag: t as u8,
            },
            ("mod", &[k, m, w]) => Self::Residue {
                k,
                modulus: m as u128,
                weight: w as u8,
            },
            ("rle", &[k, t, h, a, b]) => Self::Runs {
                k,
                tag: t != 0,
                threshold: h as u128,
                modulus: [a as u128, b as u128],
            },
            _ => panic!("Unknown grammar recipe: {line}"),
        }
    }

    // Bit zero is always the top of the stack. Bit 127 records whether
    // at least one mark occurs anywhere on the stack, beyond any window.
    fn push(&self, stack: usize, u: Label, key: usize, b: u128) -> Label {
        let marked = (u >> 127) | b;
        match *self {
            Self::Bits { k, tag } => {
                let width = match tag {
                    0 => 1,
                    255 => 5,
                    _ => 2,
                };
                let mask = (1u128 << (width * k[stack])) - 1;
                let ann = if tag == 255 {
                    (key + 1) as u128
                } else {
                    ((tag >> key) & 1) as u128
                };
                (((u << width) + (ann << 1) + b) & mask) | (marked << 127)
            }
            Self::Residue { k, modulus, weight } => {
                let bits = ((u << 1) + b) & ((1u128 << k) - 1);
                let j = (u >> 112) & 255;
                let z = (u >> 120) & 15;
                let (x, y) = match weight {
                    0 => (j + b, 0),
                    1 => (j + marked, 0),
                    11 => (j + b, z + marked),
                    _ => panic!("Unknown weight"),
                };
                bits | (marked << 127) | ((x % modulus) << 112) | ((y % modulus) << 120)
            }
            Self::Runs {
                k,
                tag,
                threshold,
                modulus,
            } => {
                let mask = (1u128 << (6 * k)) - 1;
                let md = modulus[b as usize];
                let ans = if u == 0 && b == 0 {
                    0
                } else if u & 1 != b {
                    (((u << 6) + 2 + b) & mask) | (1 << 127)
                } else {
                    let j = (u & 63) >> 1;
                    let inc = if j + 1 < threshold + md {
                        j + 1
                    } else {
                        threshold
                    };
                    (u & !63) | (inc << 1) | b
                };
                if tag {
                    let j = (u >> 104) & 255;
                    let inc = if b == 1 { (j + 1) % modulus[1] } else { j };
                    (ans & !((255 << 104) | (63 << 96)))
                        | (inc << 104)
                        | ((((u >> 96) * 2 + b) & 63) << 96)
                } else {
                    ans
                }
            }
        }
    }
}

// Add every push edge and close the relation under every presently
// possible pop. The initial label has an edge to itself for blank padding.
fn build(m: &Table, recipe: Recipe) -> Grammar {
    let mut edges: [HashMap<Label, Vec<Label>>; 2] = Default::default();
    edges[0].insert(0, vec![0]);
    edges[1].insert(0, vec![0]);
    let mut history = vec![(0usize, [0u128, 0u128])];
    let mut push = vec![];
    let mut seen = HashSet::new();
    seen.insert(history[0]);
    loop {
        let mut change = false;
        let mut i = 0;
        while i < history.len() {
            let (key, x) = history[i];
            i += 1;
            let v = m[key];
            assert!(v < 16 && history.len() <= 6000);
            let b = (v & 1) as u128;
            let d = (v >> 1 & 1) as usize;
            let q = (v >> 2) as usize;
            assert!(b != 0 || x[0] >> 127 != 0 || x[1] >> 127 != 0);
            let mut y = [0u128; 2];
            y[1 - d] = recipe.push(1 - d, x[1 - d], key, b);
            if push.len() < i {
                push.push(y[1 - d]);
            }
            let choices = edges[1 - d].entry(y[1 - d]).or_default();
            if !choices.contains(&x[1 - d]) {
                choices.push(x[1 - d]);
                change = true;
            }
            for next in &edges[d][&x[d]] {
                y[d] = *next;
                let step = (2 * q + (x[d] & 1) as usize, y);
                if seen.insert(step) {
                    history.push(step);
                }
            }
        }
        if !change {
            return Grammar {
                history,
                edges,
                push,
            };
        }
    }
}

// Vertex numbering is determined by sorted labels. The rows themselves
// use discovery order, with row zero reserved for the start configuration.

fn emit(m: &Table, g: &Grammar) -> String {
    let mut labels = [vec![], vec![]];
    let mut graphs = vec![];
    for d in 0..2 {
        labels[d] = g.edges[d].keys().copied().collect();
        labels[d].sort();
        assert_eq!(labels[d][0], 0);
        let mut vs = Bits::default();
        let mut tails = Bits::default();
        for x in &labels[d] {
            let edges = &g.edges[d][x];
            vs.add((x & 1) as u64, 1);
            vs.add((x >> 127) as u64, 1);
            vs.add(edges.len() as u64, 6);
            vs.add((tails.ptr / 12) as u64, 16);
            for y in edges {
                tails.add(labels[d].binary_search(y).unwrap() as u64, 12)
            }
        }
        graphs.push(format!("⟨{},\n    {}⟩", vs.hex(), tails.hex()));
    }
    let mut rows = Bits::default();
    let mut links = Bits::default();
    let ids = g
        .history
        .iter()
        .enumerate()
        .map(|(i, c)| (*c, i))
        .collect::<HashMap<Ctx, usize>>();
    for (i, &(key, x)) in g.history.iter().enumerate() {
        let a = m[key];
        let d = (a >> 1 & 1) as usize;
        let q = (a >> 2) as usize;
        let p = g.push[i];
        rows.add(key as u64, 3);
        for j in 0..2 {
            rows.add(labels[j].binary_search(&x[j]).unwrap() as u64, 12);
        }
        rows.add(labels[1 - d].binary_search(&p).unwrap() as u64, 12);
        let rel = g.edges[1 - d][&p]
            .iter()
            .position(|z| *z == x[1 - d])
            .unwrap();
        rows.add(rel as u64, 6);
        rows.add((links.ptr / 12) as u64, 19);
        let mut y = [0, 0];
        y[1 - d] = p;
        for tail in &g.edges[d][&x[d]] {
            y[d] = *tail;
            let next = (2 * q + (x[d] & 1) as usize, y);
            links.add(ids[&next] as u64, 12);
        }
    }
    let id = mcode(m);
    format!("def g{id:x} : Cert :=\n  ⟨{},\n   {},\n   {},\n   {},{}⟩\n\ntheorem g{id:x}_ok : check 0x{id:x} g{id:x}=true := by decide +kernel\n\n",graphs[0],graphs[1],rows.hex(),links.hex(),g.history.len())
}
fn main() {
    let root = output_dir();
    let mut out=String::from("import BlankFour.Grammar\n\n/-! Stack grammar certificates checked by kernel reduction. -/\nnamespace BusyBeaver.BlankFour.Gram\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n");
    let mut total = 0;
    let mut mx = 0;
    let mut nodes = 0;
    let mut degree = 0;
    let mut data = vec![];
    for line in std::fs::read_to_string("recipes.txt").unwrap().lines() {
        let (m, recipe) = table_line(line);
        let g = build(&m, Recipe::parse(recipe));
        let n = g.history.len();
        total += n;
        mx = mx.max(n);
        nodes = nodes.max(g.edges.iter().map(|e| e.len()).max().unwrap());
        degree = degree.max(
            g.edges
                .iter()
                .flat_map(|e| e.values())
                .map(Vec::len)
                .max()
                .unwrap(),
        );
        let text = emit(&m, &g);
        data.push((mcode(&m), text));
    }
    data.sort();
    for (_id, text) in &data {
        out.push_str(text);
    }
    out.push_str("end BusyBeaver.BlankFour.Gram\n");
    println!(
        "total {total} mx {mx} nodes {nodes} degree {degree} bytes {}",
        out.len()
    );
    std::fs::write(root.join("BlankFour/Data/Grammars.lean"), out).unwrap();
}
