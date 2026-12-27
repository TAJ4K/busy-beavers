# Reconstructing the certificate data

The proof only needs Lean 4.19.0. To reproduce the generated data as a separate check, use Python 3.9 or newer and a Rust compiler supporting edition 2021. No crates or Python packages are required.

From the package root, run

```sh
python Tools/regenerate.py
```

The script builds the two Rust programs in `.tools/reproduced`, generates a fresh copy of the data there, and compares it against the checked-in sources. Line endings are normalized. The comparisons include the 60 batches, the tree assembly, the stack grammars, the partial tables scoring 48 through 2,566, the exception list, the score mask, the witness choices, and both CSV catalogues.

For just the readable catalogues, run `python Tools/catalog.py --check` to verify them or `python Tools/catalog.py` to regenerate them.

## Inputs

* `routing.txt` contains search hints for branches that reach the direct simulation horizon. Each line begins with eight integers ordered A0, A1, B0, B1, C0, C1, D0, D1. Values 0 through 15 encode `4 × next_state + 2 × moves_right + writes_one`. Value 16 means the entry has not been assigned. A Boolean and a list supply an orientation and a prefix automaton. A `time` entry suggests a first return. The `rare` entries and times beyond 2,566 request a separate proof.
* `recipes.txt` gives 113 choices of finite abstraction. The `cps` entries use two bit windows, with optional annotation of the instruction writing a bit. The `mod` entries also retain residues of mark counts or width. The `rle` entries use run-length windows with a threshold and periods.

These are hints for regenerating the same proofs. Alternative hints may also work. No claim about an input table is trusted merely because it appears in one of these files.

## Generators

[`search.rs`](search.rs) walks the first-use tree. It proposes direct simulations, translated cycles, backwards exclusions, finite automata and references to separately checked programs. For the regular-language proof it saturates the suffix automaton for the given prefix automaton. For small automata it searches directly. It emits Lean modules with individual `decide +kernel` proofs.

[`grammars.rs`](grammars.rs) constructs the forward graph certificates. The order of discoveries and the sorted label numbering give deterministic serialization. The Lean proof checks the resulting graph contents without needing the abstraction recipe.

[`common.rs`](common.rs) serializes natural numbers least-significant field first. The **Lean packed table** uses five bits per slot. Unassigned slots are zero, and working actions have 16 added to their four-bit value. This flag convention differs from the human-readable routing file, which uses 16 as its sentinel.

The CSV files contain packed Lean codes and the corresponding ordinary Turing machine notation. Their contents are convenience exports. The authoritative lists and proofs are in the Lean package.
