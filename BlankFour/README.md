# The four-state binary Blanking Beaver

**The maximum first positive return time to the blank tape is 32,779,477 steps.** Lean proves that Nick Drozd’s machine attains this time and that every four-state binary machine that returns does so by then.

[Main theorems](BlankFour.lean) · [Proof guide](PROOF.md) · [All 148 scores with witnesses](Witnesses.csv) · [All programs above 169 up to symmetry](HighScores.csv)

This answers [proof problem 1 in Nick Drozd’s 2026 list](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html). Drozd reported [both leading programs](https://nickdrozd.github.io/2021/07/11/self-cleaning-turing-machine.html). The proof of the record trajectory uses [Shawn Ligocki’s analysis](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RB_1LC1LA_0RC0RD).

| First blank | Program in first-use order | All later blank instants |
|---:|---|---:|
| 32,779,477 | `1RB1LD_1RC1RB_1LC1LA_0RC0RD` | 32,779,478 |
| 66,345 | `1RB0LD_1LC0LA_1LA0LC_1RD1RC` | 66,349 |
| 2,566 | `1RB1RA_0RC0RB_0RD1RA_1LD1LB` | 2,567 and 2,568 |

Rows in a program stand for states A, B, C, D. The two entries in a row specify the actions on 0 and 1. For example, `1RB` writes 1, moves one cell right, and enters B. An undefined entry `---` stops without taking a working step. The record program interchanges C and D relative to Drozd’s 2026 presentation.

## What the theorem quantifies over

The head starts at cell 0 in state A on a two-way infinite tape of zeros. The first positive blank is the first step after which **every cell** is zero, regardless of head position or state. A machine that never reaches such a step has no score. The problem concerns blankness, so a machine may keep running forever after scoring.

The formal statement `BusyBeaver.BlankFour.first_positive_bound` uses [ordinary configurations](BlankFour/Machine.lean) with an integer head and a function from integers to bits for the tape. It includes the trivial return at step 1. The score lists and the maximum operator exclude this trivial return. Both conventions give the same maximum here. Partial programs are allowed. Every successful partial program has a total completion with the same first blank, by [`CleansAt.complete`](BlankFour/Model.lean).

## Check the proof

The only Lean dependency is the standard library shipped with **Lean 4.19.0**. With Lean on the path, run the sequential checker from this directory.

```sh
python check.py
```

The script uses Python 3.9 or later, rebuilds the local Lean modules from source, and runs [the axiom audit](Audit.lean). It prints progress for each module. Budget roughly two hours of single-core time on a desktop, with substantial variation by processor. Use `python check.py --reuse` to resume an interrupted build with locally generated files. To specify the executable, use `python check.py --lean /path/to/lean`.

Lake can also build the library. Setting `LEAN_NUM_THREADS=1` is recommended on machines with limited memory.

```sh
lake build
lake env lean Audit.lean
```

All certificate calculations use kernel reduction. The proof depends only on standard Lean axioms. Rust, Python, external data services and native computation are outside the proof’s trust boundary. The checked-in Lean files suffice. The [optional generators](Tools/README.md) reconstruct the certificate data for inspection.

## Further results

* The nontrivial score spectrum on two states is 3 through 8. On three states it is 3 through 23, 25 through 27, and 34. On four states it consists of [148 distinct integers](BlankFour/Scores.lean), including every score from 3 through 105.
* For a four-state machine scoring above 169, **all eight instructions are queried** before the first blank. Exactly [23 classes and 276 labelled tables](BlankFour/Elite.lean) attain scores above 169. Reflection and permutations of B, C, D give the equivalence relation. Only the score 709 has two inequivalent programs in this range.
* For every score above 169, the score determines [all future blank instants](BlankFour/After.lean). The last blank is at most seven steps after the first.
* Requiring A at the first blank lowers the maximum to **121**, witnessed with a head displacement of seven cells. Requiring the exact initial configuration lowers it to **48**. Each maximum has a [unique program up to symmetry](BlankFour/Renewal.lean).
* If two different starting states of one table both score above 77, the scores must be **84 and 32,779,477**. Drozd’s record program realizes this pair. A [second example](BlankFour/Starts.lean) has scores 77 and 102.

The following bounds are sharp when four binary states are available. The same upper bounds apply if the budget counts the number of different instructions actually used before the first blank. [Proofs and witnesses](BlankFour/Bounds.lean) · [Restriction to used instructions](BlankFour/Usage.lean)

| Maximum number of working instructions | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Maximum nontrivial score | 4 | 12 | 24 | 41 | 169 | 32,779,477 |

The table fixes both the alphabet and the number of states. Drozd’s instruction-based problem allowing other alphabet sizes and state counts is a separate question.

## Where to look in Lean

All names in this table are in `BusyBeaver.BlankFour`. The definitions `CleansAt`, `Time`, `BLB` and the equivalence `CleansAt.ordinary` live in `BusyBeaver.Blanking`.

| Claim | Declaration |
|---|---|
| Physical first positive return, including immediate returns | `first_positive_bound`, `physical_spectrum` |
| Exact maxima and score lists | `BLB_two`, `BLB_three`, `BLB_four`, `spectrum_two`, `spectrum_three`, `spectrum_four` |
| The two leaders and the gap below them | `at_record`, `at_second`, `leaders`, `third` |
| Every table above 169 and its multiplicity | `high_iff`, `different_tables`, `table_count`, `distribution`, `tied_programs` |
| All future blank times above 169 | `late_blanks`, `last_blank_bound` |
| First blank in A and at the exact start | `restart`, `translated_run`, `exact_restart`, `stationary_run` |
| Two initial states on one table | `two_start_bound`, `Starts.at_record_B`, `Starts.example77` |
| Instruction budgets | `instruction_bound`, `query_bound`, `sharp`, `sharp_queries`, `queries_all` |

## Credits

The search builds on the Busy Beaver community’s methods for [finite automata reduction](https://wiki.bbchallenge.org/wiki/Finite_Automata_Reduction), [closed position sets](https://wiki.bbchallenge.org/wiki/Closed_Position_Set) and [formally checked exhaustive search](https://arxiv.org/abs/2509.12337). Drozd’s proposed adaptation of backwards reasoning to a last erasure is used here.

The same record program appears in the [Rocq proof of the four-state Beeping Busy Beaver](https://github.com/carrino/Coq-BBB4). The [program analysis](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RB_1LC1LA_0RC0RD) places its quasihalting at 32,779,478, one step after its first blank.

The Lean development adapts the local `Halting` project’s binary machine model, finite tables, tape representation, blanking definitions and four-state certificate infrastructure. Related files there include `Machine.lean`, `Tables.lean`, `ResearchUnbounded/Merging.lean`, `ResearchUnbounded/BoostNewBlank.lean` and the `FourCert` series, along with the corresponding search generator. This project is self-contained and is intended to build as its own package.
