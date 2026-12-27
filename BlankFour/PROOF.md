# Proof guide

## 1. A return is a property of the whole tape

Write $C_M(v,t)$ for the assertion that from configuration $v$, the first **positive** time the tape is blank is $t$. This is [`Clean`](BlankFour/Model.lean). The last-step rule checks that a working transition lands on a blank tape. The inductive rule checks that a working transition leaves the tape nonblank and that its successor has the appropriate first return. Determinism makes the return time unique.

[`View`](BlankFour/View.lean) represents the left and right halves of the tape by natural numbers. The scanned cell is the low bit of the right half. A push of bit $b$ is $x\mapsto 2x+b$ and a pop divides by two. Zero padding is implicit. A representation theorem connects each step to the ordinary tape on $\mathbb Z$. Both directions of the finite-run correspondence are proved, as is the equivalence between two zero stacks and a globally blank tape.

A [`Span`](BlankFour/Span.lean) records a path of a specified length whose **every positive successor**, including its endpoint, is nonblank. A span of length $i$ followed by a first return in $j$ steps gives a first return in $i+j$ steps. This lets the proof count long excursions without stepping through millions of configurations.

## 2. Why the leading program first blanks at 32,779,477

Use the variables from [Ligocki’s analysis of Drozd’s machine](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RB_1LC1LA_0RC0RD). Let $D(a,b)$ have the word $1^a0^b$ on the left, state D scanning a zero, and zeros everywhere else. At time 19 the machine is at $D(2,4)$.

[`Champion.lean`](BlankFour/Champion.lean) proves the following timed transitions by inductions on blocks of ones and zeros. The top row applies for $a\ge 1$.

| Source | Destination | Steps |
|---|---|---:|
| $D(a+3,b)$ | $D(a,b+5)$ | $2b+10$ |
| $D(1,b)$ | $D(b+2,4)$ | $2b+16$ |
| $D(2,b)$ | $D(b+3,4)$ | $2b+20$ |
| $D(3,b)$ | first blank | $2b+10$ |

In particular, iterating the first row $k$ times takes $k(2b+5k+5)$ steps. With gap four, write $D(a)=D(a,4)$. The elapsed times for one complete round are then

| Source | Destination | Steps |
|---|---|---:|
| $D(3k+1)$ | $D(5k+6)$ | $5k^2+23k+24$ |
| $D(3k+2)$ | $D(5k+7)$ | $5k^2+23k+28$ |
| $D(3k+3)$ | first blank | $5k^2+23k+18$ |

The trajectory in `record_run` has successive arguments

```text
2, 7, 16, 31, 56, 97, 166, 281, 472, 791, 1322, 2207, 3682, 6141
```

At $6141=3\cdot2046+3$ there are 20,977,656 steps left. The round lengths plus the initial 19 steps give 32,779,477. The final transition is D1, which erases the last 1. The next D0 leaves the tape blank again. C0 then writes a 1 and moves left in state C forever.

## 3. The second program

For the 66,345-step machine, let $E(x,y)$ be state D with no marks on the left and $0^x1^y$ starting at the scanned cell. [`RunnerUp.lean`](BlankFour/RunnerUp.lean) uses the following independent induction.

| Source | Destination | Steps |
|---|---|---:|
| $E(x,y+3)$ | $E(x+5,y+1)$ | $2x+7$ |
| $E(x,1)$ | $E(2,x+1)$ | $4x+3$ |
| $E(x,2)$ | first blank | $2x+3$ |

The first row costs $k(2x+5k+2)$ over $k$ repetitions. Time 7 gives $E(4,1)$, and time 26 gives $E(2,5)$. At gap two the successive block lengths are 5, 13, 33, 83 and 208. The last sweep erases the final mark in state C. Four steps later the tape is blank again, after which D0 writes a 1 and moves right forever.

## 4. Why the search covers every machine

With one undefined option and 16 working actions per entry, there are $17^8$ literal four-state tables. The proof starts from an arbitrary successful one.

* Its first action must write 1. If that action stays in A, the head travels in a straight line writing 1 forever. Otherwise reflection and renaming put the first action in the form `1RB`.
* At any point the table can be left partial until the next instruction is queried. The checker branches over the possible working actions at that query. An undefined action cannot be part of a successful run.
* If $k$ state names have appeared, a new destination can be renamed to the first unused name. This fixes every previous source and destination and the current state. The search checks $4\min(k+1,4)$ branches at that node.
* Each continuation assigns a previously unused entry. There are at most seven more entries after the fixed first action.

The [root](BlankFour/Root.lean), [search induction](BlankFour/Search.lean) and [symmetry lemmas](BlankFour/Symmetry.lean) establish these reductions for all completions of every partial table. The [checker](BlankFour/Checker.lean) accepts one of the following explanations for each branch.

| Terminal explanation | Occurrences in the generated plan |
|---|---:|
| Direct first return through step 2,566 | 168,158 |
| Repeating or translated cycle | 825,551 |
| Backward exclusion | 1,265,905 |
| Regular-language exclusion | 45,138 |
| Separately proved exceptional table | 119 |
| **Total terminal branches** | **2,304,871** |

These are diagnostic counts from the generator. A branch can represent many literal completions. The proof of coverage uses the checked value of the tree and the induction theorem, independently of these counts.

## 5. Excluding a first return

**Translated cycles.** A period begins at an extremal head position. Orient it so the head stays on or to the right of that boundary. Check that the state and entire right stack recur. The left stack may change after every period. [`Ray.lean`](BlankFour/Ray.lean) remembers the cells above the old boundary exactly and preserves the implication that a mark below the boundary stays present. This extra condition rules out losing the last mark on a subsequent iteration.

**Backward reasoning.** Immediately before a nontrivial first return there is exactly one 1 and it is being scanned. Every instruction reading 1 and writing 0 gives a candidate precursor. As [Drozd suggests](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html), the search inverts transitions from all such precursors. An earlier blank in a noninitial state is impossible on a first-return path. [`Backward.lean`](BlankFour/Backward.lean) proves that the depth-bounded exclusion is sufficient whenever the test succeeds.

**Finite automata.** A deterministic automaton summarizes the left half from the outside in. A nondeterministic automaton processes the right half from the head out. Its language overapproximates configurations leading to a final erasure or to an undefined instruction. The proof checks closure under predecessors and rejection of the initial configuration. See [Language](BlankFour/Language.lean) and [AutoProof](BlankFour/AutoProof.lean). This adapts [finite automata reduction](https://wiki.bbchallenge.org/wiki/Finite_Automata_Reduction).

**Finite stack grammars.** Two finite graphs describe possible stacks on either side of the scanned bit. Each vertex stores a top symbol and a flag recording whether the entire stack has any mark. An edge lists one possible tail after a pop. A row joins two vertices, a state and a scanned symbol. Each row certifies a push edge, a safe step, and a successor row for every possible pop. The starting row represents a blank tape. Closure proves that every successor has at least one mark. [`GrammarProof.lean`](BlankFour/GrammarProof.lean) proves this for arbitrary certificates. The construction is related to the [closed position set method](https://wiki.bbchallenge.org/wiki/Closed_Position_Set). Windows, modular counts and run lengths are ways of finding suitable graphs. The graphs themselves contain all the evidence Lean needs.

**The 119 exceptions.** There are 113 grammar proofs, four infinite counters and the two timed leaders. The [registry](BlankFour/Exceptions.lean) checks every code in the exception list.

For the first pair of counters, the key induction moves right across a whole block of marks while preserving a mark somewhere to its left. At the right edge the next round adds two marks. Changing the starting state accounts for the second program. See [Carry](BlankFour/Carry.lean).

For the other pair, a simultaneous induction proves a rightward traversal and a leftward carry. In the carry, an even number of processed marks can be followed by an unprocessed bit. The smaller carries required by the induction use the two parity cases in turn. Both programs reduce to extending an even block by two marks. Their different B0 instructions have the same eventual effect on every encountered B0. See [Double](BlankFour/Double.lean).

## 6. What the extra checks establish

An ordinary successful branch records which table entries were assigned and which score was attained. The check also requires a minimum number of occupied slots and rows, and membership of the score in a bit mask. [Positive witnesses](BlankFour/Scores.lean) prove that every set bit is attainable. The smaller-state upper bounds follow by padding with entirely undefined rows. The proof of the query bound restricts a successful table to the exact instructions used by that run.

For first scores from 48 through 2,566 the checker also requires membership in [a list of partial tables](BlankFour/Longer.lean). If the score exceeds 169 the table is full. Adding the two leaders leaves 23 canonical programs. The proof expands them by all 12 symmetries and checks that the resulting 276 tables are pairwise distinct. The two entries at 709 are separated by a direct comparison of their symmetry classes.

To distinguish returning to A from returning to the exact initial configuration, [Motion](BlankFour/Motion.lean) verifies the number $r$ of right moves in $t$ steps. The signed displacement is $2r-t$. Reflection changes only its sign. [Renewal](BlankFour/Renewal.lean) checks the two sharp bounds on these endpoint conditions.

For the 23 high programs, [After](BlankFour/After.lean) checks each gap to the next blank followed by a proof of permanent nonblankness. The gaps are empty, 1, two successive gaps of 1, 4, or 7. Even the two different programs scoring 709 have the same blank schedule.

For two initial states, call the longer-scoring one A. [Starts](BlankFour/Starts.lean) checks the other three starts only up to the known longer time. Between 78 and 2,566 steps the partial table has at most one vacant slot, so checking every working completion suffices. The two longer programs have independent proofs for each alternative start. The record program started in B returns at step 84.

## 7. Certificate boundaries

The Rust programs suggest proof data. Lean computes the acceptance tests by kernel reduction and proves the implication from acceptance to each mathematical claim. An incorrect route, insufficient simulation horizon, incorrect machine interpretation, or invalid invariant can make a proposed certificate fail its check. The soundness argument does not assume the generator’s search strategy is complete.

The formal development uses the search and certificate approach of the [Busy Beaver Challenge](https://arxiv.org/abs/2509.12337). Attribution and a guide to the standalone package are in the [README](README.md).
