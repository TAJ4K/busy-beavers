# A two-state blanker with a 7,423-digit first-return time

[All blanking results](../README.md) · [Lean certificate](../FiveColors.lean)

The machine `1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB` gives

$$
\mathrm{BLB}(2,5)\ge T>10^{7422},\qquad
1.37\cdot 10^{7422}<T<1.38\cdot 10^{7422}.
$$

The exact integer [`steps`](Check.lean#L117) begins `13716071394882869088` and ends `00494432626521531793`. The [main theorem](../FiveColors.lean) counts one step per transition on an integer-indexed tape. The tape is blank precisely at times $0$ and $T$. At $T$ the machine is in state B, with the head displaced from the origin. It then moves left forever printing twos.

The [full decimal expansion](score.txt) is odd and composite. The [proof of divisibility](Factors.lean) shows that $3$, $7$, $79$, $18917$ and $31873$ each divide $T$ exactly once.

| State | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| A | 1RB | 4RA | 1RA | 4RB | 0LA |
| B | 2LB | 3LA | 0RB | 4RA | 2RB |

This addresses Search 1 in [Nick Drozd's October 2026 survey](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html). The survey reports an unrecorded result near $10^{100}$. The [Busy Beaver Wiki table](https://wiki.bbchallenge.org/wiki/Blanking_Beaver) lists $>10^{32}$ for a different machine. Both are below the scale of this witness. The true maximum remains unknown.

## Why the clock can be computed

Write $C(L,n)$ for state B scanning the **last** cell of a word $L$ with $n$ twos on its right and zeros further out. If $L$ is empty it scans the immediately preceding zero. Write $D(L,n)$ for state A scanning the **first** of those twos, or a zero if $n=0$. Words here run left to right. In the [Lean proof](Sweeps.lean) each side is indexed starting at the head.

* From B at the first of $n$ twos, the machine erases them in $n$ steps. If allowed to continue, it writes $n+1$ twos on the return sweep. This reaches $C(L,n+1)$ in $2n+1$ total steps.
* From $C(L4,n)$ it takes $4n+7$ steps to reach $C(L,n+3)$. The four first becomes a two and then disappears.
* From $C(L11,n)$ three instructions produce two fours and enter the rightward erasure. Thus $C(L44,n+1)$ is reached in $2n+4$ steps. Applying the four rule twice gives $C(L,n+7)$ in $10n+38$ total steps.
* From $D(L,n)$ the machine writes $n+1$ ones, then enters $C(L1^{n+1},1)$ after $n+2$ steps. With $k=\lfloor(n+1)/2\rfloor$, removing $k$ pairs of ones reaches $C(L1^{(n+1)\bmod2},1+7k)$ after $n+2+35k^2+13k$ total steps.

The [checker](Cursor.lean) stores the two short words around the head and the length of a trailing block of twos. It uses these formulas or ordinary transitions, with an exact cost for every operation. The kernel checks [15 consecutive segments](Check.lean) totaling 116,281 checker operations from the initial blank to the B-blank. The [independent search and replay](replay.py) uses another representation. It starts after the first A0 and B0 steps and counts 6,820 expansions. Running it with `--search` screens 400 options for A3 and B4. Its cutoffs affect candidate selection only. The Lean proof uses the table and verifies every checkpoint directly. The default Python replay reproduces all 7,423 digits of the Lean integer.

## Why this is a first return

In a two-state machine, if B on blank can never blank again, then **any** B-blank endpoint of the run from A is the first positive blank. An earlier B-blank would recur, and an earlier A-blank would make the head-relative trajectory periodic, again forcing a B-blank recurrence. Here B0 prints 2, moves left, and remains in B. The [general endpoint lemma](Core.lean) therefore removes the need to check intermediate tapes, including those inside the compressed sweeps. The [absolute-tape proof](Tape.lean) transfers this reasoning to the ordinary integer-indexed tape.

## A limitation on extensions of Yuan's machine

Daniel Yuan's [2024 two-state machine](https://groups.google.com/g/busy-beaver-discuss/c/PGOBAz46K6I) starts with A0 = 1RB, A1 = 3LA and B1 = 2LA. [Three entries alone](Frontier.lean) rule out every two-state completion as a blanker, even if extra colors are introduced. The leftmost 1 survives until the head reads it. Either state then leaves a mark, moves left into A on fresh blank, and A0 plants a new leftmost 1. The more general `Protected` criterion allows an entire set of marks. This argument assumes those three entries stay fixed and that the machine still has only two states.

## Verification

From the repository root with Lean 4.19.0 installed, run

~~~sh
lake build BlankingBeavers.FiveColors
lake env lean BlankingBeavers/FiveColors.lean
~~~

The blanking proofs build with warnings treated as errors. The numerical checks run in Lean's kernel. The main axiom checks use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The namespace `BusyBeaver.BlankFiveColors` defines [`BLB m`](Max.lean) as the maximum over total two-state tables on $m$ symbols with initial state A. The following declarations are in `BusyBeaver.BlankFiveColors.Five`.

| Declaration | Claim |
| --- | --- |
| `program` | The executable table renders as the string above. |
| `first`, `only` | First return and all blank instants, including absolute coordinates. |
| `result` | The digit count, the lower bound, the terminal state and displacement from the origin. |
| `spin` | Every head position, state and tape symbol after the return, relative to the head at time $T$. |
| `magnitude`, `factors` | Leading digits and exact multiplicity of five prime divisors. |

For an independent calculation with Python 3.10 or later, change to this directory and run `python replay.py`. The last line should equal [score.txt](score.txt). To repeat the smaller search run `python replay.py --search`. Neither Python nor any generated proof object is required to build the Lean package.
