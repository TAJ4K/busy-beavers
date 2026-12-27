# Blanking Beavers

Start a Turing machine on an all-zero tape. Suppose it writes a mark on step one. When does the tape first become blank again? Count from the start, including the step that erases the final mark. The head can be anywhere. Write $\mathrm{BLB}(s,c)$ for the longest such first return with $s$ states and $c$ symbols, including zero.

These five tables give **lower bounds**. Lean proves for each table that the tape stays nonblank at every positive time before the stated return. All upper bounds below apply to the individual machines. The exact maxima for these five cases remain open.

For four states and two symbols, the [optional standalone project](../BlankFour/README.md) proves the exact maximum of **32,779,477** steps and lists every possible nontrivial first return.

## Two search problems

[Nick Drozd’s October 2026 survey](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html) asks for good examples with two states and five symbols, and with six states and two symbols. Both machines below return to blank **exactly once** and then run forever.

### Two states, five symbols

~~~text
1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB
~~~

The [exact return time](FiveColors/score.txt) has **7,423 digits**. It lies strictly between $1.37\times10^{7422}$ and $1.38\times10^{7422}$. The machine reaches blank in B and moves left forever printing twos. The proof takes advantage of that last fact. An earlier blank in either state would force a later recurrence of a B-blank, which is impossible.

[Derivation](FiveColors/README.md) · [Lean](FiveColors.lean#L75) · [Independent replay](FiveColors/replay.py)

### Six states, two symbols

~~~text
1RB0LF_1LC0RE_0LE0LD_1LA0LC_1RE1RD_0LC1LF
~~~

Write $T(0)=1$ and $T(h+1)=10^{T(h)}$. Thus $T(h)=10\uparrow\uparrow h$. The first return time $t$ satisfies

$$
T(85)<t<T(86).
$$

The machine spends three counter marks per round to replace a gap of length $k$ with one of length $8\cdot2^k$. It completes 84 rounds before its final sweep. The starting point was the [seven-state Busy Cleaner](https://wiki.bbchallenge.org/w/index.php?title=Blanking_Beaver&oldid=13091). The [derivation](Six/README.md#origin-and-credits) describes the state merger and the other changes.

[Proof guide](Six/README.md) · [Lean](Six.lean#L12) · [Exact recurrence](Six/Clock.lean)

## Larger binary machines

Set $L=(2^{131}-5)/3$. Each interval gives strict lower and upper bounds for the first positive blank time. The Busy Cleaner erases its last mark and halts in the same transition.

| Machine | Lower bound | Upper bound | After the return | Lean |
| --- | --- | --- | --- | --- |
| [Seven states](Seven/README.md) | $T(T(L+1))$ | $T(T(L+2))$ | No further blank | [Certificate](Seven.lean#L12) |
| [Eight states](Eight/README.md) | $T(T(T(T(85))))$ | $T(T(T(T(86))))$ | Exactly one further blank | [Certificate](Eight.lean#L15) |
| [Eight-state Busy Cleaner](Eight/README.md) | $T(T(T(10)))$ | $T(T(T(11)))$ | Halted | [Certificate](Eight.lean#L30) |

The [Busy Beaver Wiki](https://wiki.bbchallenge.org/w/index.php?title=Blanking_Beaver&oldid=13091) lists the earlier examples. The scores here improve on those entries. Ordinary Busy Beaver maximizes halting time with no restriction on the final tape. These results leave the primality of its unknown records open.

## Check the proofs

Run the following from the repository root using Lean 4.19.0 and its bundled standard library.

~~~sh
lake build BlankingBeavers
lake env lean BlankingBeavers/Results.lean
~~~

[Results.lean](Results.lean) imports all five certificates and prints their axiom dependencies. The checks use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Each guide links to the executable table, the ordinary tape semantics, the exact timing proof and the source credits.

The binary examples share a [machine model](Model.lean), a [tape representation](Tape.lean) and a [maximum over finite tables](Maximum.lean). The two-state, five-symbol proof has its own [model](FiveColors/Core.lean) and [maximum over tables](FiveColors/Max.lean). No Python installation or external solver is required for the proofs.
