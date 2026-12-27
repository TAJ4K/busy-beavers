# Busy Beavers

## Lazy Beaver

[Aaronson’s Conjecture 25](https://www.scottaaronson.com/papers/bb.pdf#page=21) is false.

$$
\lim_{n\to\infty}\frac{n^d\,LB(n)}{D(n)}=0 \qquad \text{for every fixed } d\ge 0.
$$

[Proof](LazyBeaver/README.md) · [Lean](LazyBeaver/Conjecture25.lean#L925)

## Evolving Beavers

In an optimal prefix-free language, constant advice suffices to get the [next runtime record](https://www.scottaaronson.com/papers/bb.pdf#page=19) at every bit length.

$$
K\big(B(n+1)\mid B(n)\big)=O(1).
$$

| Result | Advice required |
|---|---|
| [Aaronson (2020)](https://www.scottaaronson.com/papers/bb.pdf#page=17) | $O(\log n)$ |
| [Terris (2025)](https://tkterris.github.io/2025/03/13/evolving-busy-beavers.html) | $O(\log\log n)$ for almost all $n$ |
| **Ours** | $O(1)$ **for every $n$** |

[Proof](EvolvingBeavers/README.md) · [Arbitrary jumps](EvolvingBeavers/Jumps.md) · [Lean](EvolvingBeavers/ConstantAdvice.lean#L1182)

### Runtime vs. output

In one optimal language, these bounds hold for **the same set of halting programs**.

| Given | Advice needed for the next record |
|---|---|
| Longest runtime | $O(1)$ for every $n$ |
| Largest integer printed | $\Omega(\log n)$ infinitely often, even for an upper bound |
| Largest integer printed and $n$ | $O(1)$ for every $n$ |

[Construction](EvolvingBeavers/OutputGap.md) · [Lean](EvolvingBeavers/OutputGap.lean#L1013)

### Three choices

No optimal clock works with just two possible hints at every length. **Three suffice** for one optimal abstract clock.

[Proof and schedule theorem](EvolvingBeavers/Choices.md) · [Lean](EvolvingBeavers/Schedule.lean#L760)

## Blanking Beavers

How long can a machine run before its tape is blank again?

### Four states, two symbols

$$
\mathrm{BLB}(4,2)=32{,}779{,}477.
$$

Lean proves that [Nick Drozd’s machine](https://nickdrozd.github.io/2021/07/11/self-cleaning-turing-machine.html) attains the maximum and is unique up to reflection and renaming states. The next best first return takes 66,345 steps. The proof covers all four-state binary machines and answers [Drozd’s first proof problem](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html).

[Standalone project](BlankFour/README.md) · [Proof guide](BlankFour/PROOF.md) · [All 148 nontrivial scores](BlankFour/Witnesses.csv) · [Lean](BlankFour/BlankFour.lean#L90)

### Longer runs

Two lower bounds for [Drozd’s search problems](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html) are

$$
\mathrm{BLB}(2,5)>10^{7422},\qquad
\mathrm{BLB}(6,2)>10\uparrow\uparrow85.
$$

Both machines return to blank exactly once. The first has a [7,423-digit step count](BlankingBeavers/FiveColors/score.txt). The second takes more steps than a tower of 85 tens.

[All five machines](BlankingBeavers/README.md) · [Two states](BlankingBeavers/FiveColors/README.md) · [Six states](BlankingBeavers/Six/README.md) · [Lean](BlankingBeavers/Results.lean)

---

Verify the main library with `lake build` · [Optional four-state check](BlankFour/README.md#check-the-proof) · Lean 4.19.0 · Standard library only
