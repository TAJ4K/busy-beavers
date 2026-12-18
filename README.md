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

---

Verify all results with `lake build` · Lean 4.19.0 · Standard library only
