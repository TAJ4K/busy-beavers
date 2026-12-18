# Busy Beavers

## Lazy Beaver

[Aaronson’s Conjecture 25](https://www.scottaaronson.com/papers/bb.pdf#page=21) is false.

$$
\lim_{n\to\infty}\frac{n^d\,LB(n)}{D(n)}=0 \qquad \text{for every fixed } d\ge 0.
$$

[Proof](LazyBeaver/README.md) · [Lean](LazyBeaver/Conjecture25.lean#L925)

## Evolving Beavers

For [bit programs](https://www.scottaaronson.com/papers/bb.pdf#page=19) in an optimal prefix-free language, constant advice suffices at every length.

$$
K\big(B(n+1)\mid B(n)\big)=O(1).
$$

[Proof](EvolvingBeavers/README.md) · [Arbitrary jumps](EvolvingBeavers/Jumps.md) · [Lean](EvolvingBeavers/ConstantAdvice.lean#L1182)

---

Verify both with `lake build` · Lean 4.19.0 · Standard library only
