# How much does a jump cost?

[One step](README.md) · [Lean proof](JumpCost.lean#L1034)

Let $B(n)$ be the longest halting time for programs of at most $n$ bits in the [same model](README.md#model-and-verification). Write $K(y\mid x)$ for the length of the shortest prefix-free message that lets a fixed optimal decoder produce $y$ given $x$.

For any starting length $n$ and distance $d$,

$$
K(B(n+d)\mid B(n)) = d + K(d\mid B(n+d)) + O(1).
$$

The constant is independent of both $n$ and $d$. The cost is one bit per step plus the cost of specifying **how far we jumped**, given the destination record.

For a fixed jump, say ten steps, the decoder can have the number ten built in. The cost then stays bounded however large $n$ gets. If the distance varies, the extra cost matters.

## Why the destination appears

The [balance theorem](JumpCost.lean#L884) says the forward message costs $d$ bits more than the reverse message, up to a fixed constant. Going backward is simpler.

- Given the later record and $d$, recover its length within a bounded offset. Then run all programs of the earlier lengths through the later deadline. Every program of those lengths that will ever halt has already halted.
- Given both records, recover both lengths within bounded offsets. Subtract to get $d$.

So [going backward](JumpCost.lean#L1007) costs exactly as much as specifying the distance, up to a constant.

## Which bounds work for every distance?

Suppose we allow $d+G(d)+O(1)$ bits. For a nonnegative integer function $G$ computable in the [formal model](BitMachines.lean#L784), this works for all $n,d$ exactly when

$$
\sum_{d=0}^{\infty}2^{-G(d)} < \infty.
$$

The [same criterion](AdviceSeries.lean#L484) holds even if the decoder gets both lengths for free.

For example, rounding overheads up to whole bits, $\log_2(d+2)$ **fails** because the harmonic series diverges. Doubling it **works** because the sum of reciprocal squares converges. A [tighter upper bound](AdviceSeries.lean#L122) uses just $\log_2 d+2\log_2\log_2 d+O(1)$ extra bits for large $d$.

The reason is the same space constraint that limits prefix-free codes. If the sum is finite, a constant number of extra bits makes room for a code for every distance. For the converse, take many starting lengths just below a common destination that is a power of two. Their records identify the starting lengths up to bounded offsets, and rounding up recovers the common destination length. The jump formula then forces short descriptions of all those distances given the same destination record. Their total weight must fit within one.
