# Evolving Beavers

[Lean proof](ConstantAdvice.lean#L1182) · [Runtime vs. output](OutputGap.md) · [Three choices](Choices.md) · [Arbitrary jumps](Jumps.md)

Suppose you know the longest time any halting program of at most $n$ bits can run. How much extra information do you need to determine the record when programs get one more bit?

**A constant number of bits suffices for every $n$.** The same decoder works at every length. It receives the current record and a short hint. It can even recover the length it needs without being given $n$.

This answers the bit-program question in [Aaronson’s *The Busy Beaver Frontier*, §5.5](https://www.scottaaronson.com/papers/bb.pdf#page=19) under the assumptions below. [Trevor Terris (2025)](https://tkterris.github.io/2025/03/13/evolving-busy-beavers.html) obtained $O(\log\log n)$ advice bits for almost all lengths. Counting a Turing machine’s states is a separate problem.

## What the hint tells us

Write $B(n)$ for the record on empty input, or zero if nothing halts. Imagine that $B(n)=100$ and the hint says **two more programs will halt**. Run all programs of length $n+1$ in parallel through step 100. Keep going. If the two new halts occur at steps 132 and 170, the next record is 170. If the hint says zero, the record stays at 100.

The hard part is knowing when to stop waiting. There are $2^{n+1}$ possible strings of the new length. Why should the number of late halts always fit into a fixed number of bits?

## Why only a bounded number can halt late

The programs are **prefix-free**. No halting program begins with a shorter halting program. Think of a $k$-bit program as occupying a fraction $2^{-k}$ of all infinite bit strings. These fractions never overlap, so their sum is at most one.

Group the halts of each length $k$ in order of time, in batches of $2^{2q}$ programs. For now, fix $q$ and use lengths $k\ge 2q$.

1. **Pay for a short description.** Each complete batch has total weight $2^{2q}2^{-k}=2^{-(k-2q)}$. This pays for a description of its finishing time using $k-2q$ bits. The [explicit allocation](ConstantAdvice.lean#L547) uses one extra bit for rounding. Ties can share a description.
2. **Choose the batch size once.** Write $q$ zeros followed by a one in front of the description. That gives a single prefix-free code for all batch sizes, at a total cost of $k-q+2$ bits. The [optimality assumption](ConstantAdvice.lean#L879) adds a fixed overhead $c$ to produce a program running at least as long as the described time.
3. **Set $q=c+3$ and $k=n+1$.** The resulting program has at most $n$ bits. Every complete batch must therefore finish by $B(n)$. Only an incomplete batch can remain. For $k<2q$, there are fewer than a batch of strings to begin with.

That leaves [fewer than $2^{2q}$ late halts](ConstantAdvice.lean#L965), a bound independent of $n$.

## How the decoder finds the length

The same record can appear at several lengths. But one fixed number $g$ of extra bits always suffices to beat a record. A program can describe the old runtime plus one, and optimality converts that description into a longer run. A fixed program handles the case where nothing has halted.

Given a positive record $p$, search for the shortest program that halts at exactly step $p$. Each test takes finite time. If the shortest length is $k$, then $k\le n<k+g$. For $p=0$, take $k=0$. The [second part of the hint](ConstantAdvice.lean#L1047) is simply the offset $n-k$.

Both numbers in the hint are bounded. Their values can depend on $n$ and need not be computable. The decoder may run forever on a wrong hint. The theorem bounds the amount of information, with no guarantee of a fast answer.

## Runtime vs. output

A runtime record of 100 tells you that every program of the allowed length that will ever halt has done so by step 100. A maximum output of 100 gives no such deadline. A program might spend a million steps computing the number 7.

This difference matters even when we use **exactly the same halting programs** for both records. For one optimal printer, knowing the largest number printed can leave us needing at least $\lfloor\log_2 n\rfloor-2$ extra bits just to give an upper bound on the next maximum. This happens infinitely often. Give the decoder $n$ as well, and a constant number of bits suffices for the exact answer for every optimal printer.

[How the construction works](OutputGap.md) · [Lean proof](OutputGap.lean#L1013)

## Three choices

How small can the set of hints be? Imagine a decoder with two buttons. At each length, someone who knows the answer gets to press the better button. Even if the decoder also knows $n$, there will be lengths where neither button produces a large enough number.

With **three buttons**, there is an optimal clock for which one button always gives the exact next runtime, even without $n$. The correct button can change at every step. Three choices fit in two bits.

The [schedule theorem](Choices.md) also covers a changing number of buttons. Alternating between one and five works for some optimal clock. Alternating between one and four fails for every optimal clock.

[Three-choice construction](ThreeChoices.lean#L921) · [Schedule theorem in Lean](Schedule.lean#L723)

## Model and verification

The language must support testing whether a program halts at a given step. It must also be able to turn any effective prefix-free description of a number $x$ into a program that runs for at least $x$ steps, with constant overhead in program length. Printing $x$ symbols one at a time suffices.

The clocks in the two constructions assign timestamps to halts. Given a program and a proposed time, a finite test checks whether it halts at that time. The three-choice minimum concerns this abstract model. The proof leaves the minimum for a particular physical instruction set open.

Lean includes an [explicit optimal example](OptimalClock.lean#L538), a [decoder](ConstantAdvice.lean#L1122) in the [binary tape model](BitMachines.lean#L1136), and the [conditional complexity bound](JumpCost.lean#L1051). Run this from the repository root.

```sh
lake build EvolvingBeavers
```
