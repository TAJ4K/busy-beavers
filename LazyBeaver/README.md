# A counterexample to Aaronson’s Conjecture 25

[Lean proof](Conjecture25.lean#L925) · [Two-state example](Conjecture25.lean#L479)

**How many different running times can a collection of machines produce?** A machine can have hundreds of instructions and stop after reading the first one. Changing an unused instruction can give us a different machine, yet the running time stays at one step.

Here’s the surprising part. For a large enough number of states, **there are more different one-step machines than there are possible running times for all machines of that size**. The gap grows faster than any fixed power of the number of states.

## Two machines, one running time

In [Aaronson’s model (§1)](https://www.scottaaronson.com/papers/bb.pdf#page=1), a machine starts in state A on a tape filled with zeros that extends forever in both directions. At each step, it looks up its current state and the bit under its head. It either halts or writes a bit, moves one square, and enters the next state. The halt counts as a step.

Here are two complete two-state machines. Only one instruction differs.

| State | Bit read | Machine 1 | Machine 2 |
|:---:|:---:|---|---|
| A | 0 | **Halt** | **Halt** |
| A | 1 | Write **0**, move right, go to B | Write **1**, move right, go to B |
| B | 0 | Write 0, move right, go to A | Write 0, move right, go to A |
| B | 1 | Write 0, move right, go to A | Write 0, move right, go to A |

Both machines read the first row and halt. Under [Aaronson’s rule for counting machines (§5.7)](https://www.scottaaronson.com/papers/bb.pdf#page=19), we can rename states while keeping the start fixed, or swap left and right throughout the table. Neither operation changes a written 0 into a 1. So these machines count separately.

## What the conjecture says

Three quantities describe machines with exactly $n$ working states.

- **Machine count** $D(n)$ counts whole tables, grouping together those related by renaming or reflection. Each group is called a class.
- **Halting times** $R(n)$ lists the different step counts that occur on the blank tape. A million machines halting in one step contribute just one number. Machines that run forever contribute nothing.
- **Lazy Beaver number** $LB(n)$ is the first positive integer missing from $R(n)$. For example, if a list began $1,2,3,5,8,\ldots$, the first gap would be 4.

[Conjecture 25 in Scott Aaronson’s *The Busy Beaver Frontier* (§5.9)](https://www.scottaaronson.com/papers/bb.pdf#page=21) proposes $LB(n)\ge D(n)/n^{O(1)}$. In other words, can we choose a fixed multiplier $c$ and a fixed power $d$ so that, for all sufficiently large $n$,

$$
D(n) \le c n^d LB(n)\,?
$$

**No.** Turn the example into a family by putting the only halt at A reading 0 and filling every other entry freely with a working instruction. Let $D_1(n)$ count the different tables in this family under the same rule. The proof gives, for every fixed $c,d$ and all sufficiently large $n$,

$$
c n^d LB(n) < D_1(n) \le D(n).
$$

The two machines illustrate the idea. The family disproves the conjecture because it works for **every** proposed polynomial, however large its degree.

## Why the count works

### 1. Count the one-step machines

There are $2n$ entries, one for each state and bit. A working instruction has $4n$ choices because it picks a next state, a bit to write, and a direction. Fixing the first halt leaves $(4n)^{2n-1}$ labeled tables.

Write $P=(n-1)!$ for the number of ways to rename the other states. Each class contains at most $2P$ labeled tables, including reflections. Thus

$$
D_1(n) \ge \frac{(4n)^{2n-1}}{2P}.
$$

With two states, for instance, there are $8^3=512$ ways to fill the three unused entries. Both state names are fixed, and each table pairs with a distinct mirror image. That gives **256 classes, all with the same one-step runtime**. We now need to compare this family with the full range of halting times.

### 2. Count descriptions of running times

Pick one machine for each possible halting time. We will describe its run using a table of working instructions with one entry marked “halt here.” The useful restriction is that **every state must appear somewhere as a next state**, even if the run never visits it.

Draw an arrow for each working instruction. Call a state reachable if some path from A leads to it, allowing either bit at each step. This includes A itself. Now choose any of the $P$ renamings.

- At each reachable state, keep the renamed working instructions. Replace each halt with an arrow to A. Mark the entry where the chosen run actually halted.
- At each unreachable state, use the two arrows to record its new and old names. For example, if B became D, make D point to itself on 0 and to B on 1. These extra instructions can all write 0 and move left.

The mark ends the run at exactly the original step. The run never uses the other replacement instructions. Every reachable state except A has an incoming arrow along a path, A has the arrow under the mark, and each unreachable state points to itself.

Why keep the old names? For a fixed original machine, we can recover the new names of all reachable states by following the same paths from A. The remaining states tell us their old names directly. So the $P$ renamings give $P$ distinct descriptions. Two different times can never share a description because playing it back gives just one time.

Read the next state from each entry in a fixed order. Let $Y$ count the lists of $2n$ names that include every state. Each list allows four write-and-move choices per entry and $2n$ possible marks. Since each time accounts for at least $P$ descriptions, the number of distinct times satisfies

$$
|R(n)| \le \frac{Y\,4^{2n}(2n)}{P}.
$$

Dividing by the lower bound from step 1 cancels $P$. What matters now is the fraction of lists that include every state.

$$
\frac{|R(n)|}{D_1(n)} \le 16n^2\,\frac{Y}{n^{2n}}.
$$

### 3. Show that most lists miss a state

For $n\ge 2$, the fraction of all lists missing one particular state is

$$
\left(1-\frac1n\right)^{2n} \ge \frac1{16}.
$$

The fraction equals $1/16$ at $n=2$ and increases thereafter. One way to see this is to take $n$ copies of $1-1/n$ and one copy of 1. Their average is $1-1/(n+1)$. Replacing all the numbers by their average can only increase their product, by the arithmetic–geometric mean inequality.

**Does the same bound hold once we require other states to appear?** Yes. Take a first list containing all states required so far, and a second list missing the next state, say C. Swap the two entries wherever the first list says C.

```text
                 Before            After
First list       A C B C A B       A B B A A B
Second list      B B A A B A       B C A C B A
```

The first list still contains A and B, and now misses C. We can undo the swap by finding every C in the second list. So different starting pairs always give different results.

Suppose $a$ lists meet the previous requirements and $b$ of them miss C. Before the swap, we have $a$ choices for the first list and $(n-1)^{2n}$ for the second. Afterward, there are at most $b$ choices for the first and $n^{2n}$ for the second. Hence

$$
a(n-1)^{2n} \le b n^{2n}.
$$

Thus at least $1/16$ of the remaining lists miss the next state. Requiring all $n$ states in turn leaves a fraction of at most $(15/16)^n$.

### 4. Bound the first gap

If there are $r$ distinct times, at least one of the first $r+1$ positive integers must be missing. Since time 1 occurs, $LB(n)\le |R(n)|+1\le 2|R(n)|$. Combining the counts gives

$$
\boxed{\displaystyle
\frac{LB(n)}{D_1(n)} \le 32 n^2 \left(\frac{15}{16}\right)^n
}
\qquad(n\ge 2).
$$

Multiplying the right side by any fixed $c n^d$ still leaves a quantity that tends to zero. Eventually it is below one, which gives the strict reverse of the proposed inequality.

## A concrete counterexample for any proposed bound

For nonnegative integers $c,d$, set $L=11(d+3)$. The proof works for **every**

$$
n \ge L\max\{L,32c\}.
$$

For example, $c=d=1$ gives $L=44$. From $n=1{,}936$ onward, $D(n)>n\,LB(n)$. This is a sufficient threshold. Smaller values may work too. Any fixed positive real coefficient or exponent can be rounded up to an integer.

The 11 comes from $(16/15)^{11}>2$. Put $m=\lfloor n/L\rfloor$. At the stated threshold, $m\ge L$ and $m\ge32c$, so $n<(m+1)L\le2m^2<2^m$. The last inequality holds from $m=7$ onward by induction. There are enough blocks of eleven factors for $(16/15)^n$ to exceed $(2^m)^{d+3}$, which in turn exceeds $32c n^{d+2}$.

## Verify

Run this from the repository root with Lean 4.19.0.

```sh
lake build LazyBeaver
```
