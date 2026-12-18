# Three choices

[Evolving Beavers](README.md) · [Lean proof](Schedule.lean#L760)

**Two hints cannot cover every length. Three can.** The lower bound
holds even if the decoder knows the length and only has to produce
an upper bound. The upper bound comes from one [constructed clock](ThreeChoices.lean#L921)
that gives exact answers without the length. It uses checkable
timestamps, so the result concerns [abstract clocks](README.md#model-and-verification).

## What if the number of choices changes?

At step $i$ a predictor gets the current runtime record and an integer
in $\{0,\ldots,b(i)-1\}$. It uses one fixed partial program. At least
one choice must produce the correct next record. Other choices can be
wrong or diverge.

For a positive primitive-recursive schedule $b$, the
[schedule theorem](Schedule.lean#L723) gives an exact test. There must
be a fixed $M>0$ such that, starting anywhere, the next $M$ steps
allow more than $2^M$ different sequences of hints.

$$
\prod_{i=n}^{n+M-1} b(i)>2^M \qquad\text{for every }n.
$$

| Choices per step | Why it works or fails |
|---|---|
| Always two | Exactly $2^M$ sequences, so the strict inequality fails. |
| Always three | One step suffices since $3>2$. |
| Alternate one and five | Every pair of steps gives $5>4$ sequences. |
| Alternate one and four | Every even block gives equality. Odd blocks starting with one fall short. |

The following three statements are equivalent.

1. Some optimal clock permits exact prediction from these choices and
   the current record alone.
2. Some universal clock permits upper bounds with these choices, the
   current record and the index $i$.
3. The schedule passes the product test above.

## Why two choices fail

Write $B_i$ for the runtime record of a universal clock and
$V(n,d)=\prod_{i=n}^{n+d-1} b(i)$. A sequence of choices on this
interval can be sent as a single integer below $V(n,d)$ in mixed radix.
Bounded simulation converts an upper bound into an exact record.

Suppose $d$ is the first distance satisfying an effective condition on
$n,d$ and a parameter $q$. The decoder can then obtain the distance
without a delimiter. From $B_n$ it can find $n$ up to a bounded offset.
Supply the offset, a self-delimiting description of $q$, then the packed
choices. This gives

$$
K(B_{n+d}\mid B_n)\le
\lfloor\log_2 V(n,d)\rfloor + 3\lfloor\log_2 q\rfloor+O(1).
$$

Set $\lfloor\log_2 0\rfloor=0$. The decoder reads a fixed number of
bits once $n,q$ are known. The Lean proof checks prefix freedom even
on bad words.

Apply the estimate to two stopping rules.

- Stop at the first $d$ with $V(n,d)2^q\le 2^d$. The [jump identity](Jumps.md)
  gives a lower bound of $d-O(1)$, so for a sufficiently large fixed
  $q$ this stop can never occur. Thus the possible deficit of
  $\lfloor\log_2 V(n,d)\rfloor$ relative to $d$ is uniformly bounded
  on all intervals. Call the bound $a$.
- For a new parameter $k$ stop at the next multiple of $m=2^{k+2}$.
  At each such endpoint $j$ there is a distance $2^k\le d\le2^{k+1}$
  with $K(B_j\mid B_{j-d})\ge d+k-O(1)$. The distance itself must
  sometimes cost $k$ bits given $B_j$, by counting. Choose $k$ large
  enough that $k-3\lfloor\log_2 k\rfloor-O(1)>2a$. Each aligned
  block then has a suffix with more than $2a$ surplus bits.

Every interval of length $2m$ contains such a suffix. The portions
before and after it can each lose at most $a$. The whole interval has
strictly positive surplus. In particular, any two-choice predictor
fails in every sufficiently long interval.

There is a [version for separate self-delimiting messages](StreamCost.lean#L662) whose lengths
may vary. For each fixed decoder there are $\epsilon>0$ and $c$ such
that the total length on every successful interval of $d$ steps is at
least $(1+\epsilon)d-c$. The index and current record may be given
for free at each step. The proof uses the same two stopping rules,
concatenating messages as the decoder goes.

## Constructing a clock that meets the bound

Assume the product condition. Ignore a fixed finite initial segment of
$b$ for now. Take an optimal reference clock. Let $c_i(s)$ count its
programs of length $i$ halting at time $t$ with $i+t<s$. At stage $s$
set

$$
R_i(s)=c_i(s)+\left\lfloor R_{i+1}(s)/b(i)\right\rfloor,\qquad
H_n(s)=\sum_{i=0}^n R_i(s).
$$

Compute backward from $R_i(s)=0$ for $i\ge s$.
Put an event in row $n$ at stage zero and at every stage when $H_n$
increases. Events persist in all higher rows.

### Fitting the events into a prefix code

Start with $W_0=1$ and set
$W_{i+1}=2+\lfloor 2W_i/b(i)\rfloor$. Expanding over $M$ steps
bounds the contribution of $W_i$ to $W_{i+M}$ by
$2^M W_i/(2^M+1)$. The other contributions are bounded in terms of
$M$ alone. Hence all $W_i$ are bounded by a constant $C$.

At a fixed stage,

$$
2W_iR_i\le 2W_i c_i + (W_{i+1}-1)R_{i+1}.
$$

Multiply by $2^{-i-1}$ and sum. The terms with $W_iR_i$ cancel apart
from the boundary, leaving $\sum_i2^{-i}R_i\le C$ by Kraft's inequality
for the reference clock. Summing the $R_i$ into $H_n$ costs at most
a factor two. The seed events have total weight two.
Thus a fixed extra length suffices for all the events. The Lean proof
constructs the actual words by allocating dyadic subintervals.

### Reading one choice

Use one prefix to retain the original printer and another for event words.
The latter receive timestamps encoding the pair $(n+1,s)$, increasing
in either coordinate, large enough to dominate the original halts they
represent. The record in row $n$ identifies its last event stage $s$.

After $s$, all the $R_i$ with $i\le n$ are constant. In particular
$\lfloor R_{n+1}/b(n)\rfloor$ cannot change. Therefore $H_{n+1}$ can
increase by at most $b(n)-1$ more units. Supply its exact remaining
increase. The decoder searches from $s$ for the first time the indicated
level is reached. This gives the final event in the next row.

Finally choose the fixed initial length overhead large enough for the
code and with at least two choices just before the first positive record.
The product condition ensures such indices exist arbitrarily far out.
Until then the record is zero. One choice keeps it zero and another
supplies the first positive record, a fixed integer. This handles
all budgets [without sending the index](ThreeChoices.lean#L912).
