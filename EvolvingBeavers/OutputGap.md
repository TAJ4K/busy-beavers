# Runtime vs. output

[Evolving Beavers](README.md) · [Lean proof](OutputGap.lean#L1013)

Take the same halting programs of at most $n$ bits. Let $T(n)$ be
their longest runtime and $X(n)$ the largest integer they print.
If none halt, both records are zero.

**The runtime gives a deadline. The largest output can hide the program
length.** For one optimal language, the next runtime always takes
constant advice, yet even an upper bound on the next output sometimes
requires logarithmically many bits.

## How large is the gap?

Write $K(y\mid x)$ for the fewest extra bits a fixed optimal decoder
$U$ needs to produce $y$ given $x$. For the language we construct,
$K(T(n+1)\mid T(n))=O(1)$ for every $n$.
For every sufficiently large $k$, there is an $n$ between
$4\cdot2^k+8$ and $5\cdot2^k+8$ for which

$$
\min_{y\ge X(n+1)} K(y\mid X(n))>k.
$$

In other words, every message of at most $k$ bits either gives too
small an answer or fails to finish. The [lower bound](OutputGap.lean#L804)
applies to every upper bound, however loose. The construction does
not give a way to recognize which lengths are hard.

With $n$ supplied, a constant number of extra bits suffices for
[every optimal printer](OutputGap.lean#L903).

$$
K(X(n+1)\mid n,X(n))=O(1).
$$

Here an [optimal printer](OutputGap.lean#L459) can reproduce any other
effective prefix-free printer’s outputs with constant overhead in
program length. The [paired clock](OutputGap.lean#L999) assigns a
checkable timestamp to each halting program.

## Why the index helps

Let $C$ be a fixed optimal reference clock. Its time is the first
certificate number for a halting computation. It includes both the
output and a machine verification of the computation. Write $B$ for
its record function. It has $B(0)=0$.

An optimal printer $P$ can print the times of $C$ with some fixed
length overhead $a$, so $B(n-a)\le X(n)$, using truncated subtraction.
With $n$ and $X(n)$ one can simulate through that deadline and
compute $B(n-a)$ exactly.

Conversely the reference clock can enumerate every output of $P$ on
words of length at most $n+1$ by certificate number $B(n+1+b)$ for a
fixed $b$. A jump of the fixed distance $a+1+b$ costs only a constant
number of bits. This gives a deadline even when $n<a$.
Taking the largest certified output now gives $X(n+1)$.

Consequently the [cost from $X(n)$ alone](OutputGap.lean#L936) is at most
$K(n\mid X(n))+O(1)$, hence at most
$\log_2 n+2\log_2\log_2 n+O(1)$. The next construction shows why the
index cannot always be recovered cheaply.

## How to defeat every short hint

Keep the current output $x$ fixed and try to force the next output
above every prediction made with at most $k$ bits. Whenever a hint
succeeds, raise the target beyond its answer and move to a shorter
program length. There are more lengths available than possible hints.

Take simultaneous experiments for $k=0,1,\ldots$. Experiment $k$
uses rows $l=4\cdot2^k$ through $h=5\cdot2^k$.
Row $i$ corresponds to budget $n=i+8$.

The experiment has a current row $i$, a start stage $s$, and a
stage $e$ when it entered the current row. Initially $i=h$ and
$s=e=0$. A visit issues two descriptions.

| Budget | Output |
| --- | --- |
| $i+8$ | $x=2s$ |
| $i+9$ | $y=2e+1$ |

Keep the two descriptions unchanged while waiting in a row.
At each stage $t$ take the first applicable action.

1. If a reference event occurs in row $i$ at $t+1$, restart at $h$
   with $s=e=t+1$. The event rule is explained below.
2. If $i>l$ and the decoder $U$ on input $x$ with at most $k$ extra bits
   has returned a number at least $y$, descend one row, keep $s$
   and set $e=t+1$. Only certificates and answers smaller than $t$
   are considered. Every fixed valid answer is eventually considered.
3. Otherwise stay in the current row.

The input $x$ stays the same throughout a descent. Each new challenge
asks for an answer larger than every answer charged earlier in that
descent. A program for $U$ therefore pays for at most one move.
There are $2^k+1$ rows and at most $2^k$ answers from programs
of length at most $k$ on a common input, by prefix freedom.
Thus even at the bottom row there cannot be one more successful answer.

There are finitely many reference events through row $h$. After the
last one, the row can only decrease. The experiment settles at
some row $i$ with no successful answer. At that row, no description
of at most $k$ bits given $x$ can output any number at least $y$.

## Paying for the descriptions

The [three-choice construction](Choices.md) already allocates a
prefix word of length $i+7$ to each event in row $i$ of the reference
clock. It uses a seed event at zero. A halt in row $j$ at time $r$
causes an event in every row $i\ge j$ at stage $j+r+1$.
Every event in a row is an event in all higher rows.

Use the word of the most recent event in row $i$. Two visits to
the same row with different state necessarily have a restart between
them. The first such restart takes place at some row at most $i$,
so there is a new event in row $i$. The visits use different words.
Distinct experiments have disjoint row ranges.

Prepend the bit `1` for the even output and `01` for the odd output.
On the prefix `00000001`, simulate the optimal reference printer.
This gives an enumerable prefix-free graph that includes a fixed
interpreter prefix for every source. The Lean lemmas `ticket_prefix`,
`ticket_enum` and `universal_source` verify these points.

## Why the even number really is the maximum

Let $i,s,e$ be the final state for a sufficiently large $k$.

- There can be no reference event in row $i$ after $s$. Any such
  event would have restarted the experiment, because the current
  row from $s$ onward was always at least $i$. Thus $B(i)\le 2s$,
  and the reference printer branch cannot exceed $2s$ at budget $i+8$.
- Earlier starts of this experiment put out numbers smaller than
  $2s$. Since stage $s$ the experiment has visited only rows at
  least $i$, so every odd output requires at least $i+9$ bits.
- Later experiments use longer words. Earlier experiments use words
  shorter than $i$ by a gap growing with $k$. Once the gap absorbs
  the fixed overhead for the reference clock to dominate this entire
  printer, all their outputs are at most $B(i)$.

Hence $X(i+8)=2s$ and $X(i+9)\ge 2e+1$. The failure to answer the
final challenge proves the lower bound. The argument uses the
printer's own eventual compiler overhead only in the proof, so its
construction needs no prior knowledge of that constant.

The [paired clock](OutputGap.lean#L1002) uses the first certificate
number as its time. The output lower bound depends only on which
programs print which numbers. The runtime bound holds for any clock
meeting the [model assumptions](README.md#model-and-verification).
