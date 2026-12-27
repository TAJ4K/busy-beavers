# A six-state blanker beyond a tower of 85 tens

[All blanking results](../README.md) · [Lean certificate](../Six.lean)

~~~text
1RB0LF_1LC0RE_0LE0LD_1LA0LC_1RE1RD_0LC1LF
~~~

Started on a blank tape, this binary machine leaves a mark on the first step. It reaches a blank tape again **exactly once**, entering state D at time $t$. Lean proves

$$
10\uparrow\uparrow85 < t < 10\uparrow\uparrow86,
\qquad
\mathrm{BLB}(6,2) \ge t .
$$

Here $T_0=1$, $T_{h+1}=10^{T_h}$ and $10\uparrow\uparrow h=T_h$. The upper bound concerns this table alone. The maximum over six-state machines remains open.

The exact step count is the integer defined by the recurrence below. It is odd. The primes $7,11,13,67$ each divide it exactly once. Its last 100 decimal digits are

~~~text
4685179799532386275478966957648804020514991483801661884206201000951477482918650347870445050829762077
~~~

## Check the proof

From the repository root with Lean 4.19.0 installed, run

~~~sh
lake build BlankingBeavers.Six
lake env lean BlankingBeavers/Six.lean
~~~

[Six.lean](../Six.lean) collects the claims in **`BusyBeaver.Blanking.Six.Ladder.certificate`**. The blanking proofs build with warnings treated as errors. The printed axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite calculations use Lean kernel reduction, including `decide +kernel`. No external solver or arithmetic oracle is needed.

| Declaration in `BusyBeaver.Blanking.Six.Ladder` | What to check |
| --- | --- |
| `normalized_string`, `table_string` | The two executable tables render to the stated strings. |
| `first_visits`, `every_entry` | A through F first occur in order. All 12 instructions are used in the first 39 steps. |
| `seed`, `first_round`, `rounds` | The starting pattern, first complete round and general round count. |
| `normalized_result`, `bound` | Strict first return, both tower inequalities and the lower bound for BLB. |
| `normalized_only`, `normalized_tape` | Unique positive return and all later tape cells from the third subsequent step onward. |
| `score_residue`, `score_digits`, `prime_factors` | Arithmetic certificate, final 100 digits and four prime factors with their multiplicities. |

## Machine and conventions

The [machine table](Table.lean) follows the shared binary model. [Model.lean](../Model.lean) uses a tape `Int → Bool`, initially zero everywhere, with state A and head position 0. The two entries in a row are for reads of 0 and 1. An instruction such as `1RB` writes a 1, moves right one cell and enters B. Each instruction costs one step. A blank means that **every** cell is zero. The head may be anywhere. This machine has no halt instruction.

[Maximum.lean](../Maximum.lean) defines the binary blanking maximum for $n\ge2$. The score is a first return after step 1, with a nonblank tape at every intervening positive time. Finiteness of all tables and uniqueness of a first return give the maximum. A missing instruction ends execution and cannot supply a return.

The proof uses a left-moving orientation for the first step, called `machine` in the code.

~~~text
1LD0RE_1RA0RF_1LC1LB_1RF0LC_0RF1RE_0RC0RB
~~~

[Normal.lean](Normal.lean) checks all actions under reflection and the relabeling `ABCDEF → ADEBFC` to obtain `normalized`, the table at the top. Its states first appear at times $0,1,2,3,6,10$ as checked in [Checks.lean](Checks.lean). [Tape.lean](../Tape.lean) and [Prefix.lean](../Prefix.lean) relate the two bit stacks used for symbolic execution to the tape at every integer coordinate. The right stack includes the scanned cell.

## Why 252 marks give 84 exponentiations

All words in this section use the left-moving orientation, with unseen cells zero. A bracket encloses the scanned cell. Write

$$
S(x,k)=1\,0\,1^x\,0^k\,\mathrm C[1]\,1^4 .
$$

The initial 1 is a sentinel. A single zero separates it from $x$ counter marks. The gap of $k$ zeros sits between the counter and the five marks at the head.

[Trace.lean](Trace.lean) checks a 43-step run to $11\,0^5\,\mathrm C[1]\,1^4$. In the following calculation let $P(L,r)=L\,\mathrm C[1]\,1^r$ and let $L$ be any left word. [Sweeps.lean](Sweeps.lean) proves three transformations, with $r$ even and positive.

| Start | End | Steps |
| --- | --- | --- |
| $P(L0,r)$ | $P(L,2r+4)$ | $(r+3)^2$ |
| $P(L111,r)$ | $P(L0^{r+4},4)$ | $3r+21$ |
| $P(1,r)$ | blank in B | $r+3$ |

These transformations include the intermediate nonblank checks. For example, the erasing sweep in the second row first keeps a mark to its left, then creates a guard on the right before consuming the last of the three counter marks.

Starting with four marks beyond the scanned one, consuming $k$ zeros gives

$$
r_k=8\cdot2^k-4,\qquad W_k=\sum_{j=0}^{k-1}(r_j+3)^2
$$

in $W_k$ steps. For $k=5$ the result is $P(11,252)$ at step $21\,376$. Setup takes another $789$ steps to reach $S(252,4)$. Thus a round starts with $S(x+3,k)$, consumes the gap, then spends three counter marks to reach $S(x,8\cdot2^k)$. The first complete round reaches $S(249,128)$ at step $27\,762$.

[Return.lean](Return.lean) composes exactly 84 rounds. With counter exhausted, the gap and the sentinel's separating zero form a single run of $k+1$ zeros. Consuming these leaves $P(1,r_{k+1})$, ready for the final erasure.

## Exact time and tower bounds

Let $g_i$ be the gap and $c_i$ the elapsed time after $i$ rounds. [Clock.lean](Clock.lean) defines

$$
g_0=4,\quad c_0=22165,\qquad
g_{i+1}=8\cdot2^{g_i},\quad
c_{i+1}=c_i+W_{g_i}+3r_{g_i}+21 .
$$

The exact score is $t=c_{84}+W_{g_{84}+1}+r_{g_{84}+1}+3$. Set $x=g_{i+1}$ and let $t_i$ denote the same final expression with $84$ replaced by $i$. Telescoping the squared costs gives

$$
\begin{aligned}
3c_{i+1} &=3c_i+x^2+3x+3g_i+11,\\
3t_i+6x+16 &=3c_i+4x^2+3g_i .
\end{aligned}
$$

For the lower bound, [Bounds.lean](Bounds.lean) proves $g_i\ge4T_i$ by induction using $2^4\ge10$. The final erasure alone then yields $t_i>T_{i+1}$. For the upper bound start at $i=1$ with $g_1+4,c_1\le T_2$. If $g_i+4,c_i\le z$, then $x^2=64\cdot4^{g_i}\le64\cdot10^{g_i}$ and $10^z\ge10000\cdot10^{g_i}$. The two displayed identities give $x+4,c_{i+1}\le10^z$ and $t_i<10^z$. This gives $t_{84}<T_{86}$.

## Arithmetic and later behavior

[Arithmetic.lean](Arithmetic.lean) works modulo $M=3\cdot10^{100}\cdot67067^2$. A proved repeated-squaring procedure checks $2^{M+100}\equiv2^{100}\pmod M$. For any exponent with residue at least 100 this permits replacing the exponent by that residue. The proof starts with $g_1=128$ and checks this guard through $g_{84}$. It tracks $g_i$ and $3c_i$ modulo $M$ and recovers $t$ modulo $M/3$. In particular

$$
t\bmod(7^2,11^2,13^2,67^2)=(14,77,91,603)
$$

where the remainders are taken separately. [Factors.lean](Factors.lean) proves that $7,11,13,67$ are prime and each occurs exactly once in the factorization of $t$.

In the normalized orientation let $h$ be the head position when the last mark disappears in state D. The next instructions D0, A0, B1 leave a single mark at $h-1$ and put the head at $h+1$ in E. It then writes ones forever moving right. [Post.lean](Post.lean) proves that at time $t+3+k$ the marked cells are precisely $h-1$ and $h+1,\ldots,h+k$. In particular the positive blank at time $t$ is unique.

## Origin and credits

[Nick Drozd's October 2026 survey](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html) poses the six-state search problem and describes a previous six-state extension of a Pavel Kropitz machine. The starting point for the table here was the **seven-state** cleaner listed by [BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Blanking_Beaver) in [revision 13091](https://wiki.bbchallenge.org/w/index.php?title=Blanking_Beaver&oldid=13091), which credits [this community post](https://discord.com/channels/960643023006490684/1369339127652159509/1572537316063576097).

~~~text
1RB0LD_1RC0RF_1LA0RE_1LD1LB_0RF1RE_0RG0RB_1LD0RZ
~~~

Merge G into D, retaining D's row. Change A0 from `1RB` to `1RF`, start in C and rename `ABCDEF → DBACEF`. This gives the left-moving six-state table above. The proof verifies the six-state machine directly and assumes no score for the seven-state machine. No priority or optimality claim is made.

The short-run proof utilities draw on earlier blanker work influenced by [Google DeepMind's Cryptids proof for the Kropitz halter](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Halt/M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE.lean), copyright 2026 Google LLC. See the [Apache License 2.0](../LICENSE). The proofs build independently of Cryptids.
