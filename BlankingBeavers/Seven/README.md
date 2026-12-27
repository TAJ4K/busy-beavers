# A seven-state blanker between nested decimal towers

[All blanking results](../README.md) · [Lean certificate](../Seven.lean)

~~~text
1RB0LE_1LC0RC_1RG1LD_1LA0LF_0LF1LE_0LC0LD_1RG1RD
~~~

This binary machine writes a mark on its first step and returns to a blank tape **exactly once**, entering state D. Let $t$ be that return time, and write $T(0)=1$, $T(h+1)=10^{T(h)}$. Thus $T(h)=10\uparrow\uparrow h$.

Lean proves

$$
T(T(L+1)) < t < T(T(L+2)), \qquad \mathrm{BLB}(7,2)\ge t ,
$$

where

$$
L=\frac{2^{131}-5}{3}=907419645122502569235665619818048563881 .
$$

Thus **BLB(7,2) exceeds a tower of tens whose height is itself a tower of 907419645122502569235665619818048563882 tens**. The upper bound applies only to the table above. The proof makes no claim of optimality.

There is also a finer, consecutive-height bracket. Set $g_0=4$, $g_{i+1}=8\cdot2^{g_i}$ and $J=(g_{L+1}-5)/3$. Then

$$
T(J+1)<t<T(J+2).
$$

The integer $t$ is odd, with prime multiplicities $v_3(t)=4$, $v_5(t)=1$, $v_{23}(t)=1$. Its final 100 decimal digits are

~~~text
5090436247139358513561534326082924496035538927707015292712775599704388833432503622631489420196215895
~~~

## Verify the proof

From the repository root with Lean 4.19.0 installed, run

~~~sh
lake build BlankingBeavers.Seven
lake env lean BlankingBeavers/Seven.lean
~~~

[Seven.lean](../Seven.lean) collects the statements in **`BusyBeaver.Blanking.Seven.certificate`**. The blanking proofs build with warnings treated as errors. Its `#print axioms` reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Finite numerical checks run by Lean kernel reduction, including `decide +kernel`. No external solver or arithmetic oracle is needed.

| Declaration in `BusyBeaver.Blanking.Seven` | What it establishes |
| --- | --- |
| `normalized_string`, `table_string` | Both executable tables render to the displayed strings. |
| `first_visits`, `every_entry` | States first occur in alphabetical order. All fourteen instructions are used within 35 steps. |
| `start`, `first_round`, `seed` | The initial patterns and the counter for the first phase. |
| `firstPhase`, `secondPhase` | Exact costs and endpoints of both countdowns. |
| `first_D`, `normalized_only`, `normalized_tape` | State at the first return, uniqueness and all later tape cells from the third subsequent step onward. |
| `exact_height`, `nested_height` | The unique consecutive tower brackets at the two scales. |
| `numeric_bound` | The explicit lower bound for the binary blanking maximum. |
| `score_residue`, `score_digits`, `prime_factors` | Modular certificate, last 100 digits and exact multiplicities of three primes. |

## Tape and orientation

The [machine table](Table.lean) follows the shared binary model. [Model.lean](../Model.lean) uses a two-way infinite tape `Int → Bool`, initially zero, and starts in state A at position 0. A row lists the actions on 0 and 1. For example `1RB` writes 1, moves right one cell and enters B. Each action counts as one step. All cells must be zero at a return. The head may be anywhere.

[Maximum.lean](../Maximum.lean) proves existence of the maximum for binary tables with $n\ge2$ states by finiteness and uniqueness of first returns. A score requires a nonblank tape after every positive step strictly before the return, and at least one such step. A missing action ends execution. This particular machine has all actions defined and runs forever.

The sweep proofs use a reflected orientation with initial move left.

~~~text
1LD0RE_1RA0RF_1LC1LB_1RG0LG_0RF1RE_0RG0RB_1LC1RB
~~~

[Normal.lean](Normal.lean) checks the reflection and renaming `ABCDEFG → ADGBEFC` for every action. [Checks.lean](Checks.lean) verifies that in the normalized table at the top, A through G first occur at times $0,1,2,3,9,10,12$. [Tape.lean](../Tape.lean) and [Prefix.lean](../Prefix.lean) prove that the symbolic bit stacks represent the ordinary tape at every integer coordinate. The right stack includes the scanned cell.

## How one round works

In the left-moving orientation write $P(W,r)=W\,\mathrm C[1]\,1^r$, with the scanned bit in brackets. All unspecified cells are zero. A stage has the form

$$
S(p,x,k)=P(1^p\,0\,1^x\,0^k,4).
$$

It has $p$ sentinel marks, a separating zero, $x$ counter marks and a gap of $k$ zeros. [Sweeps.lean](Sweeps.lean) proves the two key rules for every left word $W$ and positive even $r$.

| Start | End | Steps |
| --- | --- | --- |
| $P(W0,r)$ | $P(W,2r+4)$ | $(r+3)^2$ |
| $P(W111,r)$ | $P(W0^{r+4},4)$ | $3r+21$ |

The first rule makes the quantity $r+4$ double. Starting at $r=4$ and consuming $k$ zeros therefore gives $r_k=8\cdot2^k-4$. Applying the second rule consumes three counter marks and resets $r$ to 4. The combined rule is

$$
S(p,x+3,k)\longrightarrow S(p,x,8\cdot2^k)
$$

at a cost of $R(k)=\sum_{j=0}^{k-1}(r_j+3)^2+3r_k+21$ individual transitions. Every intermediate step checks a surviving mark. During erasure a guard mark on the right can keep the tape nonblank while the machine consumes the last mark in a triple.

[Clock.lean](Clock.lean) telescopes this sum. For $y=8\cdot2^k$ the result is

$$
3R(k)=y^2+3y+3k+11 .
$$

Write $D(0)=0$ and $D(i+1)=D(i)+R(g_i)$ for the time of $i$ ordinary rounds starting at gap 4.

## Why there are two countdowns

[Trace.lean](Trace.lean) checks the first 15 steps to $P(11,4)$. Setup takes another 45 steps and reaches $S(1,4,4)$. One ordinary round costs $R(4)=5597$ and reaches $S(1,1,128)$ at step 5657.

[Run.lean](Run.lean) gives three different endings depending on the sentinel and counter marks left at a stage.

| Start | End | Steps |
| --- | --- | --- |
| $S(1,1,k)$ | $S(1,r_k+1,4)$ | $R(k)+14$ |
| $S(1,2,k)$ | $S(2,r_k,4)$ | $R(k)+12$ |
| $S(2,1,k)$ | F scanning the only remaining mark | $R(k)+14$ |

The first row at $k=128$ loads $r_{128}+1=2^{131}-3=3L+2$ marks, at time $5671+R(128)$.

1. **First phase.** After $L$ ordinary rounds the counter has two marks left and the gap is $g_L$. The second row creates a second sentinel and a counter of $r_{g_L}=g_{L+1}-4=3J+1$ marks. Every $g_i$ is even, so $g_{i+1}\equiv2\pmod3$ and $J$ is integral. The phase takes $D(L+1)+12$ steps.
2. **Second phase.** After $J$ ordinary rounds there is one counter mark left and the gap is $g_J$. The third row leaves a single mark under the head. This phase takes $D(J+1)+14$ steps. Finally F1 erases that mark and enters B, corresponding to D in the normalized table.

Counting the final step gives the exact return time

$$
t=5698+R(128)+D(L+1)+D(J+1).
$$

## Bounding the towers

[Bounds.lean](Bounds.lean) proves $g_i\ge4T(i)$ by induction using $2^4\ge10$. Thus $J\ge T(L+1)$. The cost of the last round already gives $t>T(J+1)$.

For the upper bound use $B(i)=5698+R(128)+2D(i)$, charging both phases for the longer countdown. At $i=2$ both $g_i+4$ and $B(i)$ are below $10^{100}\le T(3)$. If $g_i+4\le z$ and $B(i)<z$, the cost identity and

$$
g_{i+1}^2=64\cdot4^{g_i}\le64\cdot10^{g_i},
\qquad 10^z\ge10000\cdot10^{g_i}
$$

give $g_{i+1}+4\le10^z$ and $B(i+1)<10^z$. This yields $t\le B(J+1)<T(J+2)$ and $J+2\le T(L+2)$. Monotonicity of $T$ gives the nested bounds at the top.

## Checking the last digits

[Arithmetic.lean](Arithmetic.lean) uses $Z=10^{100}\cdot3^5\cdot11\cdot23^2$ and $M=9Z$. A proved repeated-squaring algorithm verifies $2^{M+100}\equiv2^{100}\pmod M$. Thus an exponent may be reduced modulo $M$ whenever its remainder is at least 100. Lean checks this condition for $g_1,\ldots,g_{100}$ and checks that $G=g_{100}\bmod M$ is fixed by $g\mapsto8\cdot2^g\bmod M$.

Consequently the increase in $3D(i)$ becomes constant modulo $M$. Put $\Delta=G^2+6G+11$ and $C=3D(100)$. For $i\ge100$,

$$
3D(i)\equiv C+(i-100)\Delta\pmod M.
$$

The two large arguments $a=L+1$ and $b=J+1$ satisfy $3a+2=2^{131}$ and $3b+2=g_a$. Multiplying the time formula by 9 clears both factors of 3. Using $R(128)=D(2)-D(1)$ gives

$$
9t+9D(1)+604\Delta
\equiv 9\cdot5698+9D(2)+6C+(2^{131}+G)\Delta\pmod M .
$$

Dividing by 9 recovers $t$ modulo $Z$. Its remainders modulo $3^5$, $5^2$ and $23^2$ are $81$, $20$ and $391$, respectively. [Factors.lean](Factors.lean) verifies primality and the three exact multiplicities. In particular $9315=3^4\cdot5\cdot23$ divides $t$.

## After the return

Suppose the normalized head is at position $h$ on the blank tape in D. Instructions D0, A0, B1 leave a mark at $h-1$ and put the head at $h+1$ in C. C0 then writes 1 and moves right into G. G0 continues writing ones to the right forever. [Post.lean](Post.lean) proves that at time $t+3+k$ the marks are exactly $h-1$ and $h+1,\ldots,h+k$. The tape is never blank again.

## Origin and credits

The starting point was the seven-state Busy Cleaner listed by [BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Blanking_Beaver) in [revision 13091](https://wiki.bbchallenge.org/w/index.php?title=Blanking_Beaver&oldid=13091), which cites [this community post](https://discord.com/channels/960643023006490684/1369339127652159509/1572537316063576097).

~~~text
1RB0LD_1RC0RF_1LA0RE_1LD1LB_0RF1RE_0RG0RB_1LD0RZ
~~~

The search retained the two local sweep rules and varied the startup. In the original labeling change A0 to `1RG`, A1 to `0LG` and G1 to `1RB`. Start in C and rename `ABCDEFG → DBACEFG` to obtain the left-moving table used in this proof. The resulting machine runs forever, so the result concerns the Blanking Beaver function. Its proof assumes no score for the original cleaner and makes no priority claim.

[Nick Drozd's survey](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html) explains the strict return convention and post-blank behavior. The short-run proof utilities draw on earlier blanker work influenced by [Google DeepMind's Cryptids proof for the Kropitz halter](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Halt/M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE.lean), copyright 2026 Google LLC. See the [Apache License 2.0](../LICENSE). The proofs build independently of Cryptids.
