# Two eight-state machines that return to blank

[All blanking results](../README.md) · [Lean certificate](../Eight.lean)

Both binary machines start on a blank tape and write a one on step 1. The first machine returns to blank twice and runs forever. The second erases its last mark and halts in a single transition. The first blank in each run gives a lower bound for a different maximum.

Let $T(0)=1$ and $T(h+1)=10^{T(h)}$. Thus $T(h)=10\uparrow\uparrow h$. Write $T^{\circ j}$ for $j$ compositions of this function. For example $T^{\circ3}(10)=T(T(T(10)))$.

## Blanking Beaver

~~~text
1RB0LH_1LC0RE_0LD1LB_1LA0LG_1RF0RB_1RF1RD_0LE0LD_0LG1LH
~~~

The first positive blank is in B at time $t$. Lean proves

$$
T^{\circ4}(85)<t<T^{\circ4}(86),
\qquad \mathrm{BLB}(8,2)\ge t .
$$

Exactly one further blank occurs, in D after another $\delta$ steps with $T(85)<\delta<T(86)$. Only $t$ counts toward the Blanking Beaver score.

The primes $2,7,137,9631$ each divide $t$ exactly once. The last 100 decimal digits of $t$ are

~~~text
1395238303351678632390723050573798691890530275514457390802602664298155069880266865618450633820283686
~~~

## Busy Cleaner

~~~text
1RB0LG_1LC0RE_1LD1LB_1LA0LF_1RE1RD_0LH0LD_0LF1LG_1RE0RZ
~~~

The final instruction H1 is `0RZ`. It writes zero, moves right and enters the halt state Z. That one action completes the first positive blank **and** the halt at time $u$. Lean proves

$$
T^{\circ3}(10)<u<T^{\circ3}(11),
\qquad \mathrm{BB}_{\mathrm{clean}}(8,2)\ge u .
$$

The proof covers both the final-blank convention and the stricter requirement that no positive blank precede the halt. It also proves $u<t$. All upper bounds here concern these specific machines. No optimality is claimed.

The primes $2,3,23,45259,112061$ each divide $u$ exactly once. The last 100 decimal digits of $u$ include a leading zero.

~~~text
0726542028826011544062871558482327108502198531531226999632021066669577143287664093250019310425417834
~~~

## Verify in Lean

From the repository root with Lean 4.19.0 installed, run

~~~sh
lake build BlankingBeavers.Eight
lake env lean BlankingBeavers/Eight.lean
~~~

[Eight.lean](../Eight.lean) contains the two main theorems, **`BusyBeaver.Blanking.Eight.certificate`** and **`BusyBeaver.Blanking.Eight.cleaner_certificate`**. The blanking proofs build with warnings treated as errors. Its axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. All numerical checks use Lean proof terms or kernel reduction, including `decide +kernel`. No external solver or precomputed proof object is required.

| Declaration in `BusyBeaver.Blanking.Eight` | What it verifies |
| --- | --- |
| `normalized_string`, `cleaner_string` | The two executable tables render exactly as above. |
| `all_entries`, `working_entries` | All 16 instructions of the larger table occur in 32 steps. The cleaner uses all 15 working instructions in 23 steps. |
| `first_B`, `normalized_only` | The larger machine's first return and complete set of positive blank times. |
| `delay_size`, `normalized_tape` | Time between returns and all tape cells from the third step after the second return onward. |
| `lastWrite`, `strict_halt` | The cleaner's H1 action erases the only remaining mark and halts at the first positive blank. |
| `bound`, `cleaner_bound` | Lower bounds on the two maxima. |
| `exact_height`, `exact_clean_height` | The unique consecutive decimal tower brackets for $t$ and $u$. |
| `nested_height`, `nested_clean_height` | The unique consecutive inner heights in the nested bounds above. |
| `Arithmetic.main_suffix`, `Arithmetic.clean_suffix` | Both 100-character decimal strings, including padding. |
| `Arithmetic.main_primes`, `Arithmetic.clean_primes` | Primality and exact multiplicity for all listed factors. |

## Conventions and orientation

The [machine table](Table.lean) follows the shared binary model. [Model.lean](../Model.lean) uses an integer head coordinate and a two-way infinite tape `Int → Bool`. The initial state is A and the head starts at 0. A row specifies the actions on reading 0 and 1. One action writes a bit, moves a single cell and changes state. Blankness means that every cell is zero, independently of head position.

[Tape.lean](../Tape.lean) and [Prefix.lean](../Prefix.lean) relate the two stacks used for symbolic execution to every coordinate on the ordinary tape. [Maximum.lean](../Maximum.lean) obtains the binary blanking maximum from the finiteness of the tables and uniqueness of the first return. [Halting.lean](Halting.lean) gives a separate model for a halting program, including the write and move on its final step. The working transitions alone suffice to bound its possible halting times because programs agreeing on the working transitions first halt at the same time.

The sweep proofs use the following tables with first move left, in the same order as above.

~~~text
1LD0RE_1RA0RF_1LC1LB_1RH0LG_0RF1RE_0RG0RB_1LC0LD_0RB1RD
1LD0RE_1RA0RF_1LC1LB_1RH0LC_0RF1RE_0RG0RB_1LC0LZ_1RB1RD
~~~

[Normal.lean](Normal.lean) checks the transformation of each working action. Reflect left and right, then label states in first-visit order, `ADHBGCFE` for the blanker and `ADHBCFEG` for the cleaner. [Checks.lean](Checks.lean) verifies the first visits and instruction coverage.

The cleaner proof withholds the left-moving G1 action throughout every preceding step. After reflection this is H1. [Cleaner.lean](Cleaner.lean) shows that H1 first occurs on an isolated one and explicitly computes the halting `0RZ` result. Replacing it by `0RD` instead gives a nonhalting variant with the same first return time $u$.

## One shared recurrence

Use the left-moving orientation. Let $P(W,r)=W\,\mathrm C[1]\,1^r$ where brackets enclose the scanned bit and unspecified cells are zero. Write $S(W,x,k)=P(W\,0\,1^x\,0^k,4)$. A stage consists of a guard word $W$, one separator zero, $x$ counter marks, $k$ zeros and the five marks at the head.

[Trace.lean](Trace.lean) and [Sweeps.lean](Sweeps.lean) prove two rules for any left word $W$ and positive even $r$. Every positive intermediate step checks that a mark remains.

| Start | End | Steps |
| --- | --- | --- |
| $P(W0,r)$ | $P(W,2r+4)$ | $(r+3)^2$ |
| $P(W111,r)$ | $P(W0^{r+4},4)$ | $3r+21$ |

The first rule doubles $r+4$ while consuming one zero. Starting with $r=4$, consuming $k$ zeros gives $r_k=8\cdot2^k-4$ in $U_k=\sum_{j=0}^{k-1}(r_j+3)^2$ steps. Then three counter marks can be exchanged for a fresh gap.

$$
S(W,x+3,k)\longrightarrow S(W,x,8\cdot2^k)
\quad\text{in}\quad R(k)=U_k+3r_k+21\ \text{steps}.
$$

For $i$ rounds starting at gap 4, let $g_i$ be the final gap and $D(i)$ the elapsed time. [Clock.lean](Clock.lean) defines

$$
g_0=4,\quad g_{i+1}=8\cdot2^{g_i},\qquad
D(0)=0,\quad D(i+1)=D(i)+R(g_i).
$$

Telescoping the squared costs gives $3R(k)=y^2+3y+3k+11$ where $y=8\cdot2^k$. Every $g_i$ is even, so $g_{i+1}\equiv2\pmod3$. In particular $f(i)=(g_{i+1}-5)/3$ is integral.

## From rounds to complete runs

[Stages.lean](Stages.lean) proves what happens after the ordinary rounds use up all but one or two counter marks. In the table $1$ and $11$ denote guard words.

| Start | End | Steps |
| --- | --- | --- |
| $S(1,3i+1,4)$ | $S(1,3f(i)+2,4)$ | $D(i+1)+14$ |
| $S(1,3i+2,4)$ | $S(11,3f(i)+1,4)$ | $D(i+1)+12$ |
| $S(11,3i+1,4)$ | G scanning the only mark | $D(i+1)-5$ |

In the last row, one further action erases the mark. Thus the complete final phase takes $D(i+1)-4$ steps. The machines differ in how they reach the first row.

**Blanker.** [Starts.lean](Starts.lean) and [Run.lean](Run.lean) check a 57-step start followed by a sweep and setup. At step 22,179 the stage is $S(101,252,4)$. The first round takes 5,597 steps and yields $S(101,249,128)$. Exactly 84 rounds use all 252 counter marks. Now the separating zero joins the gap and the rightmost mark of the guard becomes a new one-mark counter.

$$
S(101,0,g_{84})=S(1,1,g_{84}+1).
$$

This step of the argument explains the fourth level of tower composition. Spending $R(g_{84}+1)+14$ more steps gives a counter of $2g_{85}-3=3a+1$ marks. Put

$$
a=(2g_{85}-4)/3,\qquad b=f(a),\qquad c=f(b).
$$

Apply the three rows above with indices $a,b,c$, respectively. Including the final erasure, the exact time is

$$
t=22215+D(84)+R(g_{84}+1)+D(a+1)+D(b+1)+D(c+1).
$$

**Cleaner.** The cleaner takes 19 initial steps and reaches $S(1,28,4)$ at step 410. Its first round ends at step 6,007 in $S(1,25,128)$. Because $28=3\cdot9+1$, the three rows apply directly at indices $9$, $p=f(9)$ and $q=f(p)$. Hence

$$
u=432+D(10)+D(p+1)+D(q+1).
$$

## Tower brackets and the second blank

[Bounds.lean](Bounds.lean) uses $2^4\ge10$ to prove $g_i\ge4T(i)$ and then $D(i+1)>T(i+1)$. For the upper bounds the proof charges each countdown at the cost of the longest. It shows

$$
g_{i+1}+4\le T(i+2),\qquad 22215+5D(i+1)<T(i+2)
$$

by induction from $g_1=128$ and $D(1)=5597$. The key estimate is $g_{i+1}^2\le64\cdot10^{g_i}$, which leaves room for the other terms in the cost identity. The resulting consecutive-height brackets are

$$
T(c+1)<t<T(c+2),\qquad T(q+1)<u<T(q+2).
$$

The nested bounds follow by iterating $T(i+1)\le f(i)$ and $f(i)+2\le T(i+2)$, together with $T(85)\le a$ and $a+2\le T(86)$.

[Again.lean](Again.lean) starts the larger machine on its first blank in B, which corresponds to D in the left-moving orientation. After 22,164 steps it reaches $S(1,252,4)$. Another 84 rounds exhaust the counter. This time only the single guard mark remains beyond the separator. Consuming the separator with the gap and erasing the resulting block takes the machine to its second blank. The interval is

$$
\delta=22164+D(84)+U_{g_{84}+1}+r_{g_{84}+1}+3 .
$$

This is one less than the six-state countdown formula `sixClock 84`. Its bound $T(85)<\delta<T(86)$ is proved independently here. [Post.lean](Post.lean) proves that $t$ and $t+\delta$ are the only positive blank times. If the normalized head is at $h$ on the second blank, D0, A0, B1 leave a single mark at $h-1$ and put the head in E at $h+1$. After another $k$ steps the marks are precisely $h-1$ and $h+1,\ldots,h+k$. The head writes ones forever moving right in F.

## Arithmetic without expanding towers

[Power.lean](Power.lean) works modulo $M=9Z$, with

$$
Z=10^{100}\cdot20134066393154935432775550483003816666691407652598019.
$$

A proved repeated-squaring algorithm checks $2^{M+100}\equiv 2^{100}\pmod M$. This permits reducing an exponent modulo $M$ provided the residue is at least 100. The proof checks this guard for $g_1,\ldots,g_{100}$ and verifies that $G=g_{100}\bmod M$ is fixed by $g\mapsto 8\cdot2^g\bmod M$.

Consequently the increase of $3D(i)$ is constant modulo $M$ for $i\ge100$. Write $C=3D(100)$ and $\Delta=G^2+6G+11$. Then

$$
3D(i)\equiv C+(i-100)\Delta\pmod M.
$$

[Sum.lean](Sum.lean) uses the following shortcut whenever $3i+j=x$ with $i\ge100$.

$$
9D(i)+(300+j)\Delta\equiv3C+x\Delta\pmod M .
$$

For $i=a+1$ take $j=1$ and $x=2g_{85}$. For $i=b+1,c+1$ take $j=2$ and $x=g_{a+1},g_{b+1}$, respectively. Both of the latter gaps have residue $G$. For the cleaner the analogous choices are $j=2$ and $x=g_{10},g_{p+1}$. This determines $9t$ and $9u$ modulo $9Z$, hence both scores modulo $Z$.

[Digits.lean](Digits.lean) extracts the padded decimal suffixes and the following residues, in the order of the primes at the top.

| Score | Primes $p$ | Corresponding residues modulo $p^2$ |
| --- | --- | --- |
| $t$ | 2, 7, 137, 9631 | 2, 21, 12878, 85407708 |
| $u$ | 2, 3, 23, 45259, 112061 | 2, 3, 207, 1060735183, 10316671843 |

[Factors.lean](Factors.lean) verifies primality by trial division up to the integer square root. Each displayed residue is a nonzero multiple of its prime, proving multiplicity exactly one.

## Origin and credits

The starting point for this family was the seven-state cleaner listed by [BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Blanking_Beaver) in [revision 13091](https://wiki.bbchallenge.org/w/index.php?title=Blanking_Beaver&oldid=13091), which cites [this community post](https://discord.com/channels/960643023006490684/1369339127652159509/1572537316063576097).

~~~text
1RB0LD_1RC0RF_1LA0RE_1LD1LB_0RF1RE_0RG0RB_1LD0RZ
~~~

Change A0 to `1RG`, A1 to `0LG` and G1 to `1RB`. Start in C and rename `ABCDEFG → DBACEFG`. This gives the intermediate seven-state table

~~~text
1LD0RE_1RA0RF_1LC1LB_1RG0LG_0RF1RE_0RG0RB_1LC1RB
~~~

Both extensions add H, set D0 to `1RH` and H1 to `1RD`, and start in A. In this orientation the blanker sets G1 to `0LD` and H0 to `0RB`. The cleaner sets D1 to `0LC`, G1 to `0LZ` and H0 to `1RB`. Reflecting and relabeling gives the two tables at the top. The proofs depend only on the eight-state tables and make no priority claim.

[Nick Drozd's survey](https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html) discusses the strict return convention and subsequent behavior. The short-run proof utilities draw on earlier blanker work influenced by [Google DeepMind's Cryptids proof for the Kropitz halter](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Halt/M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE.lean), copyright 2026 Google LLC. See the [Apache License 2.0](../LICENSE). The package builds independently of Cryptids.
