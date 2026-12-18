import EvolvingBeavers.JumpCost

/-!
# Which overheads work for every jump?

For an effective nonnegative integer overhead g(d), the bound
d + g(d) + O(1) for all forward jumps of distance d holds exactly
when the series with terms 2^(-g(d)) converges. Giving both indices
for free leaves this criterion unchanged. The formal statement uses
only integer partial sums, with a common power-of-two denominator.
-/

namespace BusyBeaver.Unused.Delay.Expansion
open BusyBeaver.Introspective.Code

private theorem log_tally (n : Nat) :
    tally (fun i => 2^(i+1)≤n) n=n.log2 := by
  cases n with
  | zero => rw [tally]; have := Nat.log2_le_self 0; omega
  | succ n =>
    have count (m : Nat) :
        tally (fun i => 2^(i+1)≤n+1) m=min m (n+1).log2 := by
      induction m with
      | zero => simp [tally]
      | succ m ih =>
        rw [tally,ih]
        by_cases h : 2^(m+1)≤n+1
        · rw [flag_true h]
          have := (Nat.le_log2 (by omega : n+1≠0)).mpr h
          omega
        · rw [flag_false h]
          have : (n+1).log2 < m+1 := (Nat.log2_lt (by omega)).mpr (by omega)
          omega
    rw [count,Nat.min_eq_right (Nat.log2_le_self _)]

theorem log_unary : Unary Nat.log2 := by
  intro n h
  have e : (fun x => (n x).log2)=(fun x => tally (fun i => 2^(i+1)≤n x) (n x)) :=
    funext fun x => (log_tally (n x)).symm
  rw [e]
  exact h.count (p:=fun x i => 2^(i+1)≤n x)
    (Test.le ((Expr.const 2).pow (Expr.var 0).succ) h.under)

end BusyBeaver.Unused.Delay.Expansion

/-! ## Bounds for individual jumps -/

/-!
A self-delimiting binary integer description supplies an explicit
upper bound on arbitrary jumps. The binary word length is itself
sent in binary, preceded by a unary length field.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

def bits (x : Nat) := x.log2+1
def front (x : Nat) := tag (bits x) x
def size (x : Nat) := span (bits x) (bits x)
def lengthCode (x : Nat) := size (bits x)+bits x
def binaryCode (x : Nat) := cat (front (bits x)) (bits x) x
def numbers : Conditional := fun _ n w y => lengthCode y=n ∧ binaryCode y=w

theorem fits_bits (x : Nat) : x<2^bits x := Nat.lt_log2_self
theorem fits_front (x : Nat) : front x < 2^size x := tag_fits _ (fits_bits x)

theorem same_width (n : Nat) (h : x<y) : Before n x n y :=
  Nat.mul_le_mul_right _ h

theorem front_free (x y) : x=y ∨ Before (size x) (front x) (size y) (front y) ∨
    Before (size y) (front y) (size x) (front x) := by
  rcases Nat.lt_trichotomy (bits y) (bits x) with lt|same|lt
  · exact .inr (.inl (different lt (fits_bits x) _ _))
  · unfold size front
    rw [same]
    rcases Nat.lt_trichotomy x y with a|a|a
    · exact .inr (.inl (tagged _ (same_width _ a)))
    · exact .inl a
    exact .inr (.inr (tagged _ (same_width _ a)))
  exact .inr (.inr (different lt (fits_bits y) _ _))

theorem numbers_prefix (z : Nat) : Prefix (numbers z) := by
  constructor
  · rintro _ _ x ⟨rfl,rfl⟩
    exact cat_fits (fits_front _) (fits_bits _)
  rintro _ _ x _ _ y ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  rcases front_free (bits x) (bits y) with same|ord|ord
  · unfold binaryCode lengthCode
    rw [same]
    rcases Nat.lt_trichotomy x y with a|rfl|a
    · exact .inr (.inl (cat_tail _ _ (same_width _ a)))
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (cat_tail _ _ (same_width _ a)))
  · exact .inr (.inl (cat_head ord (fits_bits _) _ _))
  exact .inr (.inr (cat_head ord (fits_bits _) _ _))

theorem bits_expr : Unary bits := fun x => (Unused.Delay.Expansion.log_unary x).succ
theorem length_expr : Unary lengthCode := fun x =>
  ((bits_expr (bits_expr x)).add (bits_expr (bits_expr x)).succ).add (bits_expr x)
theorem binary_expr : Unary binaryCode := fun x =>
  ((((Expr.const 2).pow (bits_expr (bits_expr x))).add (bits_expr x)).mul
    ((Expr.const 2).pow (bits_expr x))).add x

theorem numbers_decoder : Decoder numbers :=
  ⟨numbers_prefix,.of_test (fun n w z => (Test.eq (length_expr (expr_snd z)) n).both
    (Test.eq (binary_expr (expr_snd z)) w))⟩

variable {C : Clock} {U : Conditional}

theorem Best.binary (u : Best U) :
    ∃ c, ∀ x y, K U x y ≤ y.log2 + 2*(y.log2+1).log2 + c := by
  obtain ⟨c,go⟩ := u.compete numbers_decoder
  refine ⟨c+4,fun x y => ?_⟩
  have := go (show Fits numbers x (lengthCode y) y from ⟨_,rfl,rfl⟩)
  unfold lengthCode size span bits at this
  omega

theorem jump_upper (c : Universal C) (u : Best U) :
    ∃ b, ∀ n d, K U (record C n) (record C (n+d)) ≤
      d+d.log2+2*(d.log2+1).log2+b := by
  obtain ⟨a,p⟩ := jump c u
  obtain ⟨b,q⟩ := u.binary
  exact ⟨a+b,fun n d => by have := (p n d).1; have := q (record C (n+d)) d; omega⟩

end
end BusyBeaver.PrefixClock.Information

/-!
Most distances to a fixed target require additional bits. Count
short descriptions by their disjoint extensions to a common length.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {U : Conditional} {C : Clock}

theorem all_true (n : Nat) : tally (fun _ => True) n=n := by
  rw [←tally_eq]
  simp only [flag_true trivial,uniform,Nat.mul_one]

theorem short (u : Best U) (x N m : Nat) :
    tally (fun d => K U x d ≤ N) m ≤ 2^N := by
  let w := fun d => Classical.choose (u.spec x d).1
  let l := fun d => K U x d
  let z := fun d => w d * 2^(N-l d)
  have run (d) : U x (l d) (w d) d := Classical.choose_spec (u.spec x d).1
  have pos (d) : 0<2^(N-l d) := Nat.two_pow_pos _
  apply Nat.le_trans _ (Nat.le_of_eq (all_true (2^N)))
  apply tally_map_le (f:=z)
  · intro d _ ok
    have a := Nat.mul_lt_mul_of_pos_right ((u.prefixAt _).fits (run d)) (pos d)
    rw [Nat.mul_comm (2^(l d)),Nat.pow_sub_mul_pow _ (show l d≤N from ok)] at a
    exact ⟨a,trivial⟩
  intro a b ha hb same
  have f (d) : z d / 2^(N-l d)=w d := Nat.mul_div_cancel _ (pos d)
  have left := f a
  have right := f b
  rw [same] at left
  rcases (u.prefixAt x).free (run a) (run b) with eq'|ord|ord
  · exact eq'.2.2
  · rw [←left,←right] at ord
    exact (same_slot ha hb (z b) ord).elim
  rw [←left,←right] at ord
  exact (same_slot hb ha (z b) ord).elim

/-- For a fixed target j, at most 2^k distances d≤j allow an
overhead of k-b bits or less. This applies separately to every j. -/
theorem uncommon (c : Universal C) (u : Best U) :
    ∃ b, ∀ j k, tally (fun d =>
      K U (record C (j-d)) (record C j)+b ≤ d+k) (j+1) ≤ 2^k := by
  obtain ⟨b,go⟩ := jump c u
  refine ⟨b,fun j k => ?_⟩
  apply Nat.le_trans _ (short u (record C j) k (j+1))
  apply tally_map_le (f:=id)
  · intro d lt yes
    have l := (go (j-d) d).2
    rw [Nat.sub_add_cancel (show d≤j by omega)] at l
    exact ⟨lt,show K U (record C j) d ≤ k by omega⟩
  exact fun _ _ _ _ h => h

/-- In every dyadic scale of distances and for every sufficiently
large target, some jump needs logarithmic overhead. -/
theorem log_excess (c : Universal C) (u : Best U) :
    ∃ b, ∀ j k, 2^(k+1)≤j →
      ∃ d, 2^k≤d ∧ d≤2^(k+1) ∧
        d+k < K U (record C (j-d)) (record C j)+b := by
  obtain ⟨b,go⟩ := uncommon c u
  refine ⟨b,?_⟩
  intro j k large
  apply Classical.byContradiction
  intro no
  let good := fun d => K U (record C (j-d)) (record C j)+b ≤ d+k
  have many : tally (fun _ => True) (2^k+1) ≤ tally good (j+1) := by
    apply tally_map_le (f:=fun t => 2^k+t)
    · intro t lt _
      have high : 2^k+t ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
      exact ⟨by omega,Nat.le_of_not_gt fun h => no ⟨_,Nat.le_add_right _ _,high,h⟩⟩
    exact fun _ _ _ _ h => Nat.add_left_cancel h
  rw [all_true] at many
  exact Nat.not_lt_of_ge (go j k) many

end
end BusyBeaver.PrefixClock.Information

/-!
Transforming the conditional input. Any fixed finite set of choices
of how to compute auxiliary data costs a bounded number of bits.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional}

def pull (A : Conditional) (f : Nat → Nat) : Conditional := fun x => A (f x)

theorem pull_decoder (ok : Decoder A) {f : Nat → Nat} (h : Unary f) :
    Decoder (pull A f) := by
  refine ⟨fun x => ok.prefixAt (f x),?_⟩
  obtain ⟨W,test,spec⟩ := ok.runs
  refine ⟨fun n w z t => W n w (pair (f (fst z)) (snd z)) t,
    fun n w z t => test n w (expr_pair (h (expr_fst z)) (expr_snd z)) t,?_⟩
  intro n w z
  simpa only [pull,fst_pair,snd_pair] using spec n w (pair (f (fst z)) (snd z))

theorem Best.input (u : Best U) {f : Nat → Nat} (h : Unary f) :
    ∃ c, ∀ x y, K U x y ≤ K U (f x) y+c := by
  obtain ⟨c,go⟩ := u.compete (pull_decoder u.toDecoder h)
  exact ⟨c,fun x y => go (x:=x) (u.spec (f x) y).1⟩

theorem Best.choices (u : Best U) {f : Nat → Nat → Nat} (h : ∀ i, Unary (f i)) (g : Nat) :
    ∃ c, ∀ i, i<g → ∀ x y, K U x y ≤ K U (f i x) y+c := by
  apply finite (F:=fun i c => ∀ x y, K U x y ≤ K U (f i x) y+c)
  · intro i c d le p x y
    exact Nat.le_trans (p x y) (Nat.add_le_add_left le _)
  exact fun i => u.input (h i)

def given (C : Clock) (n j : Nat) := pair (record C n) (pair n j)

theorem recover_indices {C : Clock} (c : Universal C) (u : Best U)
    {F : Nat → Nat} (h : Unary F) :
    ∃ b, ∀ n y, K U (record C n) y ≤ K U (given C n (F n)) y+b := by
  obtain ⟨g,s⟩ := c.stride
  let f := fun i x => pair x (pair (locate C g x+i) (F (locate C g x+i)))
  have test (i) : Unary (f i) := by
    intro x a
    have t := (locate_expr C g a).add (Expr.const i)
    exact expr_pair a (expr_pair t (h t))
  obtain ⟨b,p⟩ := u.choices test g
  refine ⟨b,fun n y => ?_⟩
  obtain ⟨i,lt,ok⟩ := offset s n
  simpa only [given,f,ok] using p i lt (record C n) y

theorem next_endpoint (low : 2^k≤n) (hi : n<2^(k+1)) :
    2^(n.log2+1)=2^(k+1) := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) low
  have a := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr low
  have b : ¬k+1≤n.log2 := fun bad => Nat.not_le_of_gt hi
    ((Nat.le_log2 (Nat.ne_of_gt pos)).mp bad)
  rw [show n.log2=k by omega]

/-- Even if both bit budgets are supplied to the decoder, there are
arbitrarily long jumps of length d costing d+log d-O(1) bits. -/
theorem with_indices {C : Clock} (c : Universal C) (u : Best U) :
    ∃ b, ∀ k, let j := 2^(k+2)
      ∃ d, 2^k≤d ∧ d≤2^(k+1) ∧
        d+k < K U (given C (j-d) j) (record C j)+b := by
  obtain ⟨p,recover⟩ := recover_indices c u (F:=fun n => 2^(n.log2+1))
    (fun n => (Expr.const 2).pow (bits_expr n))
  obtain ⟨q,long⟩ := log_excess c u
  refine ⟨p+q,fun k => ?_⟩
  let j := 2^(k+2)
  have eq : j=2^(k+1)*2 := Nat.pow_succ _ _
  obtain ⟨d,low,high,hard⟩ := long j k (by omega)
  refine ⟨d,low,high,?_⟩
  have key := next_endpoint (n:=j-d) (k:=k+1) (by omega) (by have := Nat.two_pow_pos k; omega)
  have h := recover (j-d) (record C j)
  rw [key] at h
  change d+k < K U (given C (j-d) j) (record C j)+(p+q)
  change K U (record C (j-d)) (record C j) ≤ K U (given C (j-d) j) (record C j)+p at h
  omega

end
end BusyBeaver.PrefixClock.Information

/-! ## Kraft necessity and effective sufficiency -/

/-!
A necessary summability condition for any proposed jump overhead,
including when both indices are given. No effectivity of the proposed
bound is required in this direction.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {G : Nat → Nat} {C : Clock} {U : Conditional}

def amount (G : Nat → Nat) (N T : Nat) := total N (fun i => 2^(T-G i))

/-- All finite partial sums of 2^(-G(d)) are bounded. Formulated
using exact dyadic arithmetic, with a freely chosen precision T. -/
def Summable (G : Nat → Nat) :=
  ∃ b, ∀ N T, (∀ i, i<N → G i≤T) → amount G N T ≤ 2^(T+b)

def WithIndices (C : Clock) (U : Conditional) (G : Nat → Nat) :=
  ∃ b, ∀ n d, K U (given C n (n+d)) (record C (n+d)) ≤ d+G d+b

def WithoutIndices (C : Clock) (U : Conditional) (G : Nat → Nat) :=
  ∃ b, ∀ n d, K U (record C n) (record C (n+d)) ≤ d+G d+b

theorem row_count (le : l≤T) (ok : w<2^l) :
    total (2^T) (fun z => flag (z/2^(T-l)=w))=2^(T-l) := by
  rw [tally_eq,show 2^T=2^l*2^(T-l) from by rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le],
    expand (fun z => z=w),one_eq ok,Nat.one_mul]

theorem K_kraft (u : Best U) (x N T : Nat) (le : ∀ i, i<N → K U x i ≤ T) :
    amount (K U x) N T ≤ 2^T := by
  let w := fun i => Classical.choose (u.spec x i).1
  have run (i) : U x (K U x i) (w i) i := Classical.choose_spec (u.spec x i).1
  unfold amount
  rw [eq (fun i h => (row_count (le i h) ((u.prefixAt _).fits (run i))).symm),exchange]
  apply Nat.le_trans _ (Nat.le_of_eq ((uniform _ 1).trans (Nat.mul_one _)))
  apply mono
  intro z _
  rw [tally_eq]
  apply single
  intro i hi a j hj b
  rcases (u.prefixAt x).free (run i) (run j) with k|o|o
  · exact k.2.2
  · rw [←a,←b] at o
    exact (same_slot (le i hi) (le j hj) z o).elim
  rw [←a,←b] at o
  exact (same_slot (le j hj) (le i hi) z o).elim

theorem sum_of_conditional (u : Best U)
    (h : ∃ b, ∀ N, ∃ x, ∀ i, i<N → K U x i ≤ G i+b) : Summable G := by
  obtain ⟨b,go⟩ := h
  refine ⟨b,?_⟩
  intro N T low
  obtain ⟨x,p⟩ := go N
  apply Nat.le_trans _ (K_kraft u x N (T+b) (fun i hi =>
    Nat.le_trans (p i hi) (Nat.add_le_add_right (low _ hi) _)))
  apply mono
  intro i hi
  have := p i hi
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem remove_indices (c : Universal C) (u : Best U) (p : WithIndices C U G) :
    ∃ b, ∀ N, ∃ x, ∀ d, d<N → K U x d ≤ G d+b := by
  obtain ⟨a,f⟩ := p
  obtain ⟨b,g⟩ := jump c u
  let F := fun n => 2^(bits (n-1))
  obtain ⟨s,h⟩ := recover_indices c u (F:=F) (fun n => (Expr.const 2).pow (bits_expr n.pred))
  refine ⟨a+b+s,fun N => ⟨record C (2^(N+1)),?_⟩⟩
  intro d hd
  let n := 2^(N+1)-d
  have big := Nat.lt_two_pow_self (n:=N)
  have lo : 2^N ≤ n-1 := by unfold n; rw [Nat.pow_succ]; omega
  have hi : n-1<2^(N+1) := by unfold n; rw [Nat.pow_succ]; omega
  have v : F n=2^(N+1) := next_endpoint lo hi
  have add : n+d=2^(N+1) := by unfold n; rw [Nat.pow_succ]; omega
  have low := f n d
  have back := (g n d).2
  have free := h n (record C (2^(N+1)))
  rw [v] at free
  rw [add] at low back
  omega

theorem necessary (c : Universal C) (u : Best U) (p : WithIndices C U G) : Summable G :=
  sum_of_conditional u (remove_indices c u p)

theorem extra_information (u : Best U) (h : WithoutIndices C U G) : WithIndices C U G := by
  obtain ⟨b,go⟩ := h
  obtain ⟨a,e⟩ := u.input expr_fst
  refine ⟨a+b,fun n d => ?_⟩
  have p := e (given C n (n+d)) (record C (n+d))
  rw [given,fst_pair] at p
  have := go n d
  unfold given
  omega

end
end BusyBeaver.PrefixClock.Information

/-!
A sharp criterion on overhead functions. Summability is sufficient
without auxiliary data, and necessary even if the decoder gets both
indices as extra input.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {G : Nat → Nat} {C : Clock} {U : Conditional}

def precision (G : Nat → Nat) (n : Nat) := total (n+1) G
def numeral (G : Nat → Nat) (b n : Nat) :=
  mark (precision G n+b) (G n+b) (amount G n (precision G n))
def indexCode (G : Nat → Nat) (b : Nat) : Conditional :=
  fun _ n w y => G y+b+1=n ∧ numeral G b y=w

theorem less_precision (h : i<n+1) : G i ≤ precision G n :=
  one_le _ h

theorem below (G : Nat → Nat) (b n : Nat) :
    Inside (precision G n+b) (G n+b+1) (amount G n (precision G n))
      (amount G (n+1) (precision G n)) (numeral G b n) := by
  apply mark_inside (Nat.add_le_add_right (less_precision (Nat.lt_succ_self n)) b)
  rw [Nat.add_sub_add_right,amount,amount,succ]
  exact Nat.le_refl _

theorem earlier_code (G : Nat → Nat) (b : Nat) (lt : i<j) :
    Before (G i+b+1) (numeral G b i) (G j+b+1) (numeral G b j) := by
  apply (below G b i).before (below G b j)
  unfold amount
  apply Nat.le_trans _ (Nat.mul_le_mul_right _
    (nonneg_tail (A:=fun t => 2^(precision G j-G t)) lt))
  rw [←right,←right]
  apply mono
  intro k small
  have a := less_precision (G:=G) small
  have d := less_precision (G:=G) (show k<j+1 by omega)
  rw [←Nat.pow_add,←Nat.pow_add,show precision G i-G k+(precision G j+b)=
    precision G j-G k+(precision G i+b) by omega]
  exact Nat.le_refl _

theorem numeral_expr (h : Unary G) (b : Nat) : Unary (numeral G b) := by
  intro n a
  have p := compiled (a:=fun _ => G) a.succ (h (Expr.var 0))
  have m := compiled (a:=fun e i => 2^(precision G (n e)-G i)) a
    ((Expr.const 2).pow (p.under.sub (h (Expr.var 0))))
  exact mark_expr (p.add (Expr.const b)) ((h a).add (Expr.const b)) m

theorem index_decoder (h : Unary G) (cap : ∀ N T, (∀ i, i<N → G i≤T) →
    amount G N T ≤ 2^(T+b)) : Decoder (indexCode G b) := by
  constructor
  · intro _
    constructor
    · rintro _ _ y ⟨rfl,rfl⟩
      exact (below G b y).fits (cap _ _ (fun _ hi => less_precision hi))
    rintro _ _ x _ _ y ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    rcases Nat.lt_trichotomy x y with lt|rfl|lt
    · exact .inr (.inl (earlier_code _ _ lt))
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr (.inr (earlier_code _ _ lt))
  exact .of_test (fun n w z =>
    (Test.eq ((h (expr_snd z)).add (Expr.const b)).succ n).both
      (Test.eq (numeral_expr h b (expr_snd z)) w))

theorem sufficient (c : Universal C) (u : Best U) (h : Unary G) (p : Summable G) :
    WithoutIndices C U G := by
  obtain ⟨b,cap⟩ := p
  obtain ⟨a,go⟩ := u.compete (index_decoder h cap)
  obtain ⟨s,f⟩ := jump c u
  refine ⟨a+b+s+1,fun n d => ?_⟩
  have := go (show Fits (indexCode G b) (record C (n+d)) (G d+b+1) d from ⟨_,rfl,rfl⟩)
  have := (f n d).1
  omega

/-- An effective overhead G(d) works up to a constant exactly when
the series of 2^(-G(d)) converges. -/
theorem criterion (c : Universal C) (u : Best U) (h : Unary G) :
    (WithoutIndices C U G ↔ Summable G) ∧ (WithIndices C U G ↔ Summable G) :=
  ⟨⟨fun p => necessary c u (extra_information u p),sufficient c u h⟩,
   ⟨necessary c u,fun p => extra_information u (sufficient c u h p)⟩⟩

end
end BusyBeaver.PrefixClock.Information

/-! ## Why finitely many unweighted iterated logarithms fail -/

/-!
Sharp failures at the logarithmic threshold. Even a fixed finite
sum of iterated logarithms, each with coefficient one, falls short.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {G : Nat → Nat} {C : Clock} {U : Conditional}

def liftLog (G : Nat → Nat) (d : Nat) := d.log2 + G d.log2

theorem block_log (lo : 2^k≤n) (hi : n<2^(k+1)) : n.log2=k := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) lo
  have l := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr lo
  have h : ¬k+1≤n.log2 := fun bad => Nat.not_le_of_gt hi
    ((Nat.le_log2 (Nat.ne_of_gt pos)).mp bad)
  omega

theorem total_add (A : Nat → Nat) (m n : Nat) :
    total (m+n) A=total m A + total n (fun i => A (m+i)) := by
  induction n with
  | zero => rw [zero,Nat.add_zero,Nat.add_zero]
  | succ n ih => rw [←Nat.add_assoc,succ,ih,succ,Nat.add_assoc]

theorem group_price (low : ∀ i, i<N → G i≤t) (le : k≤N) :
    amount G k t * 2^N ≤ amount (liftLog G) (2^k) (t+N) := by
  induction k with
  | zero => unfold amount; rw [zero,Nat.zero_mul]; exact Nat.zero_le _
  | succ k ih =>
    have a := ih (by omega)
    have h := low k (by omega)
    have step : amount (liftLog G) (2^(k+1)) (t+N) =
        amount (liftLog G) (2^k) (t+N) + 2^(t-G k)*2^N := by
      unfold amount
      rw [Nat.pow_succ,Nat.mul_two,total_add]
      congr 1
      have same (i) (lt : i<2^k) :
          2^(t+N-liftLog G (2^k+i))=2^(t+N-(k+G k)) := by
        rw [liftLog,block_log (Nat.le_add_right (2^k) i) (by rw [Nat.pow_succ]; omega)]
      rw [eq same,uniform,←Nat.pow_add,←Nat.pow_add,show k+(t+N-(k+G k))=t-G k+N by omega]
    rw [step,amount,succ,Nat.add_mul]
    exact Nat.add_le_add_right a _

theorem ungroup (h : Summable (liftLog G)) : Summable G := by
  obtain ⟨b,p⟩ := h
  refine ⟨b,?_⟩
  intro N T le
  by_cases nul : N=0
  · subst N; unfold amount; rw [zero]; exact Nat.zero_le _
  have good (d) (hd : d<2^N) : liftLog G d ≤ T+N := by
    have lt : d.log2<N := by
      by_cases z : d=0
      · rw [z,Nat.log2_zero]; omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        (Nat.lt_of_le_of_lt (Nat.log2_self_le z) hd)
    have := le _ lt
    unfold liftLog; omega
  have a := Nat.le_trans (group_price le (Nat.le_refl N)) (p _ _ good)
  rw [Nat.add_right_comm T N b,Nat.pow_add _ (T+b)] at a
  exact Nat.le_of_mul_le_mul_right a (Nat.two_pow_pos _)

def iter : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k+1 => liftLog (iter k)

theorem divergent (k : Nat) : ¬Summable (iter k) := by
  induction k with
  | zero =>
    rintro ⟨b,cap⟩
    have h := cap (2^b+1) 0 (fun _ _ => Nat.le_refl _)
    simp only [amount,iter,uniform,Nat.sub_self,Nat.pow_zero,Nat.mul_one,Nat.zero_add] at h
    omega
  | succ k ih => exact fun ok => ih (ungroup ok)

theorem no_iterated_log (c : Universal C) (u : Best U) (k b : Nat) :
    ∃ n d, d+iter k d+b < K U (given C n (n+d)) (record C (n+d)) := by
  apply Classical.byContradiction
  intro no
  exact divergent k (necessary c u ⟨b,fun n d =>
    Nat.le_of_not_gt fun lt => no ⟨n,d,lt⟩⟩)

theorem no_log (c : Universal C) (u : Best U) (b : Nat) :
    ∃ n d, d+d.log2+b < K U (given C n (n+d)) (record C (n+d)) := by
  simpa only [iter,liftLog,Nat.add_zero] using no_iterated_log c u 1 b

end
end BusyBeaver.PrefixClock.Information

#print axioms BusyBeaver.PrefixClock.Information.jump_upper

#print axioms BusyBeaver.PrefixClock.Information.with_indices

#print axioms BusyBeaver.PrefixClock.Information.criterion

#print axioms BusyBeaver.PrefixClock.Information.no_iterated_log
