import EvolvingBeavers.OptimalClock

/-!
# Conditional prefix cost of arbitrary jumps

For any two universal prefix clocks, a quantitative symmetry of
information compares their records. Specializing to one clock gives
the cost of an arbitrary forward jump in terms of the cost of the
jump distance conditional on the destination.
-/

/-! ## Joint weights and a bound at record values -/

/-!
Integer weights for prefix descriptions indexed by their unique
issuance times. A request at index i has length at most i. This
lets us measure all requests through N in units of 2^(-N).
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

theorem fst_bound (t : Nat) : fst t≤t := Nat.sub_le _ _
theorem snd_bound (t : Nat) : snd t≤t :=
  Nat.le_trans (Nat.sub_le _ _) (biggest (P:=fun j => j*j≤t) t).1

theorem len_le (i : Nat) : len i≤i :=
  Nat.le_trans (fst_bound _) (snd_bound _)

theorem one_eq (h : i<n) : tally (fun j => j=i) n=1 := by
  have high : tally (fun j => j=i) n≤1 := single (fun _ _ e _ _ f => e.trans f.symm)
  have low := tally_pos.mpr (show ∃ j<n,j=i from ⟨_,h,rfl⟩)
  omega

theorem flag_bound (P : Prop) : flag P ≤ 1 := by
  by_cases ok : P
  · exact Nat.le_of_eq (flag_true ok)
  rw [flag_false ok]; omega

theorem by_key {I : Nat → Nat} {A : Nat → Nat} (le : ∀ i, i<n → I i<m) :
    total n A = total m (fun x => total n (fun i => flag (x=I i)*A i)) := by
  rw [exchange]
  apply eq
  intro i hi
  rw [right,tally_eq,one_eq (le _ hi),Nat.one_mul]

theorem slice_le {I : Nat → Nat} {A : Nat → Nat} (m n : Nat) :
    total m (fun x => total n (fun i => flag (x=I i)*A i)) ≤ total n A := by
  rw [exchange]
  apply mono
  intro i _
  rw [right,tally_eq]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (single (P:=fun j => j=I i)
    (fun _ _ e _ _ f => e.trans f.symm))) (Nat.le_of_eq (Nat.one_mul _))

def cost (e N i : Nat) := flag (issued e i)*2^(N-len i)
def key (i : Nat) := fst (fst i)
def datum (i : Nat) := snd (fst i)
def mass (e x N m : Nat) := total m (fun i => flag (x=key i)*cost e N i)

theorem key_le (i : Nat) : key i≤i := Nat.le_trans (fst_bound _) (fst_bound _)

theorem cost_row (h : i≤N) :
    cost e N i = total (2^N) (fun z =>
      flag (issued e i ∧ z/2^(N-len i)=labelOf i)) := by
  have le := Nat.le_trans (len_le i) h
  unfold cost
  rw [tally_eq,show 2^N=2^(len i)*2^(N-len i) from by
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow 2 le],
    expand (fun z => issued e i ∧ z=labelOf i)]
  by_cases yes : issued e i
  · rw [flag_true yes]
    simp only [yes,true_and,one_eq yes.1.1]
  rw [flag_false yes,Nat.zero_mul]
  have none : tally (fun z => issued e i ∧ z=labelOf i) (2^len i)=0 := by
    apply Nat.eq_zero_of_not_pos
    intro gt
    obtain ⟨_,_,ok,_⟩ := tally_pos.mp gt
    exact yes ok
  rw [none,Nat.zero_mul]

theorem stream_kraft (e N : Nat) : total (N+1) (cost e N) ≤ 2^N := by
  rw [eq (fun i h => cost_row (e:=e) (N:=N) (i:=i) (by omega : i≤N)),exchange]
  apply Nat.le_trans _ (Nat.le_of_eq ((uniform _ 1).trans (Nat.mul_one _)))
  apply mono
  intro z _
  rw [tally_eq]
  apply single
  rintro i hi ⟨a,p⟩ j hj ⟨b,q⟩
  have li := Nat.le_trans (len_le i) (show i≤N by omega)
  have lj := Nat.le_trans (len_le j) (show j≤N by omega)
  have one : ¬earlier i j := by
    unfold earlier
    rw [←p,←q]
    exact same_slot li lj _
  have two : ¬earlier j i := by
    unfold earlier
    rw [←p,←q]
    exact same_slot lj li _
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact ((apart_issued b a lt).elim one two).elim
  · rfl
  exact ((apart_issued a b lt).elim two one).elim

theorem mass_bound (e N : Nat) :
    total (N+1) (fun x => mass e x N (N+1)) ≤ 2^N :=
  Nat.le_trans (slice_le _ _) (stream_kraft e N)

theorem mass_step (a : issued e i) (b : x=key i) (N : Nat) :
    mass e x N (i+1) = mass e x N i + 2^(N-len i) := by
  unfold mass
  rw [succ,cost,flag_true a,flag_true b,Nat.one_mul,Nat.one_mul]

theorem mass_mono (e x N : Nat) (le : i≤j) :
    mass e x N i ≤ mass e x N j := nonneg_tail le

theorem mass_scale (le : i≤n+1) (high : n≤N) (e x : Nat) :
    mass e x n i * 2^(N-n) = mass e x N i := by
  unfold mass
  rw [←right]
  apply eq
  intro k small
  have := len_le k
  rw [cost,cost,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,show n-len k+(N-n)=N-len k by omega]

theorem mass_rise (le : i≤n+1) (high : n≤N) (ij : i≤j) (e x : Nat) :
    mass e x n i * 2^N ≤ mass e x N j * 2^n := by
  calc
    _ = mass e x n i * 2^(N-n) * 2^n := by rw [Nat.mul_assoc,Nat.pow_sub_mul_pow _ high]
    _ = mass e x N i * 2^n := by rw [mass_scale le high]
    _ ≤ _ := Nat.mul_le_mul_right _ (mass_mono e x _ ij)

theorem test_mass {e x n m : Env → Nat}
    (a : Expr e) (b : Expr x) (c : Expr n) (d : Expr m) :
    Expr (fun r => mass (e r) (x r) (n r) (m r)) := by
  have t := Expr.var 0
  exact compiled (a:=fun r i => flag (x r=key i)*cost (e r) (n r) i) d
    ((Test.eq b.under (expr_fst (expr_fst t))).mul
      ((issued_test a.under t).mul ((Expr.const 2).pow (c.under.sub (len_expr t)))))

end
end BusyBeaver.PrefixClock.Information

/-!
For each output key and each dyadic level, announce the first
time that key's Kraft mass reaches that level. Across all keys and
all levels these announcements cost at most twice the original mass.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

def Cross (e x r s : Nat) :=
  x≤s ∧ r≤s ∧ 2^(s-r)≤mass e x s (s+1)
def First (e x r s : Nat) := Cross e x r s ∧ ¬∃ t<s, Cross e x r t
def arg (i : Nat) := fst (snd i)
def level (i : Nat) := snd (snd i)
def number (s x r : Nat) := pair s (pair x r)
def alarm (e i : Nat) :=
  number (fst i) (arg i) (level i)=i ∧ First e (arg i) (level i) (fst i)

theorem arg_le (i) : arg i≤i := len_le i
theorem level_le (i) : level i≤i := Nat.le_trans (snd_bound _) (snd_bound _)

theorem extend (yes : Cross e x r s) (le : s≤N) : Cross e x r N := by
  obtain ⟨hx,hr,a⟩ := yes
  have b := Nat.mul_le_mul_right (2^(N-s)) a
  rw [←Nat.pow_add,show s-r+(N-s)=N-r by omega,mass_scale (Nat.le_refl _) le] at b
  exact ⟨by omega,by omega,Nat.le_trans b (mass_mono _ _ _ (by omega))⟩

theorem first_unique {P : Nat → Prop} (a : P i ∧ ¬∃ u<i, P u)
    (b : P j ∧ ¬∃ u<j, P u) : i=j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (b.2 ⟨i,h,a.1⟩).elim
  · exact h
  exact (a.2 ⟨j,h,b.1⟩).elim

theorem unique_alarm (p : alarm e i) (q : alarm e j)
    (same : arg i=arg j) (same' : level i=level j) : i=j := by
  have a := p.2
  rw [same,same'] at a
  have eq' := first_unique (P:=Cross e (arg j) (level j)) a q.2
  exact p.1.symm.trans (by rw [same,same',eq']; exact q.1)

/-- Integer geometric sum, ordered from small weights to large ones. -/
theorem geom (m N : Nat) :
    total (N+1) (fun r => flag (2^(N-r)≤m)*2^(N-r)) ≤ 2*m := by
  let A := fun r => flag (2^(N-r)≤m)*2^(N-r)
  have aux (k) (le : k≤N+1) :
      (2^(N+1-k)≤m → total k A + 2^(N+1-k) ≤ 2*m) ∧
      (m<2^(N+1-k) → total k A=0) := by
    induction k with
    | zero => rw [zero]; omega
    | succ k ih =>
      specialize ih (by omega)
      rw [show N+1-k=N-k+1 by omega,Nat.pow_succ] at ih
      rw [show N+1-(k+1)=N-k by omega,succ]
      by_cases a : 2^(N-k) ≤ m
      · have : A k = 2^(N-k) := by unfold A; rw [flag_true a,Nat.one_mul]
        omega
      have : A k = 0 := by unfold A; rw [flag_false a,Nat.zero_mul]
      omega
  have := aux (N+1) (Nat.le_refl _)
  change total (N+1) A ≤ _
  by_cases h : 2^(N+1-(N+1)) ≤ m
  · exact Nat.le_trans (Nat.le_add_right _ _) (this.1 h)
  rw [this.2 (Nat.lt_of_not_ge h)]; exact Nat.zero_le _

def fee (e N i : Nat) := flag (alarm e i)*2^(N-level i)

theorem fee_at (e N x r : Nat) :
    total (N+1) (fun i => flag (r=level i)*(flag (x=arg i)*fee e N i)) ≤
      flag (2^(N-r) ≤ mass e x N (N+1))*2^(N-r) := by
  let P := fun i => r=level i ∧ x=arg i ∧ alarm e i
  have a : total (N+1) (fun i => flag (r=level i)*(flag (x=arg i)*fee e N i)) =
      tally P (N+1)*2^(N-r) := by
    rw [←tally_eq,←right]
    apply eq
    intro i _
    by_cases l : r=level i
    · by_cases k : x=arg i
      · simp only [fee,Nat.one_mul,P,l,k,true_and,flag_true trivial]
      have no : ¬P i := fun h => k h.2.1
      rw [flag_false k,flag_false no,Nat.zero_mul,Nat.mul_zero,Nat.zero_mul]
    have no : ¬P i := fun h => l h.1
    rw [flag_false l,flag_false no,Nat.zero_mul,Nat.zero_mul]
  rw [a]
  apply Nat.mul_le_mul_right
  by_cases pos : 0<tally P (N+1)
  · obtain ⟨i,hi,l,k,al⟩ := tally_pos.mp pos
    have high := extend al.2.1 (Nat.le_trans (fst_bound i) (show i≤N by omega))
    rw [←l,←k] at high
    rw [flag_true high.2.2]
    apply single
    rintro i _ ⟨ri,xi,a⟩ j _ ⟨rj,xj,b⟩
    exact unique_alarm a b (xi.symm.trans xj) (ri.symm.trans rj)
  omega

theorem fee_key (e N x : Nat) :
    total (N+1) (fun i => flag (x=arg i)*fee e N i) ≤ 2*mass e x N (N+1) := by
  rw [by_key (I:=level) (m:=N+1) (fun i hi => Nat.lt_of_le_of_lt (level_le i) hi)]
  exact Nat.le_trans (mono (fun r _ => fee_at e N x r)) (geom _ _)

theorem fee_bound (e N : Nat) : total (N+1) (fee e N) ≤ 2^(N+1) := by
  rw [by_key (I:=arg) (m:=N+1) (fun i hi => Nat.lt_of_le_of_lt (arg_le i) hi)]
  apply Nat.le_trans (mono (fun x _ => fee_key e N x))
  rw [left,Nat.pow_succ,Nat.mul_comm (2^N)]
  exact Nat.mul_le_mul_left 2 (mass_bound e N)

end
end BusyBeaver.PrefixClock.Information

/-!
Assign a prefix description to each dyadic mass threshold. The
first extra bit pays for geometric summation. The second pays for
aligning a subinterval with the binary grid.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

def bottom (e i : Nat) := total i (fee e i)
def top (e i : Nat) := total (i+1) (fee e i)
def msg (e i : Nat) := mark (i+1) (level i+1) (bottom e i)
def notices (e : Nat) : Language := fun n w t =>
  ∃ i, alarm e i ∧ level i+2=n ∧ msg e i=w ∧ arg i+1=t

theorem inside_msg (h : alarm e i) :
    Inside (i+1) (level i+2) (bottom e i) (top e i) (msg e i) := by
  apply mark_inside (Nat.succ_le_succ (level_le _))
  unfold top bottom
  rw [succ,fee,flag_true h,Nat.one_mul,show i+1-(level i+1)=i-level i by omega]
  exact Nat.le_refl _

theorem before_msg (a : alarm e i) (b : alarm e j) (lt : i<j) :
    Before (level i+2) (msg e i) (level j+2) (msg e j) := by
  apply (inside_msg a).before (inside_msg b)
  unfold top bottom
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (nonneg_tail (A:=fee e j) lt))
  rw [←right,←right]
  apply mono
  intro k small
  have := level_le k
  rw [fee,fee,Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,
    show i-level k+(j+1)=j-level k+(i+1) by omega]
  exact Nat.le_refl _

theorem notices_prefix (e : Nat) : Prefix (notices e) := by
  constructor
  · rintro _ _ _ ⟨i,a,rfl,rfl,rfl⟩
    exact (inside_msg a).fits (fee_bound _ _)
  rintro _ _ _ _ _ _ ⟨i,a,rfl,rfl,rfl⟩ ⟨j,b,rfl,rfl,rfl⟩
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact .inr (.inl (before_msg a b lt))
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr (.inr (before_msg b a lt))

theorem first_test {e x r s : Env → Nat}
    (a : Expr e) (b : Expr x) (c : Expr r) (d : Expr s) :
    Test (fun z => First (e z) (x z) (r z) (s z)) := by
  have cross {e x r s : Env → Nat} (a : Expr e) (b : Expr x) (c : Expr r) (d : Expr s) :
      Test (fun z => Cross (e z) (x z) (r z) (s z)) :=
    (Test.le b d).both ((Test.le c d).both
      (Test.le ((Expr.const 2).pow (d.sub c)) (test_mass a b d d.succ)))
  exact (cross a b c d).both (Test.exists_lt d
    (p:=fun z t => Cross (e z) (x z) (r z) t)
    (cross a.under b.under c.under (Expr.var 0))).neg

theorem arg_expr : Unary arg := len_expr
theorem level_expr : Unary level := fun i => expr_snd (expr_snd i)
theorem alarm_test : Testable alarm := fun a i =>
  (Test.eq (expr_pair (expr_fst i) (expr_pair (arg_expr i) (level_expr i))) i).both
    (first_test a (arg_expr i) (level_expr i) (expr_fst i))

theorem bottom_expr : Binary bottom := by
  intro e i a b
  exact compiled (a:=fun z => fee (e z) (i z)) b
    ((alarm_test a.under (Expr.var 0)).mul
      ((Expr.const 2).pow (b.under.sub (level_expr (Expr.var 0)))))

theorem notices_enum (e : Nat) : Enumerable (notices e) := by
  refine ⟨fun n w t i => alarm e i ∧ level i+2=n ∧ msg e i=w ∧ arg i+1=t,?_,
    fun _ _ _ => Iff.rfl⟩
  intro n w t i a b c d
  have m := mark_expr d.succ (level_expr d).succ (bottom_expr (Expr.const e) d)
  exact (alarm_test (Expr.const e) d).both
    ((Test.eq (level_expr d).succ.succ a).both
      ((Test.eq m b).both (Test.eq (arg_expr d).succ c)))

theorem notify (h : Cross e x r s) : ∃ w, notices e (r+2) w (x+1) := by
  obtain ⟨t,p,early⟩ := firstWitness (P:=Cross e x r) h
  have a : First e x r t := ⟨p,fun ⟨u,lt,yes⟩ => early u lt yes⟩
  refine ⟨msg e (number t x r), number t x r,?_,?_,rfl,?_⟩
  · simp only [alarm,number,arg,level,fst_pair,snd_pair,true_and,a]
  · simp only [level,number,fst_pair,snd_pair]
  simp only [arg,number,fst_pair,snd_pair]

def Cap (e x r : Nat) := ∀ N, mass e x N (N+1)*2^r ≤ 2^N

theorem cap_zero (e x : Nat) : Cap e x 0 := by
  intro N
  rw [Nat.pow_zero,Nat.mul_one]
  apply Nat.le_trans _ (stream_kraft e N)
  apply mono
  intro i _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (flag_bound _)) (Nat.le_of_eq (Nat.one_mul _))

theorem cap_of_small (go : ∀ s, ¬Cross e x r s) : Cap e x r := by
  intro N
  let T := N+x+r
  have sr : r≤T := by unfold T; omega
  have st : N≤T := by unfold T; omega
  have less : mass e x T (T+1) ≤ 2^(T-r) := by
    apply Nat.le_of_not_gt
    exact fun gt => go T ⟨by unfold T;omega,sr,Nat.le_of_lt gt⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (T-N))
  calc
    _ = mass e x N (N+1)*2^(T-N)*2^r := by ac_rfl
    _ = mass e x T (N+1)*2^r := by rw [mass_scale (Nat.le_refl _) st]
    _ ≤ 2^(T-r)*2^r := Nat.mul_le_mul_right _
      (Nat.le_trans (mass_mono e x _ (Nat.succ_le_succ st)) less)
    _ = _ := by rw [Nat.pow_sub_mul_pow 2 sr,Nat.mul_comm (2^N),Nat.pow_sub_mul_pow 2 st]

theorem cap_mono (a : Cap e x r) (le : m≤r) : Cap e x m :=
  fun N => Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) (a N)

/-- The mass assigned to any number at least as large as the j-bit
record is at most a constant times 2^(-j). -/
theorem mass_record {C : Clock} (u : Universal C) (e : Nat) :
    ∃ c, ∀ j x, record C j ≤ x → Cap e x (j-c) := by
  obtain ⟨c,h⟩ := u (notices e) (notices_prefix _) (notices_enum _)
  refine ⟨c+2,?_⟩
  intro j x le
  by_cases small : j≤c+2
  · rw [Nat.sub_eq_zero_of_le small]
    exact cap_zero _ _
  apply cap_of_small
  intro s bad
  obtain ⟨w,yes⟩ := notify bad
  have big := h yes
  rw [show j-(c+2)+2+c=j by omega] at big
  omega

end
end BusyBeaver.PrefixClock.Information

/-! ## Conditional descriptions and reverse descriptions -/

/-!
Conditional prefix descriptions. On an input x, rescale just the
requests with that key by a computable number of bits. Reject any
request for which the rescaled cumulative mass exceeds one. This
makes the domain prefix-free even for incorrect inputs.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

abbrev Conditional := Nat → Language

structure Decoder (A : Conditional) : Prop where
  prefixAt : ∀ x, Prefix (A x)
  runs : Enumerable (fun n w z => A (fst z) n w (snd z))

def Fits (A : Conditional) (x n y : Nat) := ∃ w, A x n w y

def Used (e x r i : Nat) := issued e i ∧ x=key i ∧ r≤len i ∧
  mass e x i (i+1)*2^r≤2^i
def code (e x r i : Nat) :=
  mark i (len i-r) (mass e x i i*2^r)

def discount (e : Nat) (R : Nat → Nat) : Conditional := fun x n w y =>
  ∃ i, Used e x (R x) i ∧ len i-R x+1=n ∧ code e x (R x) i=w ∧ datum i=y

theorem code_inside (ok : Used e x r i) :
    Inside i (len i-r+1) (mass e x i i*2^r) (mass e x i (i+1)*2^r) (code e x r i) := by
  have := len_le i
  have le := ok.2.2.1
  apply mark_inside (by omega)
  rw [mass_step ok.1 ok.2.1,Nat.add_mul,←Nat.pow_add,show i-(len i-r)=i-len i+r by omega]
  exact Nat.le_refl _

theorem code_before (a : Used e x r i) (b : Used e x r j) (lt : i<j) :
    Before (len i-r+1) (code e x r i) (len j-r+1) (code e x r j) := by
  apply (code_inside a).before (code_inside b)
  rw [Nat.mul_right_comm _ (2^r) (2^j),Nat.mul_right_comm _ (2^r) (2^i)]
  exact Nat.mul_le_mul_right _ (mass_rise (Nat.le_refl _) (Nat.le_of_lt lt) lt _ _)

theorem discount_prefix (e : Nat) (R : Nat → Nat) (x : Nat) :
    Prefix (discount e R x) := by
  constructor
  · rintro _ _ _ ⟨i,a,rfl,rfl,rfl⟩
    exact (code_inside a).fits a.2.2.2
  rintro _ _ _ _ _ _ ⟨i,a,rfl,rfl,rfl⟩ ⟨j,b,rfl,rfl,rfl⟩
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact .inr (.inl (code_before a b lt))
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr (.inr (code_before b a lt))

theorem discount_decoder (e : Nat) {R : Nat → Nat} (h : Unary R) :
    Decoder (discount e R) := by
  refine ⟨discount_prefix e R,fun n w z i => Used e (fst z) (R (fst z)) i ∧
    len i - R (fst z) +1=n ∧ code e (fst z) (R (fst z)) i=w ∧ datum i=snd z,
    ?_,fun _ _ _ => Iff.rfl⟩
  intro n w z i a b c d
  have f := Expr.const e
  have l := len_expr d
  have x := expr_fst c
  have r := h x
  have pow := (Expr.const 2).pow r
  have ok := (issued_test f d).both ((Test.eq x (expr_fst (expr_fst d))).both
    ((Test.le r l).both (Test.le ((test_mass f x d d.succ).mul pow) ((Expr.const 2).pow d))))
  have val := mark_expr d (l.sub r) ((test_mass f x d d).mul pow)
  exact ok.both ((Test.eq (l.sub r).succ a).both ((Test.eq val b).both
    (Test.eq (expr_snd (expr_fst d)) (expr_snd c))))

theorem active (yes : issued e i) (matchKey : x=key i) (cap : Cap e x r) :
    Used e x r i := by
  have pay := cap i
  refine ⟨yes,matchKey,?_,pay⟩
  rw [mass_step yes matchKey,Nat.add_mul,←Nat.pow_add] at pay
  have le : 2^(i-len i+r) ≤ 2^i := Nat.le_trans (Nat.le_add_left _ _) pay
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
  omega

theorem recode {R : Nat → Nat} (yes : issued e i) (h : x=key i)
    (g : y=datum i) (cap : Cap e x (R x)) :
    ∃ k, Fits (discount e R) x k y ∧ k+R x=len i+1 := by
  have ok := active yes h cap
  have le := ok.2.2.1
  exact ⟨_,⟨_,i,ok,rfl,rfl,g.symm⟩,by omega⟩

variable {C : Clock} {P : Language}

/-- Given a record, subtract its bit budget from the price of a joint
description to recover the other component. The constants are uniform
in both the record and the requested output. -/
theorem subtract_record (u : Universal C) (p : Prefix P) (q : Enumerable P) :
    ∃ (c : Nat) (A : Conditional), Decoder A ∧
      ∀ ⦃j l w y⦄, P l w (pair (record C j) y) →
        ∃ k, Fits A (record C j) k y ∧ k+j≤l+c := by
  obtain ⟨g,step⟩ := u.stride
  obtain ⟨e,matchP⟩ := source_index p q
  obtain ⟨a,bound⟩ := mass_record u e
  let R x := locate C g x - a
  have h : Unary R := fun x => (locate_expr C g x).sub (Expr.const a)
  refine ⟨a+g+1,discount e R,discount_decoder _ h,?_⟩
  intro j l w y yes
  obtain ⟨i,ok,price,_,val⟩ := (matchP _ _ _).mp yes
  have est := step.index j
  have cap : Cap e (record C j) (R (record C j)) :=
    cap_mono (bound j _ (Nat.le_refl _)) (by unfold R; omega)
  have main : record C j=key i := by rw [key,val,fst_pair]
  have tail : y=datum i := by rw [datum,val,snd_pair]
  obtain ⟨k,fit,size⟩ := recode ok main tail cap
  unfold R at size
  exact ⟨k,fit,by omega⟩

end
end BusyBeaver.PrefixClock.Information

/-!
A prefix word for x followed by a word that decodes to y on input x
is a prefix word for the ordered pair (y,x). The first word can be
shorter or longer than the second.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

def cat (u b v : Nat) := u*2^b+v

theorem cat_fits (first : u<2^a) (last : v<2^b) : cat u b v<2^(a+b) := by
  have le := Nat.mul_le_mul_right (2^b) first
  rw [Nat.succ_mul] at le
  rw [cat,Nat.pow_add]
  omega

theorem cat_head (ord : Before a u c w) (last : v<2^b) (d z : Nat) :
    Before (a+b) (cat u b v) (c+d) (cat w d z) := by
  have le : cat u b v+1 ≤ (u+1)*2^b := by rw [Nat.succ_mul,cat]; omega
  unfold Before
  rw [Nat.pow_add,Nat.pow_add]
  calc
    _ ≤ ((u+1)*2^b)*(2^c*2^d) := Nat.mul_le_mul_right _ le
    _ = ((u+1)*2^c)*(2^b*2^d) := by ac_rfl
    _ ≤ (w*2^a)*(2^b*2^d) := Nat.mul_le_mul_right _ ord
    _ = (w*2^d)*(2^a*2^b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem cat_tail (a u : Nat) (ord : Before b v d z) :
    Before (a+b) (cat u b v) (a+d) (cat u d z) := by
  unfold Before cat
  rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add,Nat.add_mul,Nat.add_mul (u*2^d) z]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.mul_comm (2^a) (2^d),Nat.mul_comm (2^a) (2^b),←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ord

variable {P : Language} {A : Conditional}

def joint (P : Language) (A : Conditional) : Language := fun n w z =>
  ∃ a u b v x y, P a u x ∧ A x b v y ∧ a+b=n ∧ cat u b v=w ∧ pair y x=z

theorem joint_prefix (p : Prefix P) (q : Decoder A) : Prefix (joint P A) := by
  constructor
  · rintro _ _ _ ⟨a,u,b,v,x,y,h,i,rfl,rfl,rfl⟩
    exact cat_fits (p.fits h) ((q.prefixAt _).fits i)
  rintro _ _ _ _ _ _ ⟨a,u,b,v,x,y,h,i,rfl,rfl,rfl⟩ ⟨c,w,d,z,r,s,j,k,rfl,rfl,rfl⟩
  rcases p.free h j with ⟨rfl,rfl,rfl⟩|left|right
  · rcases (q.prefixAt _).free i k with ⟨rfl,rfl,rfl⟩|ord|ord
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact .inr (.inl (cat_tail _ _ ord))
    exact .inr (.inr (cat_tail _ _ ord))
  · exact .inr (.inl (cat_head left ((q.prefixAt _).fits i) _ _))
  exact .inr (.inr (cat_head right ((q.prefixAt _).fits k) _ _))

theorem joint_intro (p : P a u x) (q : A x b v y) :
    joint P A (a+b) (cat u b v) (pair y x) := ⟨_,_,_,_,_,_,p,q,rfl,rfl,rfl⟩

private abbrev Rule := Nat → Nat → Nat → Nat → Prop
private def check (W V : Rule) (n w z t : Nat) : Prop :=
  let l := fst t
  let r := snd t
  let a := fst l
  let u := fst (snd l)
  let b := fst r
  let v := fst (snd r)
  let x := snd z
  let y := fst z
  W a u x (snd (snd l)) ∧ V b v (pair x y) (snd (snd r)) ∧
    a+b=n ∧ cat u b v=w ∧ pair y x=z

theorem joint_enum (p : Enumerable P) (q : Decoder A) : Enumerable (joint P A) := by
  obtain ⟨W,hw,pw⟩ := p
  obtain ⟨V,hv,qv⟩ := q.runs
  have rule (b v x y) : A x b v y ↔ ∃ c, V b v (pair x y) c := by
    simpa only [fst_pair,snd_pair] using qv b v (pair x y)
  refine ⟨check W V,?_,?_⟩
  · intro n w z t hn hz hy ht
    have l := expr_fst ht
    have r := expr_snd ht
    have a := expr_fst l
    have b := expr_fst r
    have u := expr_fst (expr_snd l)
    have v := expr_fst (expr_snd r)
    have x := expr_snd hy
    have y := expr_fst hy
    have c := (u.mul ((Expr.const 2).pow b)).add v
    exact (hw a u x (expr_snd (expr_snd l))).both
      ((hv b v (expr_pair x y) (expr_snd (expr_snd r))).both
      ((Test.eq (a.add b) hn).both ((Test.eq c hz).both (Test.eq (expr_pair y x) hy))))
  intro n w z
  constructor
  · rintro ⟨a,u,b,v,x,y,h,i,rfl,rfl,rfl⟩
    obtain ⟨f,g⟩ := (pw _ _ _).mp h
    obtain ⟨l,k⟩ := (rule _ _ _ _).mp i
    refine ⟨pair (pair a (pair u f)) (pair b (pair v l)),?_⟩
    simp only [check,fst_pair,snd_pair,g,k,and_self]
  rintro ⟨t,h,i,a,b,c⟩
  exact ⟨_,_,_,_,_,_,(pw _ _ _).mpr ⟨_,h⟩,(rule _ _ _ _).mpr ⟨_,i⟩,a,b,c⟩

end
end BusyBeaver.PrefixClock.Information

/-!
Information balance between any two prefix clock records, even
when the two clocks are different and either record is zero.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {C D : Clock} {A : Conditional}

/-- One extra bit allows a default record of zero at small budgets. -/
def seed (C : Clock) : Language := fun n w x =>
  (n=1 ∧ w=0 ∧ x=0) ∨ ∃ k v, C.halt k v x ∧ k+1=n ∧ tag k v=w

theorem zero_before (k v : Nat) : Before 1 0 (k+1) (tag k v) := by
  unfold Before tag
  rw [Nat.pow_one,Nat.pow_succ,Nat.one_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem seed_prefix (C : Clock) : Prefix (seed C) := by
  constructor
  · rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨k,v,h,rfl,rfl⟩)
    · decide
    exact tag_fits 0 (C.prefixCode.fits h)
  rintro _ _ _ _ _ _ (⟨rfl,rfl,rfl⟩|⟨k,v,h,rfl,rfl⟩)
    (⟨rfl,rfl,rfl⟩|⟨l,u,g,rfl,rfl⟩)
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl (zero_before _ _))
  · exact .inr (.inr (zero_before _ _))
  rcases C.prefixCode.free h g with ⟨rfl,rfl,rfl⟩|a|a
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl (tagged 0 a))
  exact .inr (.inr (tagged 0 a))

theorem seed_enum (C : Clock) : Enumerable (seed C) := by
  refine ⟨fun n w x t => (n=1 ∧ w=0 ∧ x=0) ∨
    C.halt (fst t) (snd t) x ∧ fst t+1=n ∧ tag (fst t) (snd t)=w,?_,?_⟩
  · intro n w x t a b c d
    have k := expr_fst d
    have v := expr_snd d
    exact ((Test.eq a (Expr.const 1)).both ((Test.isZero b).both (Test.isZero c))).either
      ((C.test k v c).both ((Test.eq k.succ a).both
      (Test.eq (((Expr.const 2).pow k).add v) b)))
  intro n w x
  constructor
  · rintro (e|⟨k,v,h⟩)
    · exact ⟨0,.inl e⟩
    exact ⟨pair k v,.inr (by simpa only [fst_pair,snd_pair] using h)⟩
  rintro ⟨t,h|h⟩
  · exact .inl h
  exact .inr ⟨_,_,h⟩

theorem seed_record (C : Clock) (i : Nat) :
    ∃ n w, seed C n w (record C i) ∧ n≤i+1 := by
  rcases (record_spec C i).1 with z|⟨k,lt,v,_,h⟩
  · exact ⟨1,0,.inl ⟨rfl,rfl,z⟩,by omega⟩
  exact ⟨_,_,.inr ⟨_,_,h,rfl,rfl⟩,by omega⟩

/-- A conditional prefix code of length l from the i-bit record to
the j-bit record yields one of length at most l+i-j+O(1) in reverse.
The decoder and the additive constant work simultaneously for all i,j. -/
theorem reverse (C : Clock) (u : Universal D) (a : Decoder A) :
    ∃ (c : Nat) (R : Conditional), Decoder R ∧
      ∀ ⦃i j l⦄, Fits A (record C i) l (record D j) →
        ∃ k, Fits R (record D j) k (record C i) ∧ k+j≤l+i+c := by
  obtain ⟨c,R,ok,go⟩ := subtract_record u (joint_prefix (seed_prefix C) a)
    (joint_enum (seed_enum C) a)
  refine ⟨c+1,R,ok,?_⟩
  rintro i j l ⟨w,h⟩
  obtain ⟨n,v,p,le⟩ := seed_record C i
  obtain ⟨k,r,lt⟩ := go (joint_intro p h)
  exact ⟨k,r,by omega⟩

/-- Even the best message in a fixed prefix decoder must pay at least
the difference in bit budgets, up to a constant. -/
theorem lower (C : Clock) (u : Universal D) (a : Decoder A) :
    ∃ c, ∀ ⦃i j l⦄, Fits A (record C i) l (record D j) → j ≤ l+i+c := by
  obtain ⟨c,_,_,go⟩ := reverse C u a
  refine ⟨c,?_⟩
  intro i j l h
  obtain ⟨k,_,high⟩ := go h
  omega

end
end BusyBeaver.PrefixClock.Information

/-! ## Optimal conditional decoding and balance -/

/-!
A single optimal conditional prefix decoder. The conflict check is
performed separately on each input. The compiler charge for a source
does not depend on that input.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional}

structure Best (U : Conditional) : Prop extends Decoder U where
  simulate : ∀ A, Decoder A → ∃ c, ∀ ⦃x n y⦄, Fits A x n y →
    ∃ k, Fits U x k y ∧ k≤n+c

def candidate (e x i : Nat) := raw e i ∧ key i=x
def admitted (e x i : Nat) := candidate e x i ∧
  ¬∃ j<i, candidate e x j ∧ ¬earlier j i ∧ ¬earlier i j

def library : Conditional := fun x n w y =>
  ∃ e i, admitted e x i ∧ span e (len i)=n ∧ tag (len i) (labelOf i)=w ∧ datum i=y

theorem candidate_test : Effective candidate :=
  fun e x i => (raw_test e i).both (Test.eq (expr_fst (expr_fst i)) x)

theorem admitted_test : Effective admitted := by
  intro e x i a b c
  exact (candidate_test a b c).both (Test.exists_lt c
    (p:=fun z j => candidate (e z) (x z) j ∧ ¬earlier j (i z) ∧ ¬earlier (i z) j)
    ((candidate_test a.under b.under (Expr.var 0)).both
      ((earlier_test (Expr.var 0) c.under).neg.both
      (earlier_test c.under (Expr.var 0)).neg))).neg

theorem separate (h : admitted e x i) (a : admitted e x j) (lt : i<j) :
    earlier i j ∨ earlier j i := by
  by_cases b : earlier i j
  · exact .inl b
  exact .inr (Classical.byContradiction fun g => a.2 ⟨i,lt,h.1,b,g⟩)

theorem library_prefix (x : Nat) : Prefix (library x) := by
  constructor
  · rintro _ _ _ ⟨_,_,yes,rfl,rfl,rfl⟩
    exact tag_fits _ yes.1.1.1
  rintro _ _ _ _ _ _ ⟨e,i,a,rfl,rfl,rfl⟩ ⟨f,j,b,rfl,rfl,rfl⟩
  rcases Nat.lt_trichotomy f e with lt|rfl|lt
  · exact .inr (.inl (different lt a.1.1.1 _ _))
  · rcases Nat.lt_trichotomy i j with lt|rfl|lt
    · exact .inr ((separate a b lt).imp (tagged _) (tagged _))
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr ((separate b a lt).symm.imp (tagged _) (tagged _))
  exact .inr (.inr (different lt b.1.1.1 _ _))

theorem library_decoder : Decoder library := by
  refine ⟨library_prefix,fun n w z t => admitted (fst t) (fst z) (snd t) ∧
    span (fst t) (len (snd t))=n ∧ tag (len (snd t)) (labelOf (snd t))=w ∧
    datum (snd t)=snd z,?_,?_⟩
  · intro n w z t a b c d
    have e := expr_fst d
    have i := expr_snd d
    have l := len_expr i
    exact (admitted_test e (expr_fst c) i).both
      ((Test.eq (l.add e.succ) a).both
        ((Test.eq (((Expr.const 2).pow l).add (label_expr i)) b).both
        (Test.eq (expr_snd (expr_fst i)) (expr_snd c))))
  intro n w z
  constructor
  · rintro ⟨e,i,h⟩
    exact ⟨pair e i,by simpa only [fst_pair,snd_pair] using h⟩
  rintro ⟨_,h⟩
  exact ⟨_,_,h⟩

theorem library_best : Best library := by
  refine ⟨library_decoder,?_⟩
  intro A p
  obtain ⟨e,source⟩ := table_index p.runs
  have valid {i x} (ok : candidate e x i) : A x (len i) (labelOf i) (datum i) := by
    rw [←ok.2]
    exact (source _ _ _).mpr ⟨_,_,ok.1.2⟩
  refine ⟨e+1,?_⟩
  rintro x n y ⟨w,h⟩
  have s := source n w (pair x y)
  simp only [fst_pair,snd_pair] at s
  obtain ⟨v,u,yes⟩ := s.mp h
  let T i := candidate e x i ∧ len i=n ∧ labelOf i=w ∧ datum i=y
  have t : T (pair (pair x y) (pair n (pair w (pair v u)))) := by
    simpa only [T,candidate,key,datum,raw,len,labelOf,fst_pair,snd_pair,and_true]
      using And.intro ((p.prefixAt x).fits h) yes
  obtain ⟨i,⟨ok,b,c,d⟩,first⟩ := firstWitness (P:=T) t
  have go : admitted e x i := by
    refine ⟨ok,?_⟩
    rintro ⟨j,lt,a,l,r⟩
    rcases (p.prefixAt x).free (valid a) (valid ok) with same|s|s
    · exact first _ lt ⟨a,same.1.trans b,same.2.1.trans c,same.2.2.trans d⟩
    · exact l s
    exact r s
  exact ⟨_,⟨_,e,i,go,rfl,rfl,d⟩,by unfold span; omega⟩

end
end BusyBeaver.PrefixClock.Information

/-!
For arbitrary optimal conditional prefix descriptions, the forward
and backward message lengths differ by the change in record budget,
with a constant error for every pair of indices.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U V : Conditional} {C D : Clock}

/-- Prefix complexity K_U(y | x). Arguments are input first, result last. -/
def K (U : Conditional) (x y : Nat) :=
  if h : ∃ n, Fits U x n y ∧ ∀ k, k<n → ¬Fits U x k y
  then Classical.choose h else 0

def literal (v : Nat) : Conditional := fun _ n w y => n=0 ∧ w=0 ∧ y=v

theorem literal_decoder (v : Nat) : Decoder (literal v) := by
  constructor
  · intro x
    constructor
    · rintro _ _ _ ⟨rfl,rfl,rfl⟩; decide
    rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
    exact .inl ⟨rfl,rfl,rfl⟩
  exact .of_test (fun n w z => (Test.isZero n).both
    ((Test.isZero w).both (Test.eq (expr_snd z) (Expr.const v))))

theorem Best.spec (h : Best U) (x y) :
    Fits U x (K U x y) y ∧ ∀ ⦃k⦄, Fits U x k y → K U x y≤k := by
  obtain ⟨_,ok⟩ := h.simulate _ (literal_decoder y)
  obtain ⟨n,yes,_⟩ := ok (show Fits (literal y) x 0 y from ⟨0,rfl,rfl,rfl⟩)
  have mi := firstWitness (P:=fun k => Fits U x k y) yes
  rw [K,dif_pos mi]
  obtain ⟨p,q⟩ := Classical.choose_spec mi
  exact ⟨p,fun _ ht => Nat.le_of_not_gt fun bad => q _ bad ht⟩

theorem Best.compete (h : Best U) (p : Decoder A) :
    ∃ c, ∀ ⦃x n y⦄, Fits A x n y → K U x y ≤ n+c := by
  obtain ⟨c,go⟩ := h.simulate A p
  refine ⟨c,?_⟩
  intro x n y yes
  obtain ⟨k,hit,le⟩ := go yes
  exact Nat.le_trans ((h.spec _ _).2 hit) le

theorem direction (C : Clock) (d : Universal D) (p : Best U) (q : Best V) :
    ∃ c, ∀ i j,
      K V (record D j) (record C i)+j ≤ K U (record C i) (record D j)+i+c := by
  obtain ⟨a,A,ok,go⟩ := reverse C d p.toDecoder
  obtain ⟨b,short⟩ := q.compete ok
  refine ⟨a+b,?_⟩
  intro i j
  obtain ⟨k,fit,le⟩ := go (i:=i) (j:=j) (p.spec _ _).1
  have := short fit
  omega

/-- K(B_j | B_i) + i = K(B_i | B_j) + j + O(1). There is no
restriction on the distance j-i. -/
theorem balance (c : Universal C) (d : Universal D) (p : Best U) (q : Best V) :
    ∃ b, ∀ i j,
      K U (record C i) (record D j)+i ≤ K V (record D j) (record C i)+j+b ∧
      K V (record D j) (record C i)+j ≤ K U (record C i) (record D j)+i+b := by
  obtain ⟨a,f⟩ := direction D c q p
  obtain ⟨b,g⟩ := direction C d p q
  exact ⟨max a b,fun i j => by have := f j i; have := g i j; omega⟩

theorem jump_balance (c : Universal C) (p : Best U) :
    ∃ b, ∀ n d,
      K U (record C n) (record C (n+d)) ≤ d+K U (record C (n+d)) (record C n)+b ∧
      d+K U (record C (n+d)) (record C n) ≤ K U (record C n) (record C (n+d))+b := by
  obtain ⟨b,h⟩ := balance c c p p
  exact ⟨b,fun n d => by have := h n (n+d); omega⟩

end
end BusyBeaver.PrefixClock.Information

/-! ## Jump distance and the one-bit case -/

/-!
Finite choices of total computable postprocessing cost a bounded
number of prefix bits, uniformly in the input and output.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional}

def post (A : Conditional) (f : Nat → Nat → Nat) : Conditional :=
  fun x n w z => ∃ y, A x n w y ∧ f x y=z

theorem post_decoder (ok : Decoder A) {f : Nat → Nat → Nat} (h : Binary f) :
    Decoder (post A f) := by
  constructor
  · intro x
    constructor
    · rintro _ _ _ ⟨_,yes,_⟩; exact (ok.prefixAt x).fits yes
    rintro _ _ _ _ _ _ ⟨_,yes,rfl⟩ ⟨_,yes',rfl⟩
    rcases (ok.prefixAt x).free yes yes' with ⟨rfl,rfl,rfl⟩|alt
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr alt
  obtain ⟨W,test,spec⟩ := ok.runs
  have eqv (n w x y) : A x n w y ↔ ∃ i, W n w (pair x y) i := by
    simpa only [fst_pair,snd_pair] using spec n w (pair x y)
  refine ⟨fun n w z t => W n w (pair (fst z) (fst t)) (snd t) ∧
    f (fst z) (fst t)=snd z,?_,?_⟩
  · intro n w z t a b c d
    have x := expr_fst c
    have y := expr_fst d
    exact (test a b (expr_pair x y) (expr_snd d)).both (Test.eq (h x y) (expr_snd c))
  intro n w z
  constructor
  · rintro ⟨y,p,q⟩
    obtain ⟨i,r⟩ := (eqv _ _ _ _).mp p
    exact ⟨pair y i,by simp only [fst_pair,snd_pair,r,q,and_self]⟩
  rintro ⟨_,p,q⟩
  exact ⟨_,(eqv _ _ _ _).mpr ⟨_,p⟩,q⟩

theorem Best.post (u : Best U) {f : Nat → Nat → Nat} (h : Binary f) :
    ∃ c, ∀ x y, K U x (f x y) ≤ K U x y+c := by
  obtain ⟨c,go⟩ := u.compete (post_decoder u.toDecoder h)
  refine ⟨c,fun x y => ?_⟩
  obtain ⟨w,ok⟩ := (u.spec x y).1
  exact go ⟨w,y,ok,rfl⟩

theorem finite {F : Nat → Nat → Prop} (inc : ∀ i c d, c≤d → F i c → F i d)
    (h : ∀ i, ∃ c, F i c) (g : Nat) : ∃ c, ∀ i, i<g → F i c := by
  induction g with
  | zero => exact ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ g ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := h g
    refine ⟨max c d,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact inc _ _ _ (Nat.le_max_right _ _) hd
    exact inc _ _ _ (Nat.le_max_left _ _) (hc _ lt)

theorem Best.finite_post (u : Best U) {f : Nat → Nat → Nat → Nat → Nat}
    (h : ∀ a b, Binary (f a b)) (g : Nat) :
    ∃ c, ∀ a, a<g → ∀ b, b<g → ∀ x y, K U x (f a b x y) ≤ K U x y+c := by
  apply finite (F:=fun a c => ∀ b, b<g → ∀ x y, K U x (f a b x y) ≤ K U x y+c)
  · intro a c d le p b hb x y
    exact Nat.le_trans (p b hb x y) (Nat.add_le_add_left le _)
  intro a
  apply finite (F:=fun b c => ∀ x y, K U x (f a b x y) ≤ K U x y+c)
  · intro b c d le p x y
    exact Nat.le_trans (p x y) (Nat.add_le_add_left le _)
  exact fun b => u.post (h a b)

theorem Best.const (u : Best U) (y : Nat) : ∃ c, ∀ x, K U x y≤c := by
  obtain ⟨c,go⟩ := u.compete (literal_decoder y)
  exact ⟨0+c,fun _ => go ⟨0,rfl,rfl,rfl⟩⟩

end
end BusyBeaver.PrefixClock.Information

/-!
Exact cost of an arbitrary forward jump. The error term is constant
even when neither the current budget nor the jump distance is known
to the decoder.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {C : Clock} {U : Conditional}

theorem offset (s : Stride C g) (n : Nat) :
    ∃ a, a<g ∧ locate C g (record C n)+a=n := by
  have := s.index n
  exact ⟨n-locate C g (record C n),by omega,by omega⟩

theorem backward (c : Universal C) (u : Best U) :
    ∃ b, ∀ n d,
      K U (record C (n+d)) (record C n) ≤ K U (record C (n+d)) d + b ∧
      K U (record C (n+d)) d ≤ K U (record C (n+d)) (record C n) + b := by
  obtain ⟨g,s⟩ := c.stride
  let rewind := fun (a _ x y : Nat) => through C (locate C g x+a-y) x
  let diff := fun a b x y => locate C g x + a - (locate C g y + b)
  have one : ∀ a b, Binary (rewind a b) := fun a _ => fun x y =>
    through_expr C (((locate_expr C g x).add (Expr.const a)).sub y) x
  have two : ∀ a b, Binary (diff a b) := fun a b => fun x y =>
    ((locate_expr C g x).add (Expr.const a)).sub ((locate_expr C g y).add (Expr.const b))
  obtain ⟨p,f⟩ := u.finite_post one g
  obtain ⟨q,h⟩ := u.finite_post two g
  refine ⟨max p q,?_⟩
  intro n d
  obtain ⟨a,ha,ea⟩ := offset s (n+d)
  obtain ⟨b,hb,eb⟩ := offset s n
  have back := f a ha b hb (record C (n+d)) d
  have dist := h a ha b hb (record C (n+d)) (record C n)
  unfold rewind at back
  unfold diff at dist
  rw [ea,Nat.add_sub_cancel,close (record_mono C (Nat.le_add_right n d))] at back
  rw [ea,eb,Nat.add_sub_cancel_left] at dist
  omega

/-- K(B(n+d) | B(n)) = d + K(d | B(n+d)) + O(1).
The O(1) depends only on the reference clock and decoder. -/
theorem jump (c : Universal C) (u : Best U) :
    ∃ b, ∀ n d,
      K U (record C n) (record C (n+d)) ≤ d+K U (record C (n+d)) d+b ∧
      d+K U (record C (n+d)) d ≤ K U (record C n) (record C (n+d))+b := by
  obtain ⟨a,h⟩ := backward c u
  obtain ⟨b,g⟩ := jump_balance c u
  exact ⟨a+b,fun n d => by have := h n d; have := g n d; omega⟩

theorem fixed_distance (c : Universal C) (u : Best U) (d : Nat) :
    ∃ b, ∀ n, K U (record C n) (record C (n+d)) ≤ b := by
  obtain ⟨a,h⟩ := jump c u
  obtain ⟨k,f⟩ := u.const d
  refine ⟨d+k+a,fun n => ?_⟩
  have := (h n d).1
  have := f (record C (n+d))
  omega

theorem next_constant (c : Universal C) (u : Best U) :
    ∃ b, ∀ n, K U (record C n) (record C (n+1)) ≤ b := fixed_distance c u 1

end
end BusyBeaver.PrefixClock.Information

#print axioms BusyBeaver.PrefixClock.Information.library_best

#print axioms BusyBeaver.PrefixClock.Information.balance

#print axioms BusyBeaver.PrefixClock.Information.jump

#print axioms BusyBeaver.PrefixClock.Information.next_constant
