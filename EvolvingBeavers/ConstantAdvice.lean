import EvolvingBeavers.BitMachines

/-!
# Constant advice for prefix-free Busy Beaver records

Theorem optimal_advice gives a single partial program and a constant
bound on the number of advice bits, for every index including dovetailed
runs, ties, repeated records and the empty initial segment.

See S. Aaronson, The Busy Beaver Frontier, section 5.5, page 19.
https://www.scottaaronson.com/papers/bb.pdf#page=19
-/

/-! ## Finite counting and least witnesses -/

namespace BusyBeaver.SpectrumOrbit

private def swap (x i : Fin (n+1)) : Fin (n+1) :=
  if i=0 then x else if i=x then 0 else i

private theorem invol (x i : Fin (n+1)) : swap x (swap x i) = i := by
  by_cases e : i=0
  · by_cases h : x=0 <;> simp [swap,e,h]
  · by_cases h : i=x
    · subst i
      simp [swap,e]
    · simp [swap,e,h]

private theorem swap_cancel (x i j : Fin (n+1)) (h : swap x i = swap x j) : i=j :=
  (invol x i).symm.trans ((congrArg (swap x) h).trans (invol x j))

theorem fin_bound (f : Fin m → Fin n) (h : ∀ i j, f i = f j → i=j) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => exact Fin.elim0 (f 0)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have miss (i : Fin m) : swap (f 0) (f i.succ) ≠ 0 := by
        intro eq
        have t : swap (f 0) (f 0) = 0 := by by_cases e : f 0=0 <;> simp [swap,e]
        exact Fin.succ_ne_zero i (h _ _ (swap_cancel _ _ _ (eq.trans t.symm)))
      let g (i : Fin m) : Fin n := ⟨(swap (f 0) (f i.succ)).val-1,by
        have := miss i
        omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j eq
      have val : (swap (f 0) (f i.succ)).val-1 = (swap (f 0) (f j.succ)).val-1 :=
        congrArg Fin.val eq
      apply Fin.succ_inj.mp
      apply h
      apply swap_cancel (f 0)
      have hi : (swap (f 0) (f i.succ)).val ≠ 0 := fun h => miss i (Fin.ext h)
      have hj : (swap (f 0) (f j.succ)).val ≠ 0 := fun h => miss j (Fin.ext h)
      apply Fin.ext
      omega

end BusyBeaver.SpectrumOrbit

namespace BusyBeaver.Introspective.Code

theorem tally_index {P : Nat → Prop} {p i : Nat} (h : i < tally P p) :
    ∃ t < p, P t ∧ tally P t = i := by
  induction p with
  | zero => simp [tally] at h
  | succ p ih =>
    rw [tally] at h
    by_cases small : i < tally P p
    · obtain ⟨t,ht,r⟩ := ih small
      exact ⟨t,by omega,r⟩
    · by_cases yes : P p
      · rw [flag_true yes] at h
        exact ⟨p,by omega,yes,by omega⟩
      · rw [flag_false yes] at h
        omega

theorem tally_strict {P : Nat → Prop} (hp : P p) :
    tally P p < tally P t ↔ p < t := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (tally_mono _ le) h)
  · intro h
    have a := tally_mono P (show p+1 ≤ t from h)
    rw [tally,flag_true hp] at a
    exact a

theorem pack_div (a b : Nat) (h : r < b) : (a*b+r)/b = a :=
  Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)

theorem pack_mod (a b : Nat) (h : r < b) : (a*b+r)%b = r := by
  rw [Nat.mod_eq_sub_div_mul,pack_div a b h]
  omega

theorem pack_lt (a b : Nat) (h : r < b) : a*b+r < (a+1)*b := by
  rw [Nat.succ_mul]
  omega

/-- Count by mapping the i-th source object to the rank of its target. -/
theorem tally_map_le {A B : Nat → Prop} {f : Nat → Nat} {z t : Nat}
    (into : ∀ c < z, A c → f c < t ∧ B (f c))
    (inj : ∀ c d, A c → A d → f c = f d → c = d) :
    tally A z ≤ tally B t := by
  let atRank (i : Fin (tally A z)) := (tally_index i.isLt).choose
  have at_spec (i : Fin (tally A z)) :
      atRank i < z ∧ A (atRank i) ∧ tally A (atRank i) = i.val :=
    (tally_index i.isLt).choose_spec
  have ok (i) := into (atRank i) (at_spec i).1 (at_spec i).2.1
  let g (i) : Fin (tally B t) :=
    ⟨tally B (f (atRank i)),(tally_strict (ok i).2).mpr (ok i).1⟩
  apply SpectrumOrbit.fin_bound g
  intro i j h
  have eq : tally B (f (atRank i)) = tally B (f (atRank j)) := congrArg Fin.val h
  have same : f (atRank i) = f (atRank j) := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun lt => Nat.ne_of_lt ((tally_strict (ok j).2).mpr lt) eq.symm
    · exact Nat.le_of_not_gt fun lt => Nat.ne_of_lt ((tally_strict (ok i).2).mpr lt) eq
  have id := inj _ _ (at_spec i).2.1 (at_spec j).2.1 same
  apply Fin.ext
  rw [←(at_spec i).2.2,←(at_spec j).2.2,id]

namespace JumpProcess

theorem firstWitness {P : Nat → Prop} {i} (hi : P i) :
    ∃ j, P j ∧ ∀ k < j, ¬P k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j < i, P j
    · obtain ⟨j,lt,p⟩ := h
      exact ih j lt p
    exact ⟨i,hi,fun j lt p => h ⟨j,lt,p⟩⟩

theorem restrict (h : Processes R) (sub : ∀ x y, S x y → R x y) :
    Processes S := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x y xy => hp x y (sub x y xy)⟩

end JumpProcess
end BusyBeaver.Introspective.Code

namespace BusyBeaver.PrimeRecord.Harmonic
noncomputable section
open Classical Introspective.Code
variable {a b c d e f i j k l m n t u x y z p r s q D : Nat}

def total (z : Nat) (a : Nat → Nat) : Nat := fold 0 (fun i t => t+a i) z

theorem zero (a) : total 0 a=0 := rfl
theorem succ (z a) : total (z+1) a=total z a+a z := rfl

theorem compiled {z : Env → Nat} {a : Env → Nat → Nat}
    (hz : Expr z) (ha : Expr (fun e => a (base e) (e 0))) :
    Expr (fun e => total (z e) (a e)) :=
  (Expr.const 0).recursor hz (step:=fun e i t => t+a e i) ((Expr.var 1).add ha)

variable {A B : Nat → Nat}

theorem mono (le : ∀ i, i<z → A i≤B i) : total z A≤total z B := by
  induction z with
  | zero => exact Nat.le_refl _
  | succ z ih =>
    exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (le z (by omega))

theorem eq (same : ∀ i, i<z → A i=B i) : total z A=total z B :=
  Nat.le_antisymm (mono fun i h => Nat.le_of_eq (same i h))
    (mono fun i h => Nat.le_of_eq (same i h).symm)

theorem empty (z) : total z (fun _ => 0)=0 := by
  induction z with
  | zero => rfl
  | succ z ih => rw [succ,ih]

theorem tally_eq (z) (P : Nat → Prop) : total z (fun i => flag (P i))=tally P z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [succ,tally,ih]

theorem one_le (A : Nat → Nat) (h : i<z) : A i≤total z A := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [succ]
    by_cases e : i=z
    · subst i; omega
    have := ih (by omega)
    omega

theorem add (z : Nat) (A B : Nat → Nat) :
    total z (fun i => A i+B i)=total z A+total z B := by
  induction z with
  | zero => rfl
  | succ z ih => rw [succ,ih,succ,succ]; omega

theorem left (z c : Nat) (A : Nat → Nat) :
    total z (fun i => c*A i)=c*total z A := by
  induction z with
  | zero => rw [zero,zero,Nat.mul_zero]
  | succ z ih => rw [succ,ih,succ,Nat.mul_add]

theorem right (z c : Nat) (A : Nat → Nat) :
    total z (fun i => A i*c)=total z A*c := by
  induction z with
  | zero => rw [zero,zero,Nat.zero_mul]
  | succ z ih => rw [succ,ih,succ,Nat.add_mul]

theorem exchange (z n : Nat) (A : Nat → Nat → Nat) :
    total z (fun i => total n (A i))=total n (fun j => total z (fun i => A i j)) := by
  induction z with
  | zero =>
    refine (empty n).symm.trans ?_
    apply eq
    intro i _
    rfl
  | succ z ih =>
    rw [succ,ih,←add]
    rfl

theorem charged {P : Nat → Prop} (h : ∀ t, t<z → P t → D≤A t) :
    tally P z*D≤total z A := by
  rw [←tally_eq,←right]
  apply mono
  intro t lt
  by_cases ok : P t
  · rw [flag_true ok,Nat.one_mul]
    exact h _ lt ok
  rw [flag_false ok,Nat.zero_mul]
  exact Nat.zero_le _

end
end BusyBeaver.PrimeRecord.Harmonic

/-! ## The model, the record function, and Kraft's inequality -/

/-!
A prefix-free bit-program model. Time and outputs are natural
numbers, and binary words keep their length so leading zeros matter.
The empty-input halting relation is decidable at any prescribed
time. A prefix-free language need only be enumerable for outputs.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

abbrev Language := Nat → Nat → Nat → Prop

/-- The binary word of length n and value x labels the interval
[x/2^n,(x+1)/2^n). Endpoints are compared without division. -/
def Before (n x m y : Nat) := (x+1)*2^m ≤ y*2^n

theorem apart_self : ¬Before n x n x := by
  unfold Before
  rw [Nat.succ_mul]
  have := Nat.two_pow_pos n
  omega

theorem apart_irrefl (e : n=m) (f : x=y) : ¬Before n x m y := e ▸ f ▸ apart_self

/-- Prefix-free domain and at most one output per word. -/
structure Prefix (R : Language) : Prop where
  fits : ∀ ⦃n x t⦄, R n x t → x<2^n
  free : ∀ ⦃n x t m y u⦄, R n x t → R m y u →
    (n=m ∧ x=y ∧ t=u) ∨ Before n x m y ∨ Before m y n x

theorem Prefix.unique {R : Language} (p : Prefix R) (a : R n x t) (b : R n x u) : t=u := by
  rcases p.free a b with h|h|h
  · exact h.2.2
  · exact False.elim (apart_self h)
  exact False.elim (apart_self h)

def Effective (R : Language) :=
  ∀ {n x t : Env → Nat}, Expr n → Expr x → Expr t →
    Test (fun e => R (n e) (x e) (t e))

/-- The third argument of halt is the exact time on empty input. -/
structure Clock where
  halt : Language
  prefixCode : Prefix halt
  test : Effective halt

variable {C : Clock}

def Arrived (C : Clock) (n x s : Nat) := ∃ t<s, C.halt n x t
def count (C : Clock) (n s : Nat) := tally (fun x => Arrived C n x s) (2^n)
def At (C : Clock) (n t : Nat) := ∃ k<n+1, ∃ x<2^k, C.halt k x t
def through (C : Clock) (n t : Nat) := lastHit (At C n) t

theorem arrived_test (C : Clock) : Effective (Arrived C) :=
  fun {n x _s} a b d => Test.exists_lt d (p:=fun e t => C.halt (n e) (x e) t)
    (C.test a.under b.under (Expr.var 0))

theorem count_expr (C : Clock) : Binary (count C) :=
  fun {n s} a d => ((Expr.const 2).pow a).count
    (p:=fun e x => Arrived C (n e) x (s e)) (arrived_test C a.under (Expr.var 0) d.under)

theorem at_test (C : Clock) : Testable (At C) :=
  fun {_n t} a b => Test.exists_lt a.succ
    (p:=fun e k => ∃ x<2^k, C.halt k x (t e))
    (Test.exists_lt ((Expr.const 2).pow (Expr.var 0))
      (p:=fun e x => C.halt (e 0) x (t (base e)))
      (C.test (Expr.var 0).under (Expr.var 0) b.under.under))

theorem through_expr (C : Clock) : Binary (through C) :=
  fun {n _t} a b => b.last (p:=fun e => At C (n e))
    (at_test C a.under (Expr.var 0).succ)

theorem count_mono (C : Clock) (n) (le : s≤t) : count C n s≤count C n t := by
  apply tally_map_le (f:=id)
  · rintro x lt ⟨r,hr,ok⟩
    exact ⟨lt,r,by omega,ok⟩
  exact fun _ _ _ _ e => e

theorem single_step (C : Clock) (n s) :
    count C n s<count C n (s+1) ↔ ∃ x, C.halt n x s := by
  constructor
  · intro lt
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_gt lt
    apply tally_map_le (f:=id)
    · rintro x small ⟨t,ht,hit⟩
      have : t≠s := by rintro rfl; exact no ⟨x,hit⟩
      exact ⟨small,t,by omega,hit⟩
    exact fun _ _ _ _ e => e
  rintro ⟨x,hit⟩
  have low := C.prefixCode.fits hit
  have new : Arrived C n x (s+1) := ⟨_,Nat.lt_succ_self _,hit⟩
  have old : ¬Arrived C n x s := by
    rintro ⟨t,lt,h⟩
    exact Nat.ne_of_lt lt (C.prefixCode.unique h hit)
  have some (z) : tally (fun y => Arrived C n y s) z ≤
      tally (fun y => Arrived C n y (s+1)) z :=
    tally_map_le (f:=id) (fun _ l h => by
      obtain ⟨t,lt,r⟩ := h
      exact ⟨l,t,by omega,r⟩) (fun _ _ _ _ e => e)
  suffices ∀ z, x<z → tally (fun y => Arrived C n y s) z <
      tally (fun y => Arrived C n y (s+1)) z from this _ low
  intro z
  induction z with
  | zero => omega
  | succ z ih =>
    intro lt
    simp only [tally]
    by_cases same : z=x
    · subst z
      rw [flag_false old,flag_true new]
      have := some x
      omega
    have := ih (by omega)
    by_cases ok : Arrived C n z s
    · obtain ⟨t,lt,h⟩ := ok
      rw [flag_true (show Arrived C n z s from ⟨t,lt,h⟩),
        flag_true (show Arrived C n z (s+1) from ⟨t,by omega,h⟩)]
      omega
    rw [flag_false ok]; omega

end
end BusyBeaver.PrefixClock

/-!
The maximum for programs of length at most n exists. In
particular the definition works even before any program halts.
The decoder will not be given n as an input.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

variable {C : Clock}

theorem biggest {P : Nat → Prop} (n : Nat) :
    lastHit P n≤n ∧ (lastHit P n=0 ∨ P (lastHit P n)) ∧
      ∀ i, i≤n → P i → i≤lastHit P n := by
  induction n with
  | zero =>
    rw [lastHit]
    exact ⟨Nat.le_refl _,.inl rfl,fun _ le _ => le⟩
  | succ n ih =>
    rw [lastHit]
    by_cases yes : P (n+1)
    · rw [flag_true yes,if_neg (by decide : ¬1=0)]
      exact ⟨Nat.le_refl _,.inr yes,fun _ le _ => le⟩
    rw [flag_false yes,if_pos rfl]
    refine ⟨Nat.le.step ih.1,ih.2.1,?_⟩
    intro i le ok
    have ne : i≠n+1 := fun e => yes (e ▸ ok)
    exact ih.2.2 i (by omega) ok

private def runTime (C : Clock) (k w : Nat) :=
  if h : ∃ t, C.halt k w t then Classical.choose h else 0

private def endTime (C : Clock) (n : Nat) :=
  total (n+1) (fun k => total (2^k) (runTime C k))

private theorem ends (a : At C n t) : t ≤ endTime C n := by
  obtain ⟨k,small,w,low,h⟩ := a
  apply Nat.le_trans _ (one_le _ small)
  apply Nat.le_trans _ (one_le _ low)
  rw [runTime,dif_pos (show ∃ x, C.halt k w x from ⟨t,h⟩)]
  exact Nat.le_of_eq (C.prefixCode.unique h (Classical.choose_spec _))

def record (C : Clock) (n : Nat) := through C n (endTime C n)

theorem record_spec (C : Clock) (n : Nat) :
    (record C n=0 ∨ At C n (record C n)) ∧ (∀ t, At C n t → t≤record C n) :=
  ⟨(biggest (P:=At C n) (endTime C n)).2.1,fun t h =>
    (biggest _).2.2 t (ends h) h⟩

theorem by_record (h : C.halt k w t) (le : k≤n) : t≤record C n :=
  (record_spec C n).2 t ⟨k,Nat.lt_succ_of_le le,w,C.prefixCode.fits h,h⟩

theorem record_mono (C : Clock) (le : m≤n) : record C m≤record C n := by
  rcases (record_spec C m).1 with z|⟨k,lt,w,_,h⟩
  · omega
  exact by_record h (by omega)

theorem close (le : record C n≤t) : through C n t=record C n := by
  have a := biggest (P:=At C n) t
  apply Nat.le_antisymm
  · rcases a.2.1 with z|ok
    · unfold through; omega
    exact (record_spec C n).2 _ ok
  rcases (record_spec C n).1 with z|hit
  · omega
  exact a.2.2 _ le hit

theorem within (C : Clock) (n t) : through C n t≤record C n := by
  rcases Nat.le_total (record C n) t with le|lt
  · exact Nat.le_of_eq (close le)
  exact Nat.le_trans (biggest _).1 lt

theorem next_seen (lt : record C n<record C (n+1)) :
    ∃ x, C.halt (n+1) x (record C (n+1)) := by
  rcases (record_spec C (n+1)).1 with z|⟨k,small,x,_,yes⟩
  · omega
  have high : ¬k≤n := fun le => Nat.not_le_of_gt lt (by_record yes le)
  rw [show k=n+1 by omega] at yes
  exact ⟨x,yes⟩

theorem early_count (le : record C n≤t) (hi : t≤s) (size : k≤n) :
    count C k (s+1)=count C k (t+1) := by
  apply Nat.le_antisymm _ (count_mono _ _ (by omega))
  apply tally_map_le (f:=id)
  · rintro x small ⟨z,_,hit⟩
    exact ⟨small,z, Nat.lt_succ_of_le (Nat.le_trans (by_record hit size) le),hit⟩
  exact fun _ _ _ _ e => e

end
end BusyBeaver.PrefixClock

/-!
The finite Kraft bound, in integer units of 2^(-N). Padding a
word of length n to length N gives 2^(N-n) words. Halting words
of different lengths have disjoint sets of extensions.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

variable {C : Clock}

theorem uniform (m a) : total m (fun _ => a)=m*a := by
  induction m with
  | zero => rw [zero,Nat.zero_mul]
  | succ m ih => rw [succ,ih,Nat.succ_mul]

theorem expand (P : Nat → Prop) (d n : Nat) :
    tally (fun z => P (z/d)) (n*d)=tally P n*d := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have piece (r) (le : r≤d) :
        tally (fun z => P (z/d)) (n*d+r)=tally P n*d+flag (P n)*r := by
      induction r with
      | zero => simpa using ih
      | succ r jr =>
        rw [←Nat.add_assoc,tally,pack_div _ _ le,jr (by omega),Nat.mul_succ,Nat.add_assoc]
    rw [Nat.succ_mul,piece _ (Nat.le_refl _),tally,Nat.add_mul]

theorem before_scale (hn : n≤N) (hm : m≤N) (h : Before n x m y) :
    (x+1)*2^(N-n) ≤ y*2^(N-m) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos m))
  calc
    _ = (x+1)*(2^(N-n)*2^n)*2^m := by ac_rfl
    _ = (x+1)*2^m*2^N := by rw [Nat.pow_sub_mul_pow _ hn]; ac_rfl
    _ ≤ y*2^n*2^N := Nat.mul_le_mul_right _ h
    _ = y*(2^(N-m)*2^m)*2^n := by rw [Nat.pow_sub_mul_pow _ hm]; ac_rfl
    _ = _ := by ac_rfl

theorem same_slot (hn : n≤N) (hm : m≤N) (z : Nat) :
    ¬Before n (z/2^(N-n)) m (z/2^(N-m)) := by
  intro bad
  have lt : z < (z/2^(N-n)+1)*2^(N-n) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
  exact Nat.not_lt_of_ge (Nat.le_trans (before_scale hn hm bad) (Nat.div_mul_le_self _ _)) lt

theorem single {P : Nat → Prop} (h : ∀ i, i<n → P i → ∀ j, j<n → P j → i=j) :
    tally P n≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tally]
    by_cases yes : P n
    · have e : tally P n=0 := by
        apply Nat.eq_zero_of_not_pos
        intro gt
        obtain ⟨i,lt,ok⟩ := tally_pos.mp gt
        exact Nat.ne_of_lt lt (h i (by omega) ok n (by omega) yes)
      rw [flag_true yes,e]; exact Nat.le_refl _
    rw [flag_false yes,Nat.add_zero]
    exact ih (fun i li pi j lj pj => h i (by omega) pi j (by omega) pj)

theorem kraft (C : Clock) (N s : Nat) :
    total (N+1) (fun n => count C n s*2^(N-n)) ≤ 2^N := by
  let B := fun n z => Arrived C n (z/2^(N-n)) s
  have col (n) (lt : n<N+1) :
      count C n s*2^(N-n) = total (2^N) (fun z => flag (B n z)) := by
    unfold count
    rw [←expand,Nat.mul_comm (2^n),Nat.pow_sub_mul_pow 2 (by omega : n≤N),tally_eq]
  rw [eq col,exchange]
  have rhs : total (2^N) (fun _ => 1)=2^N := by rw [uniform,Nat.mul_one]
  apply Nat.le_trans _ (Nat.le_of_eq rhs)
  apply mono
  intro z _
  rw [tally_eq]
  apply single
  rintro i hi ⟨t,_,a⟩ j hj ⟨u,_,b⟩
  rcases C.prefixCode.free a b with e|f|g
  · exact e.1
  · exact False.elim (same_slot (by omega : i≤N) (by omega : j≤N) z f)
  exact False.elim (same_slot (by omega : j≤N) (by omega : i≤N) z g)

end
end BusyBeaver.PrefixClock

/-! ## Event times and an explicit prefix-free code for complete batches -/

/-!
Group programs of the same length by halting time. A batch of
2^(2q) programs pays for a request 2q bits shorter. All programs
halting at the same time are counted together. Event (n,t) is
processed on diagonal n+t, in increasing order of n.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

def block (q : Nat) := 2^(2*q)
def groups (C : Clock) (q n t : Nat) := count C n t / block q
def date (s i j : Nat) := s-j + flag (j<i)

def row (C : Clock) (q s i j : Nat) :=
  groups C q j (date s i j) * block q * 2^(s-j)

def balance (C : Clock) (q s i : Nat) := total (s+1) (row C q s i)

def order (s i t j : Nat) := s<t ∨ (s=t ∧ i≤j)

def Request (C : Clock) (q n t : Nat) :=
  2*q≤n ∧ groups C q n t < groups C q n (t+1)

variable {C : Clock}

theorem scaled_count (C : Clock) (q n : Nat) (le : s≤t) :
    groups C q n s ≤ groups C q n t :=
  (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) (count_mono _ _ le))

theorem zero_count (C : Clock) (n : Nat) : count C n 0=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨_,_,_,lo,_⟩ := tally_pos.mp pos
  omega

theorem bounded (C : Clock) (q s i : Nat) : balance C q s i≤2^s := by
  apply Nat.le_trans _ (kraft C s (s+1))
  apply mono
  intro j _
  unfold row groups date
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.div_mul_le_self _ _)
  apply count_mono
  by_cases lt : j<i
  · rw [flag_true lt]; omega
  rw [flag_false lt]; omega

theorem date_order (h : order s i t j) (k : Nat) (lt : k<s+1) :
    date s i k ≤ date t j k := by
  unfold date
  by_cases a : k<i
  · rw [flag_true a]
    rcases h with le|⟨rfl,le⟩
    · omega
    rw [flag_true (show k<j by omega)]; exact Nat.le_refl _
  rw [flag_false a]
  unfold order at h; omega

theorem nonneg_tail {A : Nat → Nat} (le : i≤j) : total i A ≤ total j A := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact Nat.le_refl _
    rw [succ]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem rising (C : Clock) (q : Nat) (h : order s i t j) :
    balance C q s i * 2^t ≤ balance C q t j * 2^s := by
  have st : s≤t := by unfold order at h; omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (nonneg_tail
    (A:=row C q t j) (Nat.succ_le_succ st)))
  unfold balance
  rw [←right,←right]
  apply mono
  intro k lt
  unfold row
  rw [Nat.mul_assoc _ (2^(s-k)),Nat.mul_assoc _ (2^(t-k)),
    ←Nat.pow_add,←Nat.pow_add,show s-k+t=t-k+s by omega]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (scaled_count _ _ _ (date_order h k lt)))

theorem strict_step {A B : Nat → Nat} (lt : i<n)
    (h : ∀ k, k<n → A k≤B k) (gap : A i+d≤B i) :
    total n A+d ≤ total n B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [succ,succ]
    by_cases same : i=n
    · subst i
      rw [Nat.add_assoc]
      exact Nat.add_le_add (mono (fun k hk => h k (by omega))) gap
    rw [Nat.add_right_comm]
    exact Nat.add_le_add (ih (by omega) (fun k hk => h k (by omega))) (h n (by omega))

theorem pays (ok : Request C q n t) :
    balance C q (n+t) n + 2^((n+t)-(n-2*q)) ≤ balance C q (n+t) (n+1) := by
  unfold balance
  apply strict_step (i:=n) (by omega)
  · intro k hk
    unfold row
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (scaled_count _ _ _
      (date_order (.inr ⟨rfl,Nat.le_succ _⟩) _ hk)))
  rcases ok with ⟨small,up⟩
  unfold row date
  rw [flag_true (Nat.lt_succ_self _),flag_false (Nat.lt_irrefl _),
    Nat.add_zero,show n+t-n=t by omega,show n+t-(n-2*q)=2*q+t by omega,Nat.pow_add]
  have e := Nat.mul_le_mul_right (2^t)
    (Nat.mul_le_mul_right (block q) (Nat.succ_le_of_lt up))
  rw [Nat.succ_mul,Nat.add_mul] at e
  exact e

end
end BusyBeaver.PrefixClock

/-!
Obtain an online prefix code with just one bit of rounding loss.
Requests consume disjoint intervals of a unit resource. A binary
cylinder of half the requested size always fits inside the interval.
The unary tag on a separate field identifies the batch parameter.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

/-- Round up at one extra bit of precision. -/
def mark (s l a : Nat) := (a*2^(l+1)+2^s-1)/2^s

structure Inside (s l a b y : Nat) : Prop where
  start : a*2^l ≤ y*2^s
  stop : (y+1)*2^s ≤ b*2^l

theorem mark_inside (le : l≤s) (room : a+2^(s-l)≤b) :
    Inside s (l+1) a b (mark s l a) := by
  have pos := Nat.two_pow_pos s
  have gap : a*2^(l+1)+2^s*2 ≤ b*2^(l+1) := by
    have h := Nat.mul_le_mul_right (2^(l+1)) room
    rw [Nat.add_mul,←Nat.pow_add,show s-l+(l+1)=s+1 by omega,Nat.pow_succ 2 s] at h
    exact h
  unfold mark
  constructor
  · have div := Nat.div_add_mod (a*2^(l+1)+2^s-1) (2^s)
    have rest := Nat.mod_lt (a*2^(l+1)+2^s-1) pos
    rw [Nat.mul_comm (2^s)] at div
    omega
  rw [Nat.succ_mul]
  have low := Nat.div_mul_le_self (a*2^(l+1)+2^s-1) (2^s)
  omega

theorem Inside.fits (h : Inside s l a b x) (bound : b≤2^s) : x<2^l := by
  have le := Nat.le_trans h.stop (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_comm (2^s)] at le
  exact Nat.le_of_mul_le_mul_right le (Nat.two_pow_pos _)

theorem Inside.before (left : Inside s l a b x) (right : Inside t m c d y)
    (le : b*2^t≤c*2^s) : Before l x m y := by
  unfold Before
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.two_pow_pos s) (Nat.two_pow_pos t))
  calc
    _ = ((x+1)*2^s)*(2^t*2^m) := by ac_rfl
    _ ≤ (b*2^l)*(2^t*2^m) := Nat.mul_le_mul_right _ left.stop
    _ = (b*2^t)*(2^m*2^l) := by ac_rfl
    _ ≤ (c*2^s)*(2^m*2^l) := Nat.mul_le_mul_right _ le
    _ = (c*2^m)*(2^l*2^s) := by ac_rfl
    _ ≤ (y*2^t)*(2^l*2^s) := Nat.mul_le_mul_right _ right.start
    _ = _ := by ac_rfl

def tag (l x : Nat) := 2^l+x
def span (q l : Nat) := l+(q+1)

theorem tag_fits (q : Nat) (small : x<2^l) : tag l x<2^(span q l) := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide)
    (by unfold span; omega : l+1≤span q l))
  rw [Nat.pow_succ]
  unfold tag
  omega

theorem tagged (q : Nat) (h : Before l x m y) :
    Before (span q l) (tag l x) (span q m) (tag m y) := by
  unfold tag Before span
  rw [Nat.pow_add 2 m (q+1),Nat.pow_add 2 l (q+1),Nat.add_assoc,←Nat.mul_assoc,←Nat.mul_assoc,
    Nat.add_mul (2^l),Nat.add_mul (2^m),Nat.mul_comm (2^l) (2^m)]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)

theorem different (lt : r<q) (small : x<2^l) (m y : Nat) :
    Before (span q l) (tag l x) (span r m) (tag m y) := by
  unfold Before
  have a : tag l x + 1 ≤ 2^(l+1) := by rw [Nat.pow_succ]; unfold tag; omega
  have b : 2^m≤tag m y := Nat.le_add_right _ _
  apply Nat.le_trans (Nat.mul_le_mul_right _ a)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ b)
  rw [←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold span; omega)

end
end BusyBeaver.PrefixClock

/-!
The entire family of shortened descriptions is a single
enumerable prefix-free language. Its compiler overhead is fixed
before the batch parameter is selected.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

def payload (C : Clock) (q n t : Nat) :=
  mark (n+t) (n-2*q) (balance C q (n+t) n)
def fieldSize (q n : Nat) := n-2*q+1
def word (C : Clock) (q n t : Nat) := tag (fieldSize q n) (payload C q n t)
def width (q n : Nat) := span q (fieldSize q n)

def offer (C : Clock) : Language := fun l x t =>
  ∃ q n, Request C q n t ∧ width q n=l ∧ word C q n t=x

variable {C : Clock}

theorem requested (h : Request C q n t) :
    offer C (width q n) (word C q n t) t :=
  ⟨q,n,h,rfl,rfl⟩

theorem request_inside (h : Request C q n t) :
    Inside (n+t) (fieldSize q n) (balance C q (n+t) n)
      (balance C q (n+t) (n+1)) (payload C q n t) :=
  mark_inside (by omega) (pays h)

theorem payload_fits (h : Request C q n t) : payload C q n t < 2^(fieldSize q n) :=
  (request_inside h).fits (bounded _ _ _ _)

theorem fixed_tag (a : Request C q n t) (b : Request C q m s)
    (early : order (n+t) (n+1) (m+s) m) :
    Before (width q n) (word C q n t) (width q m) (word C q m s) :=
  tagged q ((request_inside a).before (request_inside b) (rising _ _ early))

theorem offer_prefix (C : Clock) : Prefix (offer C) := by
  constructor
  · rintro _ _ _ ⟨q,n,hit,rfl,rfl⟩
    exact tag_fits _ (payload_fits hit)
  rintro _ _ t _ _ s ⟨q,n,a,rfl,rfl⟩ ⟨r,m,b,rfl,rfl⟩
  rcases Nat.lt_trichotomy r q with lt|rfl|lt
  · exact .inr (.inl (different lt (payload_fits a) _ _))
  · by_cases fst : order (n+t) (n+1) (m+s) m
    · exact .inr (.inl (fixed_tag a b fst))
    by_cases snd : order (m+s) (m+1) (n+t) n
    · exact .inr (.inr (fixed_tag b a snd))
    unfold order at fst snd
    obtain rfl : n=m := by omega
    obtain rfl : t=s := by omega
    exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr (.inr (different lt (payload_fits b) _ _))

theorem width_eq (h : 2*q≤n) : width q n + q=n+2 := by
  unfold width fieldSize span
  omega

theorem block_expr : Unary block := fun q =>
  (Expr.const 2).pow ((Expr.const 2).mul q)

theorem groups_expr (C : Clock) : Ternary (groups C) :=
  fun q n t => (count_expr C n t).div (block_expr q)

theorem date_expr : Ternary date := fun s i j => (s.sub j).add (Test.lt j i)

theorem balance_expr (C : Clock) : Ternary (balance C) := by
  intro q s i a b c
  exact compiled (a:=fun e => row C (q e) (s e) (i e)) b.succ
    (((groups_expr C a.under (Expr.var 0) (date_expr b.under c.under (Expr.var 0))).mul
      (block_expr a.under)).mul ((Expr.const 2).pow (b.under.sub (Expr.var 0))))

theorem mark_expr : Ternary mark := fun s l a =>
  (((a.mul ((Expr.const 2).pow l.succ)).add ((Expr.const 2).pow s)).pred).div
    ((Expr.const 2).pow s)

theorem word_expr (C : Clock) : Ternary (word C) := by
  intro q n t a b c
  have l := b.sub ((Expr.const 2).mul a)
  exact ((Expr.const 2).pow l.succ).add
    (mark_expr (b.add c) l (balance_expr C a (b.add c) b))

theorem width_expr : Binary width := fun q n =>
  ((n.sub ((Expr.const 2).mul q)).succ).add q.succ

theorem offer_enumerable (C : Clock) : Enumerable (offer C) := by
  refine ⟨fun l x t b => Request C (fst b) (snd b) t ∧
    width (fst b) (snd b)=l ∧ word C (fst b) (snd b) t=x,?_,?_⟩
  · intro l x t b a d h r
    have q := expr_fst r
    have n := expr_snd r
    exact (((Test.le ((Expr.const 2).mul q) n).both
      (Test.lt (groups_expr C q n h) (groups_expr C q n h.succ))).both
        ((Test.eq (width_expr q n) a).both (Test.eq (word_expr C q n h) d)))
  intro l x t
  constructor
  · rintro ⟨q,n,h⟩
    exact ⟨pair q n,by simpa only [fst_pair,snd_pair] using h⟩
  rintro ⟨b,h⟩
  exact ⟨_,_,h⟩

end
end BusyBeaver.PrefixClock

/-! ## Late halts, locating the index and the constant-advice theorem -/

/-!
Domination by an optimal prefix clock bounds the number of late
programs. The clock supplying the old record may be different from
the language whose programs are being counted.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

/-- A prefix language with an additive compiler constant for
arbitrary enumerable prefix descriptions. Here the output of the
compiler is measured by its length, e.g. the number of bits printed.
At most one bit can be printed per step. -/
structure Optimal (C : Clock) (output : Language) : Prop where
  valid : Prefix output
  printable : ∀ ⦃n w x⦄, output n w x → ∃ t, C.halt n w t ∧ x≤t
  compiler : ∀ P : Language, Prefix P → Enumerable P →
    ∃ c, ∀ ⦃n w x⦄, P n w x → ∃ k, k≤n+c ∧ ∃ v, output k v x

/-- The only universality assumption used in the argument.
It is inherited from optimal prefix-free printing by using unary
outputs of the requested lengths. -/
def Universal (C : Clock) :=
  ∀ P : Language, Prefix P → Enumerable P →
    ∃ c, ∀ ⦃n w x⦄, P n w x → x≤record C (n+c)

variable {C D : Clock} {O : Language}

theorem Optimal.universal (u : Optimal C O) : Universal C := by
  intro P pref test
  obtain ⟨c,go⟩ := u.compiler P pref test
  refine ⟨c,?_⟩
  intro n w x hit
  obtain ⟨k,le,v,out⟩ := go hit
  obtain ⟨t,halt,hi⟩ := u.printable out
  exact Nat.le_trans hi (by_record halt le)

theorem small_count (D : Clock) (n s : Nat) : count D n s≤2^n := by
  have bound (z) (P : Nat → Prop) : tally P z≤z := by
    induction z with
    | zero => exact Nat.le_refl _
    | succ z ih =>
      rw [tally]
      by_cases h : P z
      · rw [flag_true h]
        omega
      rw [flag_false h]
      omega
  exact bound _ _

/-- A completed batch would supply a short program running at
least until the time that completed it. -/
theorem stabilized {c : Nat}
    (charged : ∀ ⦃l w x⦄, offer D l w x → x ≤ record C (l+c))
    (fit : 2*q≤n) (low : width q n+c ≤ m)
    (high : record C m < s) (le : s≤t) :
    groups D q n t = groups D q n s := by
  induction t with
  | zero => rw [show s=0 by omega]
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le le with same|lt
    · rw [same]
    have st := Nat.le_of_lt_succ lt
    rw [←ih st]
    apply Nat.le_antisymm _ (scaled_count _ _ _ (Nat.le_succ _))
    apply Nat.le_of_not_gt
    intro inc
    have h := charged (requested (show Request D q n t from ⟨fit,inc⟩))
    exact Nat.not_lt_of_ge (Nat.le_trans h (record_mono C low))
      (Nat.lt_of_lt_of_le high st)

theorem diff_small (pos : 0<b) (same : x/b=y/b) : x<y+b := by
  have lo := Nat.div_add_mod x b
  have hi := Nat.div_add_mod y b
  rw [same] at lo
  have := Nat.mod_lt x pos
  omega

theorem late (u : Universal C) (D : Clock) :
    ∃ c, ∀ m n t,
      count D n t < count D n (record C m+1) + block (c+(n-m)) := by
  obtain ⟨c,charged⟩ := u (offer D) (offer_prefix D) (offer_enumerable D)
  refine ⟨c+2,?_⟩
  intro m n t
  let q := c+2+(n-m)
  have pos : 0<block q := Nat.two_pow_pos _
  by_cases lt : t<record C m+1
  · have := count_mono D n (Nat.le_of_lt lt)
    unfold q at pos
    omega
  by_cases fit : 2*q≤n
  · have eq := width_eq fit
    have cheap : width q n+c≤m := by unfold q at *; omega
    exact diff_small pos (stabilized charged fit cheap (Nat.lt_succ_self _) (by omega))
  have high : 2^n<block q := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
  exact Nat.lt_of_le_of_lt (small_count D n t) (Nat.lt_of_lt_of_le high (Nat.le_add_left _ _))

/-- A constant bound on the number of length n+1 programs that
eventually halt but have not yet halted by the previous record. -/
theorem late_one (u : Universal C) (D : Clock) :
    ∃ B, ∀ n t, count D (n+1) t < count D (n+1) (record C n+1) + B := by
  obtain ⟨c,go⟩ := late u D
  exact ⟨block (c+1),fun n t => by simpa only [Nat.add_sub_cancel_left] using go n (n+1) t⟩

end
end BusyBeaver.PrefixClock

/-!
The value itself locates the bit budget within a fixed additive
constant. No injectivity of the record sequence is required.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

variable {C : Clock}

def one : Language := fun n x t => n=0 ∧ x=0 ∧ t=1

theorem one_prefix : Prefix one := by
  constructor
  · rintro n x t ⟨rfl,rfl,rfl⟩; exact Nat.zero_lt_one
  rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  exact .inl ⟨rfl,rfl,rfl⟩

theorem one_enumerable : Enumerable one :=
  .of_test (fun n x t => (Test.eq n (Expr.const 0)).both
    ((Test.eq x (Expr.const 0)).both (Test.eq t (Expr.const 1))))

def longer (C : Clock) : Language := fun n x t => ∃ y, C.halt n x y ∧ y+1=t

theorem longer_prefix (C : Clock) : Prefix (longer C) := by
  constructor
  · rintro _ _ _ ⟨_,h,_⟩; exact C.prefixCode.fits h
  rintro _ _ _ _ _ _ ⟨_,h,rfl⟩ ⟨_,i,rfl⟩
  rcases C.prefixCode.free h i with ⟨rfl,rfl,rfl⟩|e|e
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl e)
  exact .inr (.inr e)

theorem longer_enumerable (C : Clock) : Enumerable (longer C) :=
  ⟨fun n x t y => C.halt n x y ∧ y+1=t,
    fun n x t y => (C.test n x y).both (Test.eq y.succ t),fun _ _ _ => Iff.rfl⟩

def Stride (C : Clock) (g : Nat) := ∀ n, record C n<record C (n+g)

theorem Universal.stride (univ : Universal C) : ∃ g, Stride C g := by
  obtain ⟨d,positive⟩ := univ one one_prefix one_enumerable
  obtain ⟨c,larger⟩ := univ (longer C) (longer_prefix C) (longer_enumerable C)
  refine ⟨c+d,?_⟩
  intro n
  rcases (record_spec C n).1 with z|⟨k,le,x,_,halt⟩
  · rw [z]
    exact Nat.le_trans (positive (show one 0 0 1 from ⟨rfl,rfl,rfl⟩))
      (record_mono C (by omega))
  exact Nat.le_trans (larger (show longer C k x (record C n+1) from ⟨_,halt,rfl⟩))
    (record_mono C (by omega))

theorem Stride.low (stride : Stride C g) (k : Nat) : k≤record C (k*g) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt ih (stride (k*g))

theorem Stride.limit (stride : Stride C g) (n : Nat) : n<(record C n+1)*g := by
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.lt_irrefl _ (Nat.le_trans (stride.low _) (record_mono C bad))

def locate (C : Clock) (g p : Nat) :=
  tally (fun k => through C k p < p) ((p+1)*g)

theorem locate_expr (C : Clock) (g : Nat) : Unary (locate C g) :=
  fun {p} a => (a.succ.mul (Expr.const g)).count
    (p:=fun e k => through C k (p e)<p e)
    (Test.lt (through_expr C (Expr.var 0) a.under) a.under)

theorem Stride.index (stride : Stride C g) (n : Nat) :
    locate C g (record C n) ≤ n ∧ n<locate C g (record C n)+g := by
  let p := record C n
  let P := fun k => through C k p<p
  have stop (k) (le : n≤k) : ¬P k := by
    intro bad
    have le' : p≤through C k p := by
      rcases (record_spec C n).1 with z|⟨i,small,x,fit,ok⟩
      · unfold p; omega
      exact (biggest p).2.2 p (Nat.le_refl _) ⟨i,by omega,x,fit,ok⟩
    exact Nat.not_le_of_gt bad le'
  have start (k) (le : k+g≤n) : P k :=
    Nat.lt_of_le_of_lt (within C k p)
      (Nat.lt_of_lt_of_le (stride k) (record_mono C le))
  have height (l) : tally P l≤l := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      rw [tally]
      by_cases b : P l
      · rw [flag_true b]; omega
      rw [flag_false b]; omega
  have h (l) : tally P l≤n ∧ min (n+1-g) l≤tally P l := by
    induction l with
    | zero => simp [tally]
    | succ l ih =>
      rw [tally]
      by_cases good : P l
      · have : l<n := Nat.lt_of_not_ge fun le => stop l le good
        have lim : tally P l≤l := height l
        rw [flag_true good]; omega
      have : ¬l+g≤n := fun le => good (start l le)
      rw [flag_false good]; omega
  have good := h ((p+1)*g)
  have lim : n<(p+1)*g := stride.limit n
  change tally P ((p+1)*g)≤n ∧ n<tally P ((p+1)*g)+g
  omega

end
end BusyBeaver.PrefixClock

/-!
One fixed executable partial decoder takes the previous record
and a bounded integer. No index is supplied. It searches for the
first deadline sufficient for the advised number of additional halts.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

variable {C : Clock} {O : Language}

/-- Advice consists of an offset inside the current plateau and
the number of still missing halts at the next length. -/
def budget (C : Clock) (g x : Nat) := locate C g (fst x) + fst (snd x) + 1

def Ready (C : Clock) (g x t : Nat) := fst x≤t ∧
  count C (budget C g x) (fst x+1) + snd (snd x) ≤ count C (budget C g x) (t+1)

def Response (C : Clock) (g x y : Nat) :=
  Ready C g x y ∧ ∀ t, t<y → ¬Ready C g x t

theorem budget_expr (C : Clock) (g : Nat) : Unary (budget C g) :=
  fun x => ((locate_expr C g (expr_fst x)).add (expr_fst (expr_snd x))).succ

theorem ready_test (C : Clock) (g : Nat) : Testable (Ready C g) := by
  intro _ _ x t
  have n := budget_expr C g x
  exact (Test.le (expr_fst x) t).both
    (Test.le ((count_expr C n (expr_fst x).succ).add (expr_snd (expr_snd x)))
      (count_expr C n t.succ))

theorem decoder (C : Clock) (g : Nat) : Processes (Response C g) := by
  have direct : Computes id := computes_of_expr (fun x => x)
  have search := Processes.after_least direct (ready_test C g)
  exact JumpProcess.restrict search (fun _ y h => ⟨y,h.1,h.2,rfl⟩)

def later (C : Clock) (n : Nat) :=
  count C (n+1) (record C (n+1)+1) - count C (n+1) (record C n+1)

def hint (C : Clock) (g n : Nat) :=
  pair (n-locate C g (record C n)) (later C n)

theorem predict (step : Stride C g) (n : Nat) :
    Response C g (pair (record C n) (hint C g n)) (record C (n+1)) := by
  have le := record_mono C (Nat.le_succ n)
  have b : budget C g (pair (record C n) (hint C g n))=n+1 := by
    simp only [budget,hint,fst_pair,snd_pair,Nat.add_sub_of_le (step.index n).1]
  have sum : count C (n+1) (record C n+1) + later C n =
      count C (n+1) (record C (n+1)+1) :=
    Nat.add_sub_of_le (count_mono _ _ (Nat.succ_le_succ le))
  have adv : snd (snd (pair (record C n) (hint C g n)))=later C n := by
    simp only [hint,snd_pair]
  unfold Response Ready
  simp only [b,adv,fst_pair,sum]
  refine ⟨⟨le,Nat.le_refl _⟩,?_⟩
  rintro t lt ⟨higher,found⟩
  have hit := next_seen (Nat.lt_of_le_of_lt higher lt)
  have end_lt := (single_step C (n+1) (record C (n+1))).mpr hit
  exact Nat.not_le_of_gt end_lt (Nat.le_trans found (count_mono _ _ lt))

variable {B : Nat}

theorem pair_bound (ha : a<g) (hb : b<B) : pair a b < pair g B := by
  have h := Nat.mul_le_mul (show a+b≤g+B by omega) (show a+b≤g+B by omega)
  unfold pair
  omega

theorem hint_cost (step : Stride C g) (u : Universal C) :
    ∃ K, ∀ n, hint C g n < 2^K := by
  obtain ⟨B,small⟩ := late_one u C
  refine ⟨(pair g B).log2+1,?_⟩
  intro n
  have high := small n (record C (n+1)+1)
  have inc : count C (n+1) (record C n+1) ≤ count C (n+1) (record C (n+1)+1) := count_mono C (n+1) (Nat.succ_le_succ (record_mono C (Nat.le_succ n)))
  have start := step.index n
  apply Nat.lt_trans _ Nat.lt_log2_self
  apply pair_bound
  · omega
  unfold later
  omega

/-- Constant advice for every transition of a universal prefix clock.
The value of n is recovered to a bounded ambiguity from the previous
record and that ambiguity is included in the advice. -/
theorem constant_advice (u : Universal C) :
    ∃ (K : Nat) (D : Nat → Nat → Prop), Processes D ∧
      ∀ n, ∃ a<2^K, D (pair (record C n) a) (record C (n+1)) := by
  obtain ⟨g,hg⟩ := u.stride
  obtain ⟨K,fit⟩ := hint_cost hg u
  exact ⟨K,Response C g,decoder C g,fun n => ⟨_,fit n,predict hg n⟩⟩

theorem optimal_advice (u : Optimal C O) :
    ∃ (K : Nat) (D : Nat → Nat → Prop), Processes D ∧
      ∀ n, ∃ a<2^K, D (pair (record C n) a) (record C (n+1)) :=
  constant_advice u.universal

end
end BusyBeaver.PrefixClock

#print axioms BusyBeaver.PrefixClock.late_one

#print axioms BusyBeaver.PrefixClock.constant_advice

#print axioms BusyBeaver.PrefixClock.optimal_advice
