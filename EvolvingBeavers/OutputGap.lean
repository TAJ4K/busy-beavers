import EvolvingBeavers.Schedule

/-!
# Runtime and maximum output can have different advice costs

For the largest integer printed, constant advice suffices if the
index is given. Without the index, even predicting an upper bound
can require at least floor(log₂ n) minus two bits.
See Output.paired_separation, Output.known and Output.hard_output.
-/

/-! ## A descending sequence of prediction challenges -/

/-!
In an optimal output machine the size of the largest number printed can conceal the budget. A block of rows tests possible upper bounds from a common input.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def Forecast (U : Conditional) (A : Nat→Nat→Nat→Nat→Prop) :=
  IndexedTest A ∧ ∀ x y b, K U x y≤b ↔ ∃ r, A x y b r

theorem evaluator (u : Best U) : ∃ A, Forecast U A := by
  obtain ⟨W,test,iff⟩ := u.runs
  refine ⟨fun x y b r => fst r≤b ∧ W (fst r) (fst (snd r)) (pair x y) (snd (snd r)),?_,?_⟩
  · intro _ _ _ _ x y b r
    exact (Test.le (expr_fst r) b).both (test (expr_fst r) (expr_fst (expr_snd r))
      (expr_pair x y) (expr_snd (expr_snd r)))
  intro x y b
  have spec (l w) : U x l w y ↔ ∃ i, W l w (pair x y) i := by
    simpa only [fst_pair,snd_pair] using iff l w (pair x y)
  constructor
  · intro le
    obtain ⟨w,run⟩ := (u.spec x y).1
    obtain ⟨i,hit⟩ := (spec _ _).mp run
    exact ⟨pair (K U x y) (pair w i),by simp only [fst_pair,snd_pair,le,hit,and_self]⟩
  rintro ⟨r,le,ok⟩
  exact Nat.le_trans ((u.spec _ _).2 ⟨_,(spec _ _).mpr ⟨_,ok⟩⟩) le

def three (_ : Nat) := 3
theorem three_expr : Unary three := fun _ => Expr.const 3

def pulse := Event reference three
theorem pulse_test : Testable pulse := event_test reference three_expr
theorem funds : Budget reference three 5 :=
  Menu.budget (M:=1) _ (fun _ => (by decide : 0<3)) (by decide)
    (fun n => by rw [grow,start]; exact (by decide : 2^1<1*3)) (by decide)

def put (i s e : Nat) := pair i (pair s e)
def row (z : Nat) := fst z
def epoch (z : Nat) := fst (snd z)
def entered (z : Nat) := snd (snd z)

@[simp] theorem row_put (i s e) : row (put i s e)=i := fst_pair ..
@[simp] theorem epoch_put (i s e) : epoch (put i s e)=s := by simp [epoch,put]
@[simp] theorem entered_put (i s e) : entered (put i s e)=e := by simp [entered,put]

/-- An observation at row i puts an even value at length i+8
and a larger odd value at length i+9. -/
def even (z : Nat) := 2*epoch z
def odd (z : Nat) := 2*entered z+1

def Match (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (k z t : Nat) :=
  ∃ y, y<t ∧ odd z≤y ∧ ∃ r, r<t ∧ A (even z) y (G k (row z+8)) r

def reply (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (k l h t z : Nat) :=
  if pulse (row z) (t+1) then put h (t+1) (t+1) else
    if l<row z ∧ Match A G k z t then put (row z-1) (epoch z) (t+1) else z

def play (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (k l h t : Nat) :=
  fold (put h 0 0) (reply A G k l h) t

theorem step (A G k l h t) : play A G k l h (t+1)=reply A G k l h t (play A G k l h t) := rfl

theorem matched (f : Forecast U A) (yes : Match A G k z t) :
    ∃ y, y<t ∧ odd z≤y ∧ K U (even z) y≤G k (row z+8) := by
  obtain ⟨y,a,b,c⟩ := yes
  obtain ⟨r,_,ok⟩ := c
  exact ⟨y,a,b,(f.2 _ _ _).mpr ⟨r,ok⟩⟩

theorem eventual (f : Forecast U A) (large : odd z≤y) (cheap : K U (even z) y≤G k (row z+8)) :
    ∃ t, ∀ s, t≤s → Match A G k z s := by
  obtain ⟨r,ok⟩ := (f.2 _ _ _).mp cheap
  exact ⟨r+y+1,fun _ le => ⟨y,by omega,large,r,by omega,ok⟩⟩

end
end BusyBeaver.PrefixClock.Output

/-!
In each block the current row decreases until a new reference event restarts the block. Each visit at the same row with changed output uses a fresh prefix word.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}
variable (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (k l h : Nat)

local notation "Z" => play A G k l h

theorem limits (ok : l≤h) (t) :
    l≤row (Z t) ∧ row (Z t)≤h ∧ epoch (Z t)≤entered (Z t) ∧ entered (Z t)≤t := by
  induction t with
  | zero => simpa [play,fold] using ok
  | succ t ih =>
    rw [step,reply]
    split
    · simp;omega
    split
    · simp only [row_put,epoch_put,entered_put];omega
    exact ⟨ih.1,ih.2.1,ih.2.2.1,Nat.le.step ih.2.2.2⟩

theorem recent (t) :
    ∀ j, j≤t → pulse (row (Z t)) j → j≤epoch (Z t) := by
  induction t with
  | zero => intro j le _; omega
  | succ t ih =>
    intro j le hit
    rw [step,reply] at hit ⊢
    by_cases e : pulse (row (Z t)) (t+1)
    · simpa only [if_pos e,epoch_put] using le
    rw [if_neg e] at hit ⊢
    suffices pulse (row (Z t)) j ∧ epoch (if l<row (Z t) ∧ Match A G k (Z t) t then
        put (row (Z t)-1) (epoch (Z t)) (t+1) else Z t) = epoch (Z t) by
      obtain ⟨a,b⟩ := this
      rw [b]
      have : j≠t+1 := by rintro rfl; contradiction
      exact ih _ (by omega) a
    by_cases a : l<row (Z t) ∧ Match A G k (Z t) t
    · rw [if_pos a] at hit ⊢
      exact ⟨Event.lift hit (by rw [row_put]; omega),epoch_put ..⟩
    rw [if_neg a] at hit ⊢
    exact ⟨hit,rfl⟩

theorem history (ok : l≤h) (le : s≤t) :
    entered (Z s)<epoch (Z t) ∨ (epoch (Z s)=epoch (Z t) ∧
      (row (Z t)<row (Z s) ∨ Z t=Z s)) := by
  induction le with
  | refl => exact .inr ⟨rfl,.inr rfl⟩
  | @step t le ih =>
    have prev : s≤t := le
    rw [step,reply]
    split
    · exact .inl (by rw [epoch_put]; have := limits A G k l h ok s;omega)
    split
    · rename_i cond
      have drop := cond.1
      rw [epoch_put,row_put]
      rcases ih with late|⟨a,b|b⟩
      · exact .inl late
      · exact .inr ⟨a,.inl (by omega)⟩
      exact .inr ⟨a,.inl (by rw [b] at drop ⊢;omega)⟩
    exact ih

/-- A restart at a lower row is also an event in every higher row. -/
theorem unchanged (le : s≤t) (none : ∀ j, s<j → j≤t → ¬pulse (row (Z s)) j) :
    row (Z t)<row (Z s) ∨ Z t=Z s := by
  induction le with
  | refl => exact .inr rfl
  | @step t le ih =>
    have prev : s≤t := le
    specialize ih (fun j a b => none _ a (by omega))
    have e : row (Z t)≤row (Z s) := ih.elim Nat.le_of_lt (fun h => Nat.le_of_eq (congrArg row h))
    have no : ¬pulse (row (Z t)) (t+1) :=
      fun hit => none _ (by omega) (Nat.le_refl _) (Event.lift hit e)
    rw [step,reply,if_neg no]
    split
    · exact .inl (by rw [row_put]; omega)
    exact ih

def latest (i t : Nat) := lastHit (pulse i) t

theorem has_ticket (i t) : pulse i (latest i t) := by
  rcases (biggest (P:=pulse i) t).2.1 with z|ev
  · rw [latest,z]; exact Menu.seed ..
  exact ev

theorem same_visit (le : s≤t) (r : row (Z t)=row (Z s))
    (same : latest (row (Z t)) t=latest (row (Z s)) s) : Z t=Z s := by
  rw [r] at same
  have no : ∀ j, s<j → j≤t → ¬pulse (row (Z s)) j := by
    intro j lt hi hit
    have big := (biggest t).2.2 j hi hit
    have small := (biggest (P:=pulse (row (Z s))) s).1
    unfold latest at same
    omega
  exact (unchanged A G k l h le no).resolve_left (Nat.not_lt_of_ge (Nat.le_of_eq r.symm))

end
end BusyBeaver.PrefixClock.Output

/-!
Every block reaches a final row. The even output at that row dominates the reference clock there. A successful short prediction of the odd output would force the row to fall.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def Final (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (k l h z : Nat) :=
  ∃ t, ∀ s, t≤s → play A G k l h s=z

theorem finish (A G k l h) (le : l≤h) : ∃ z, Final A G k l h z := by
  obtain ⟨r,last,_⟩ := terminal three_expr funds h
  let Z := play A G k l h
  obtain ⟨i,⟨t,lo,eq⟩,min⟩ := firstWitness (P:=fun i => ∃ t, r≤t ∧ row (Z t)=i)
    (i:=row (Z r)) ⟨r,Nat.le_refl _,rfl⟩
  refine ⟨Z t,t,?_⟩
  intro s hi
  have cap := (limits A G k l h le t).2.1
  have stable := unchanged A G k l h hi (fun j lt _ ev =>
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt lo lt) (last.2 j (Event.lift ev cap)))
  exact stable.resolve_left (fun lt => min _ (by change row (Z s)<i;rw [←eq];exact lt) ⟨s,by omega,rfl⟩)

theorem Final.limits (fin : Final A G k l h z) (le : l≤h) :
    l≤row z ∧ row z≤h ∧ epoch z≤entered z := by
  obtain ⟨t,ok⟩ := fin
  have b := Output.limits A G k l h le t
  rw [ok _ (Nat.le_refl _)] at b
  exact ⟨b.1,b.2.1,b.2.2.1⟩

theorem Final.present (fin : Final A G k l h z) : ∃ t, play A G k l h t=z := by
  obtain ⟨t,ok⟩ := fin
  exact ⟨t,ok _ (Nat.le_refl _)⟩

theorem Final.large (fin : Final A G k l h z) : record reference (row z) ≤ even z := by
  obtain ⟨t,ok⟩ := fin
  rcases (record_spec reference (row z)).1 with a|⟨i,lt,_,_,run⟩
  · omega
  let s := i+record reference (row z)+1
  have edge : pulse (row z) s := (event_of three run).lift (by omega)
  have bound := recent A G k l h (t+s)
  rw [ok _ (by omega)] at bound
  have := bound s (by omega) edge
  unfold s at this
  unfold even
  omega

theorem Final.barrier (le : l≤h) (fin : Final A G k l h z) (f : Forecast U A)
    (large : odd z≤y) (cheap : K U (even z) y ≤ G k (row z+8)) : row z≤l := by
  apply Nat.le_of_not_lt
  intro drop
  obtain ⟨s,hey⟩ := eventual f large cheap
  obtain ⟨t,fixed⟩ := fin
  let j := s+t
  have bound := Output.limits A G k l h le j
  have next := fixed (j+1) (by unfold j;omega)
  rw [step,fixed _ (by unfold j;omega),reply] at next
  rw [fixed _ (by unfold j;omega)] at bound
  split at next
  · have := congrArg entered next
    rw [entered_put] at this
    omega
  rw [if_pos (And.intro drop (hey _ (by unfold j;omega)))] at next
  have := congrArg row next
  rw [row_put] at this
  omega

end
end BusyBeaver.PrefixClock.Output

/-!
Every successful response costs fresh prefix weight, since the new output threshold exceeds all the responses charged earlier in this epoch.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def debt (G : Nat→Nat→Nat) (k i T : Nat) := amount (fun j => G k (j+8)) i T
def Packed (G : Nat→Nat→Nat) (k l h : Nat) :=
  ∀ b, ∃ T, b≤T ∧ debt G k l T + 2^T < debt G k (h+1) T

theorem debt_next (G k i T) :
    debt G k (i+1) T = debt G k i T + 2^(T-G k (i+8)) := rfl

theorem amount_le (B : Nat→Nat) (T) (le : a≤b) : amount B a T≤amount B b T := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem bill (B : Nat→Nat) (T : Nat) (lo : a≤y) (hi : y<b) (cheap : B y≤r) :
    amount B a T+2^(T-r)≤amount B b T := by
  apply Nat.le_trans _ (amount_le B T hi)
  exact Nat.add_le_add (amount_le B T lo) (Nat.pow_le_pow_right (by decide) (by omega))

theorem paid (f : Forecast U A) (G k l h t T) :
    let z := play A G k l h t
    debt G k (h+1) T ≤ debt G k (row z+1) T + amount (K U (even z)) (odd z) T := by
  induction t with
  | zero => simp [play,fold]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [step,reply]
    split
    · rw [row_put]
      exact Nat.le_add_right _ _
    split
    · rename_i yes
      let z := play A G k l h t
      obtain ⟨y,lt,le,cheap⟩ := matched f yes.2
      have big := bill (K U (even z)) T le (show y<2*(t+1)+1 by omega) cheap
      have drop : 0<row z := Nat.lt_of_le_of_lt (Nat.zero_le _) yes.1
      have down : debt G k (row z+1) T=debt G k (row z-1+1) T+2^(T-G k (row z+8)) := by
        rw [Nat.sub_add_cancel drop,debt_next]
      change debt G k (h+1) T ≤ debt G k (row z+1) T + amount (K U (even z)) (odd z) T at ih
      rw [down] at ih
      simp only [row_put,even,odd,entered_put,epoch_put]
      change debt G k (h+1) T ≤ debt G k (row z-1+1) T +
        amount (K U (even z)) (2*(t+1)+1) T
      unfold z at *
      omega
    exact ih

theorem Final.hard (u : Best U) (f : Forecast U A) (le : l≤h) (pack : Packed G k l h)
    (fin : Final A G k l h z) (large : odd z≤y) : G k (row z+8) < K U (even z) y := by
  apply Nat.lt_of_not_ge
  intro cheap
  have last := Nat.le_antisymm (fin.barrier le f large cheap) (fin.limits le).1
  let B := K U (even z)
  obtain ⟨T,limit,high⟩ := pack (total (y+1) B)
  have cap := K_kraft u (even z) (y+1) T (fun i lt => Nat.le_trans (one_le B lt) limit)
  obtain ⟨t,atT⟩ := fin.present
  have done := paid f G k l h t T
  dsimp only at done
  rw [atT,debt_next G k (row z)] at done
  have endgame := bill B T large (show y<y+1 from Nat.lt_succ_self _) cheap
  unfold B at endgame
  rw [last] at endgame done
  omega

theorem dyadic (k) : Packed (fun k _ => k) k (4*2^k) (5*2^k) := by
  intro b
  let T := b+k
  refine ⟨T,by unfold T;omega,?_⟩
  simp only [debt,amount]
  rw [uniform,uniform]
  have eq : 2^T=2^k*2^(T-k) := by
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ (by unfold T;omega : k≤T)]
  rw [eq,Nat.succ_mul (5*2^k),Nat.mul_assoc 4,Nat.mul_assoc 5]
  have := Nat.two_pow_pos (T-k)
  omega

end
end BusyBeaver.PrefixClock.Output

/-! ## Realizing the construction with prefix programs -/

/-!
All decisions at a given stage are effective. A valid visit at row i uses the word attached to the most recent event in that row.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

theorem put_expr : Ternary put := fun i s e => expr_pair i (expr_pair s e)
theorem row_expr : Unary row := fun z => expr_fst z
theorem epoch_expr : Unary epoch := fun z => expr_fst (expr_snd z)
theorem entered_expr : Unary entered := fun z => expr_snd (expr_snd z)
theorem even_expr : Unary even := fun z => (Expr.const 2).mul (epoch_expr z)
theorem odd_expr : Unary odd := fun z => ((Expr.const 2).mul (entered_expr z)).succ

theorem match_test (f : IndexedTest A) (g : Binary G)
    {k z t : Env→Nat} (hk : Expr k) (hz : Expr z) (ht : Expr t) :
    Test (fun e => Match A G (k e) (z e) (t e)) := by
  have lim := g hk ((row_expr hz).add (Expr.const 8))
  apply Test.exists_lt (p:=fun e y => odd (z e)≤y ∧
    ∃ r, r<t e ∧ A (even (z e)) y (G (k e) (row (z e)+8)) r) ht
  exact (Test.le (odd_expr hz.under) (Expr.var 0)).both
    (Test.exists_lt (p:=fun e r => A (even (z (base e))) (e 0) (G (k (base e))
      (row (z (base e))+8)) r) ht.under
      (f (even_expr hz.under.under) (Expr.var 0).under lim.under.under (Expr.var 0)))

theorem reply_expr (f : IndexedTest A) (g : Binary G)
    {k l h t z : Env→Nat} (hk : Expr k) (hl : Expr l) (hh : Expr h) (ht : Expr t) (hz : Expr z) :
    Expr (fun e => reply A G (k e) (l e) (h e) (t e) (z e)) := by
  have i := row_expr hz
  exact (pulse_test i ht.succ).ite (put_expr hh ht.succ ht.succ)
    (((Test.lt hl i).both (match_test f g hk hz ht)).ite
      (put_expr i.pred (epoch_expr hz) ht.succ) hz)

theorem play_expr (f : IndexedTest A) (g : Binary G)
    {k l h t : Env→Nat} (hk : Expr k) (hl : Expr l) (hh : Expr h) (ht : Expr t) :
    Expr (fun e => play A G (k e) (l e) (h e) (t e)) :=
  (put_expr hh (Expr.const 0) (Expr.const 0)).recursor ht
    (step:=fun e => reply A G (k e) (l e) (h e))
    (reply_expr f g hk.under hl.under hh.under (Expr.var 0) (Expr.var 1))

theorem latest_expr : Binary latest := fun {i _} a b =>
  b.last (p:=fun e t => pulse (i e) t) (pulse_test a.under (Expr.var 0).succ)

def seat (i t : Nat) := showWord reference three 5 i (latest i t)
theorem seat_expr : Binary seat := fun i t => Menu.word_expr reference three_expr 5 i (latest_expr i t)
theorem seat_code (i t) : extra reference three 5 (i+7) (seat i t) (stamp i (latest i t)) :=
  ⟨i,_,has_ticket i t,rfl,rfl,rfl⟩

theorem seat_inj (r : i=j) (w : seat i s=seat j t) : latest i s=latest j t := by
  subst j
  have a := seat_code i s
  rw [w] at a
  have eq := (prefix_extra funds).unique a (seat_code i t)
  simpa only [stamp,snd_pair] using congrArg snd eq

end
end BusyBeaver.PrefixClock.Output

/-!
An ordinary optimal prefix machine is an enumerable partial function on prefix-free words. Its record is the greatest integer it prints on a word of length at most n.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

structure Printer (P : Language) : Prop where
  prefixCode : Prefix P
  enumerable : Enumerable P
  compiler : ∀ Q, Prefix Q → Enumerable Q →
    ∃ c, ∀ ⦃n w x⦄, Q n w x → ∃ k, k≤n+c ∧ ∃ v, P k v x

theorem default_printer : Printer prints :=
  ⟨reference_optimal.valid,prints_enumerable,reference_optimal.compiler⟩

def AtMost (P : Language) (n x : Nat) := ∃ i, i≤n ∧ ∃ w, P i w x

theorem bound (pre : Prefix P) (ep : Enumerable P) :
    ∃ c, ∀ ⦃n x⦄, AtMost P n x → x≤record reference (n+c) := by
  obtain ⟨c,go⟩ := reference_universal P pre ep
  exact ⟨c,fun _ _ ⟨_,le,_,run⟩ => Nat.le_trans (go run)
    (record_mono _ (Nat.add_le_add_right le _))⟩

def Largest (P : Language) (X : Nat→Nat) :=
  ∀ n, (X n=0 ∨ AtMost P n (X n)) ∧ ∀ x, AtMost P n x → x≤X n

theorem Printer.records (p : Printer P) : ∃ X, Largest P X := by
  obtain ⟨c,go⟩ := bound p.prefixCode p.enumerable
  refine ⟨fun n => lastHit (AtMost P n) (record reference (n+c)),?_⟩
  intro n
  have spec := (biggest (P:=AtMost P n) (record reference (n+c))).2
  exact ⟨spec.1,fun x h => spec.2 x (go h) h⟩

theorem Largest.unique (a : Largest P X) (b : Largest P Y) : X=Y := by
  funext n
  apply Nat.le_antisymm
  · exact (a n).1.elim (fun e => by omega) ((b n).2 _)
  exact (b n).1.elim (fun e => by omega) ((a n).2 _)

def pad (q : Nat) (P : Language) : Language :=
  fun l w x => ∃ n y, P n y x ∧ span q n=l ∧ tag n y=w

theorem pad_prefix (q : Nat) (p : Prefix P) : Prefix (pad q P) := by
  constructor
  · rintro _ _ _ ⟨_,_,h,rfl,rfl⟩
    exact tag_fits _ (p.fits h)
  rintro _ _ _ _ _ _ ⟨_,_,a,rfl,rfl⟩ ⟨_,_,b,rfl,rfl⟩
  rcases p.free a b with ⟨rfl,rfl,rfl⟩|l|r
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl (tagged q l))
  exact .inr (.inr (tagged q r))

theorem pad_enum (q : Nat) (p : Enumerable P) : Enumerable (pad q P) := by
  obtain ⟨W,test,iff⟩ := p
  refine ⟨fun l w x s => W (fst s) (fst (snd s)) x (snd (snd s)) ∧
    span q (fst s)=l ∧ tag (fst s) (fst (snd s))=w,?_,?_⟩
  · intro _ _ _ _ l w x s
    have n := expr_fst s
    have v := expr_fst (expr_snd s)
    exact (test n v x (expr_snd (expr_snd s))).both ((Test.eq (n.add (Expr.const (q+1))) l).both
      (Test.eq (((Expr.const 2).pow n).add v) w))
  intro l w x
  constructor
  · rintro ⟨n,y,run,rfl,rfl⟩
    obtain ⟨s,yes⟩ := (iff _ _ _).mp run
    exact ⟨pair n (pair y s),by simp only [fst_pair,snd_pair,yes,and_self]⟩
  rintro ⟨s,ok,e,f⟩
  exact ⟨_,_,(iff _ _ _).mpr ⟨_,ok⟩,e,f⟩

theorem pad_separate (p : Prefix P) (lt : q<r)
    (x : pad r P n a t) (y : pad q Q m b s) : Before n a m b := by
  obtain ⟨_,_,h,rfl,rfl⟩ := x
  obtain ⟨_,_,_,rfl,rfl⟩ := y
  exact different lt (p.fits h) _ _

def union (P Q : Language) : Language := fun n w x => P n w x ∨ Q n w x

theorem union_enum (a : Enumerable P) (b : Enumerable Q) : Enumerable (union P Q) := by
  obtain ⟨W,test,iff⟩ := a
  obtain ⟨V,ev,alt⟩ := b
  refine ⟨fun n w x t => W n w x t ∨ V n w x t,
    fun n w x t => (test n w x t).either (ev n w x t),?_⟩
  intro n w x
  simp only [union,iff n w x,alt n w x,exists_or]

theorem union_prefix (a : Prefix P) (b : Prefix Q)
    (sep : ∀ ⦃n x t m y u⦄, P n x t → Q m y u → Before n x m y) : Prefix (union P Q) := by
  constructor
  · intro _ _ _ h; exact h.elim (fun h => a.fits h) (fun h => b.fits h)
  rintro _ _ _ _ _ _ (p|q) (p'|q')
  · exact a.free p p'
  · exact .inr (.inl (sep p q'))
  · exact .inr (.inr (sep p' q))
  exact b.free q q'

end
end BusyBeaver.PrefixClock.Output

/-!
A separated list of finite intervals can support one experiment per interval. Different experiments use disjoint rows of the available prefix code.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

structure Ranges (L H : Nat→Nat) : Prop where
  valid : ∀ i, L i≤H i
  gap : ∀ ⦃i j⦄, i<j → H i+j < L j
  effective : Enumerable (fun k l h => l=L k ∧ h=H k)

def view (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (L H : Nat→Nat) (k t : Nat) :=
  play A G k (L k) (H k) t

theorem Ranges.index (p : Ranges L H') (r : row (view A G L H' k s)=row (view A G L H' m t)) :
    k=m := by
  have x := limits A G k _ _ (p.valid k) s
  have y := limits A G m _ _ (p.valid m) t
  unfold view at r
  rcases Nat.lt_trichotomy k m with lt|eq|lt
  · have := p.gap lt; omega
  · exact eq
  have := p.gap lt; omega

def tickets (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (L H F : Nat→Nat) :
    Language := fun n w x =>
  ∃ k t, let z := view A G L H k t
         row z+7=n ∧ seat (row z) t=w ∧ F z=x

theorem ticket_prefix (p : Ranges L H') (A G F) : Prefix (tickets A G L H' F) := by
  constructor
  · rintro _ _ _ ⟨k,t,h⟩
    dsimp only at h
    obtain ⟨rfl,rfl,_⟩ := h
    exact (prefix_extra funds).fits (seat_code ..)
  rintro _ _ _ _ _ _ ⟨k,s,a⟩ ⟨j,t,b⟩
  dsimp only at a b
  obtain ⟨rfl,rfl,rfl⟩ := a
  obtain ⟨rfl,rfl,rfl⟩ := b
  rcases (prefix_extra funds).free (seat_code (row (view A G L H' k s)) s)
      (seat_code (row (view A G L H' j t)) t) with ⟨eq,w,_⟩|lt|lt
  · have r := Nat.add_right_cancel eq
    have m := p.index r
    subst j
    have times := seat_inj r w
    refine .inl ⟨eq,w,congrArg F ?_⟩
    rcases Nat.le_total s t with a|b
    · exact (same_visit A G k _ _ a r.symm times.symm).symm
    exact same_visit A G k _ _ b r times
  · exact .inr (.inl lt)
  exact .inr (.inr lt)

theorem ticket_enum (p : Ranges L H') (a : IndexedTest A) (g : Binary G)
    {F : Nat→Nat} (f : Unary F) : Enumerable (tickets A G L H' F) := by
  obtain ⟨W,test,iff⟩ := p.effective
  let check := fun n w x k l h t u =>
    let z := play A G k l h t
    W k l h u ∧ row z+7=n ∧ seat (row z) t=w ∧ F z=x
  refine ⟨fun n w x r => check n w x (fst r) (fst (snd r)) (fst (snd (snd r)))
    (fst (snd (snd (snd r)))) (snd (snd (snd (snd r)))),?_,?_⟩
  · intro _ _ _ _ n w x r
    have k := expr_fst r
    have l := expr_fst (expr_snd r)
    have h := expr_fst (expr_snd (expr_snd r))
    have rest := expr_snd (expr_snd (expr_snd r))
    have t := expr_fst rest
    have z := play_expr a g k l h t
    have i := row_expr z
    exact (test k l h (expr_snd rest)).both ((Test.eq (i.add (Expr.const 7)) n).both
      ((Test.eq (seat_expr i t) w).both (Test.eq (f z) x)))
  intro n w x
  constructor
  · rintro ⟨k,t,hit⟩
    obtain ⟨u,ok⟩ := (iff k (L k) (H' k)).mp ⟨rfl,rfl⟩
    refine ⟨pair k (pair (L k) (pair (H' k) (pair t u))),?_⟩
    simp only [fst_pair,snd_pair]
    exact ⟨ok,hit⟩
  rintro ⟨r,ok,hit⟩
  obtain ⟨e,b⟩ := (iff _ _ _).mpr ⟨_,ok⟩
  rw [e,b] at hit
  exact ⟨fst r,_,hit⟩

end
end BusyBeaver.PrefixClock.Output

/-!
A usual prefix-free machine prints values on the two tagged branches of each visit, and simulates an optimal reference printer on a third tag.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def mixture (A : Nat→Nat→Nat→Nat→Prop) (G : Nat→Nat→Nat) (L H : Nat→Nat) :=
  union (pad 7 prints)
    (union (pad 1 (tickets A G L H odd)) (pad 0 (tickets A G L H even)))

theorem machine (p : Ranges L H') (a : IndexedTest A) (g : Binary G) :
    Printer (mixture A G L H') := by
  constructor
  · apply union_prefix (pad_prefix _ default_printer.prefixCode)
    · exact union_prefix (pad_prefix _ (ticket_prefix p ..)) (pad_prefix _ (ticket_prefix p ..))
        (fun _ _ _ _ _ _ => pad_separate (ticket_prefix p ..) (by decide))
    rintro _ _ _ _ _ _ x (y|y)
    · exact pad_separate default_printer.prefixCode (by decide) x y
    exact pad_separate default_printer.prefixCode (by decide) x y
  · exact union_enum (pad_enum _ prints_enumerable) (union_enum
      (pad_enum _ (ticket_enum p a g odd_expr)) (pad_enum _ (ticket_enum p a g even_expr)))
  intro P pre ep
  obtain ⟨c,go⟩ := default_printer.compiler P pre ep
  refine ⟨c+8,?_⟩
  intro n w x hit
  obtain ⟨i,le,v,yes⟩ := go hit
  exact ⟨i+8,by omega,tag i v,.inl ⟨_,_,yes,rfl,rfl⟩⟩

theorem put_even (A G L H k t) :
    let z := view A G L H k t
    AtMost (mixture A G L H) (row z+8) (even z) :=
  ⟨_,Nat.le_refl _,_,.inr (.inr ⟨_,_,⟨k,t,rfl,rfl,rfl⟩,rfl,rfl⟩)⟩

theorem put_odd (A G L H k t) :
    let z := view A G L H k t
    AtMost (mixture A G L H) (row z+8+1) (odd z) :=
  ⟨_,Nat.le_refl _,_,.inr (.inl ⟨_,_,⟨k,t,rfl,rfl,rfl⟩,rfl,rfl⟩)⟩

theorem Final.seen (fin : Final A G k (L k) (H' k) z) :
    AtMost (mixture A G L H') (row z+8) (even z) ∧
    AtMost (mixture A G L H') (row z+8+1) (odd z) := by
  obtain ⟨t,eq⟩ := fin.present
  rw [←eq]
  exact ⟨put_even A G L H' k t,put_odd A G L H' k t⟩

theorem Final.same (fin : Final A G k (L k) (H' k) z) (p : Ranges L H') (s) :
    let v := view A G L H' k s
    (row v ≤ row z → even v ≤ even z) ∧ (row v < row z → odd v ≤ even z) := by
  obtain ⟨t,fixed⟩ := fin
  have past := history A G k _ _ (p.valid k) (Nat.le_add_right s t)
  rw [fixed (s+t) (by omega)] at past
  dsimp only [view,even,odd]
  have before := Output.limits A G k _ _ (p.valid k) s
  rcases past with a|⟨a,b|b⟩
  · omega
  · omega
  rw [b];omega

end
end BusyBeaver.PrefixClock.Output

/-!
A hard prediction in each sufficiently late block of the constructed machine. Earlier blocks are too small to affect its final even record, by optimality of the reference clock.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

theorem Final.wins (p : Ranges L H') (fin : Final A G k (L k) (H' k) z)
    (bound : ∀ ⦃n x⦄, AtMost (mixture A G L H') n x → x≤record reference (n+c))
    (high : c+9≤k) (rec : Largest (mixture A G L H') X) : X (row z+8)=even z := by
  apply Nat.le_antisymm _ ((rec _).2 _ fin.seen.1)
  have cap := fin.limits (p.valid k)
  have earlier (j n x) (shorter : n≤H' j+9) (prev : j<k)
      (hit : AtMost (mixture A G L H') n x) : x≤even z := by
    have := p.gap prev
    exact Nat.le_trans (bound hit) (Nat.le_trans (record_mono _ (by omega : n+c≤row z)) fin.large)
  rcases (rec (row z+8)).1 with zero|⟨l,len,w,hit⟩
  · omega
  rcases hit with ⟨n,u,out,eq,_⟩|⟨n,u,⟨j,t,code⟩,eq,_⟩|⟨n,u,⟨j,t,code⟩,eq,_⟩
  · obtain ⟨t,halt,lo⟩ := reference_optimal.printable out
    unfold span at eq
    exact Nat.le_trans lo (Nat.le_trans (by_record halt (by omega : n≤row z)) fin.large)
  · dsimp only at code
    obtain ⟨r,_,e⟩ := code
    unfold span at eq
    rw [←e]
    have row_lt : row (view A G L H' j t)<row z := by omega
    have jcap : L j≤row (view A G L H' j t) ∧ row (view A G L H' j t)≤H' j :=
      ⟨(Output.limits A G j _ _ (p.valid j) t).1,(Output.limits A G j _ _ (p.valid j) t).2.1⟩
    rcases Nat.lt_trichotomy j k with prev|rfl|next
    · exact earlier _ _ _ (by omega) prev (put_odd A G L H' j t)
    · exact (fin.same p t).2 row_lt
    have := p.gap next
    omega
  dsimp only at code
  obtain ⟨r,_,e⟩ := code
  unfold span at eq
  rw [←e]
  have row_le : row (view A G L H' j t)≤row z := by omega
  have jcap : L j≤row (view A G L H' j t) ∧ row (view A G L H' j t)≤H' j :=
    ⟨(Output.limits A G j _ _ (p.valid j) t).1,(Output.limits A G j _ _ (p.valid j) t).2.1⟩
  rcases Nat.lt_trichotomy j k with prev|rfl|next
  · exact earlier _ _ _ (by omega) prev (put_even A G L H' j t)
  · exact (fin.same p t).1 row_le
  have := p.gap next
  omega

theorem challenge (u : Best U) (p : Ranges L H') (g : Binary G)
    (heavy : ∀ k, Packed G k (L k) (H' k)) :
    ∃ P X, Printer P ∧ Largest P X ∧
      ∃ b, ∀ k, b≤k → ∃ n, L k+8≤n ∧ n≤H' k+8 ∧
        ∀ y, X (n+1)≤y → G k n<K U (X n) y := by
  obtain ⟨A,test⟩ := evaluator u
  have good := machine p test.1 g
  obtain ⟨X,rec⟩ := good.records
  obtain ⟨c,higher⟩ := bound good.prefixCode good.enumerable
  refine ⟨_,X,good,rec,c+9,?_⟩
  intro k hk
  obtain ⟨z,fin⟩ := finish A G k _ _ (p.valid k)
  have cap := fin.limits (p.valid k)
  refine ⟨row z+8,by omega,by omega,?_⟩
  intro y hy
  rw [fin.wins p higher hk rec]
  exact fin.hard u test (p.valid k) (heavy k) (Nat.le_trans ((rec _).2 _ fin.seen.2) hy)

theorem spaced : Ranges (fun k => 4*2^k) (fun k => 5*2^k) := by
  refine ⟨fun k => by omega,?_,?_⟩
  · intro i j lt
    dsimp only
    have a := Nat.pow_le_pow_right (by decide : 0<2) lt
    change 2^(i+1)≤2^j at a
    rw [Nat.pow_succ] at a
    have := Nat.lt_two_pow_self (n:=j)
    omega
  exact Enumerable.of_test fun k l h =>
    (Test.eq l ((Expr.const 4).mul ((Expr.const 2).pow k))).both
      (Test.eq h ((Expr.const 5).mul ((Expr.const 2).pow k)))

/-- At arbitrarily large budgets the largest integer printed with n bits
fails to give even an upper bound on the next value with k extra bits.
There is a failure in each sufficiently late dyadic block. -/
theorem hard_output (u : Best U) :
    ∃ P X, Printer P ∧ Largest P X ∧
      ∃ b, ∀ k, b≤k → ∃ n, 4*2^k+8≤n ∧ n≤5*2^k+8 ∧
        ∀ y, X (n+1)≤y → k<K U (X n) y :=
  challenge (G:=fun k _ => k) u spaced (fun k _ => k) dyadic

theorem logarithmic (u : Best U) :
    ∃ P X, Printer P ∧ Largest P X ∧
      ∃ a, ∀ N, a≤N → ∃ n, N≤n ∧ n≤5*N+13 ∧ ∀ y, X (n+1)≤y → n.log2≤K U (X n) y+2 := by
  obtain ⟨P,X,pr,rec,b,hard⟩ := hard_output u
  refine ⟨P,X,pr,rec,2^(b+3),?_⟩
  intro N hN
  let k := (N+1).log2
  have below : 2^k≤N+1 := Nat.log2_self_le (by omega)
  have above := Nat.lt_log2_self (n:=N+1)
  change N+1<2^(k+1) at above
  rw [Nat.pow_succ] at above
  have high : b+3≤k := (Nat.le_log2 (by omega : N+1≠0)).mpr (by omega)
  obtain ⟨n,lo,hi,cost⟩ := hard k (by omega)
  have inside : n<2^(k+3) := by
    rw [Nat.pow_add 2 k 3]
    have := Nat.lt_two_pow_self (n:=k)
    omega
  have hlog := (Nat.log2_lt (by omega : n≠0)).mpr inside
  exact ⟨n,by omega,by omega,fun y h => by have := cost y h;omega⟩

end
end BusyBeaver.PrefixClock.Output

/-! ## Upper bounds and the same program domain for both records -/

/-!
Giving the bit budget restores a uniform constant bound for every optimal output machine. Thus a large output jump without the budget measures hidden information about the index.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def Index (P : Language) (e : Nat) :=
  ∀ n w x, P n w x ↔ ∃ t, issued e t ∧ len t=n ∧ labelOf t=w ∧ fst t=x

def reported (e n t x : Nat) :=
  ∃ r, r<t+1 ∧ issued e r ∧ len r≤n ∧ fst r=x

def top (e n t : Nat) := lastHit (reported e n t) t

theorem top_expr (e) : Binary (top e) := by
  intro n t hn ht
  apply Expr.last (p:=fun d x => reported e (n d) (t d) x) ht
  have r := Expr.var 0
  exact Test.exists_lt (p:=fun d i => issued e i ∧ len i≤n (base d) ∧ fst i=d 0+1)
    ht.under.succ ((issued_test (Expr.const e) r).both
      ((Test.le (len_expr r) hn.under.under).both (Test.eq (expr_fst r) (Expr.var 0).succ.under)))

theorem complete (index : Index P e) (more : record reference (n+(e+1))≤t)
    (ok : Largest P X) : top e n t=X n := by
  have spec := biggest (P:=reported e n t) t
  apply Nat.le_antisymm
  · change lastHit _ _≤_
    rcases spec.2.1 with zero|⟨r,_,h,lo,eq⟩
    · omega
    exact (ok _).2 _ ⟨_,lo,_,(index _ _ _).mpr ⟨_,h,rfl,rfl,eq⟩⟩
  rcases (ok n).1 with zero|⟨l,small,w,run⟩
  · rw [zero]; exact Nat.zero_le _
  obtain ⟨r,hit,rfl,rfl,val⟩ := (index _ _ _).mp run
  have a : reference.halt (span e (len r)) (tag (len r) (labelOf r)) r :=
    certified_iff.mpr ⟨_,hit,rfl,rfl⟩
  have b : r≤t := Nat.le_trans (by_record a (Nat.add_le_add_right small (e+1))) more
  have low : fst r≤r := Nat.sub_le _ _
  exact spec.2.2 _ (by omega) ⟨_,Nat.lt_succ_of_le b,hit,small,val⟩

theorem zero_reference : record reference 0=0 := by
  rcases (record_spec reference 0).1 with a|⟨n,lt,w,_,h⟩
  · exact a
  have : len (record reference 0)<n := h.1
  omega

theorem Printer.deadline (p : Printer P) (ok : Largest P X) :
    ∃ b, ∀ n, record reference (n-b)≤X n := by
  obtain ⟨b,go⟩ := p.compiler reference.halt reference.prefixCode
    (Enumerable.of_test (fun n w t => reference.test n w t))
  refine ⟨b,?_⟩
  intro n
  by_cases lt : n<b
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),zero_reference]
    exact Nat.zero_le _
  rcases (record_spec reference (n-b)).1 with none|⟨l,le,w,_,hit⟩
  · omega
  obtain ⟨k,e,v,seen⟩ := go hit
  exact (ok _).2 _ ⟨k,by omega,_,seen⟩

theorem known (u : Best U) (p : Printer P) (ok : Largest P X) :
    ∃ c, ∀ n, K U (pair n (X n)) (X (n+1))≤c := by
  obtain ⟨b,lo⟩ := p.deadline ok
  obtain ⟨e,idx⟩ := source_index p.prefixCode p.enumerable
  obtain ⟨a,post⟩ := u.post (f:=fun x t => top e (fst x+1) t)
    (fun x t => top_expr e (expr_fst x).succ t)
  obtain ⟨d,input⟩ := u.input (f:=fun x => through reference (fst x-b) (snd x))
    (fun x => through_expr reference ((expr_fst x).sub (Expr.const b)) (expr_snd x))
  obtain ⟨r,jump⟩ := fixed_distance reference_universal u (b+1+(e+1))
  refine ⟨r+d+a,?_⟩
  intro n
  let t := record reference (n-b+(b+1+(e+1)))
  have enough : record reference (n+1+(e+1))≤t := record_mono _ (by omega)
  have hi := input (pair n (X n)) t
  have end' := post (pair n (X n)) t
  rw [fst_pair,snd_pair,close (lo n)] at hi
  rw [fst_pair,complete idx enough ok] at end'
  have := jump (n-b)
  unfold t at *
  omega

theorem index_price (u : Best U) (p : Printer P) (ok : Largest P X) :
    ∃ c, ∀ n, K U (X n) (X (n+1)) ≤ K U (X n) n + c := by
  obtain ⟨a,step⟩ := known u p ok
  obtain ⟨b,tri⟩ := u.triangle
  obtain ⟨d,post⟩ := u.post (f:=fun x n => pair n x) (fun x n => expr_pair n x)
  refine ⟨a+b+d,?_⟩
  intro n
  have := post (X n) n
  have := tri (X n) (pair n (X n)) (X (n+1))
  have := step n
  omega

theorem upper (u : Best U) (p : Printer P) (ok : Largest P X) :
    ∃ c, ∀ n, K U (X n) (X (n+1)) ≤ n.log2 + 2*(n.log2+1).log2 + c := by
  obtain ⟨a,step⟩ := index_price u p ok
  obtain ⟨b,bin⟩ := u.binary
  exact ⟨a+b,fun n => by have := step n; have := bin (X n) n;omega⟩

theorem separation (u : Best U) :
    (∀ C : Clock, Universal C → ∃ c, ∀ n, K U (record C n) (record C (n+1))≤c) ∧
    (∃ P X, Printer P ∧ Largest P X ∧
      (∃ c, ∀ n, K U (pair n (X n)) (X (n+1))≤c) ∧
      (∃ c, ∀ n, K U (X n) (X (n+1))≤n.log2+2*(n.log2+1).log2+c) ∧
      ∃ b, ∀ k, b≤k → ∃ n, 4*2^k+8≤n ∧ n≤5*2^k+8 ∧
        ∀ y, X (n+1)≤y → k<K U (X n) y) := by
  obtain ⟨P,X,p,ok,hard⟩ := hard_output u
  exact ⟨fun _ c => next_constant c u,_,_,p,ok,known u p ok,upper u p ok,hard⟩

end
end BusyBeaver.PrefixClock.Output

/-!
The hard output machine supports a fixed interpreter prefix for every source. Give its very same programs a clock and compare their maximum time with their maximum output.
-/

namespace BusyBeaver.PrefixClock.Output
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information Menu

variable {C : Clock} {P Q : Language} {X Y : Nat→Nat} {U : Conditional}
variable {A : Nat→Nat→Nat→Nat→Prop}
variable {G : Nat→Nat→Nat} {L H' : Nat→Nat}

def Interpreter (P : Language) :=
  ∀ Q, Prefix Q → Enumerable Q → ∃ b c, ∀ ⦃n w x⦄, Q n w x →
    P (span b (span c n)) (tag (span c n) (tag n w)) x

theorem universal_source (A G L H) : Interpreter (mixture A G L H) := by
  intro P pre enum
  obtain ⟨e,iff⟩ := source_index pre enum
  refine ⟨7,e,?_⟩
  intro n w x hit
  obtain ⟨t,yes,rfl,rfl,rfl⟩ := (iff _ _ _).mp hit
  exact .inl ⟨_,_,⟨t,certified_iff.mpr ⟨_,yes,rfl,rfl⟩,rfl⟩,rfl,rfl⟩

def stage (e : Nat) : Language := fun n w t =>
  issued e t ∧ len t=n ∧ labelOf t=w

theorem stage_prefix (e : Nat) : Prefix (stage e) := by
  constructor
  · rintro n w t ⟨a,rfl,rfl⟩
    exact a.1.1
  rintro _ _ t _ _ s ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
  rcases Nat.lt_trichotomy t s with lt|rfl|lt
  · exact .inr (apart_issued b a lt)
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr (apart_issued a b lt).symm

def timing (e : Nat) : Clock :=
  ⟨stage e,stage_prefix e,fun n w t => (issued_test (Expr.const e) t).both
    ((Test.eq (len_expr t) n).both (Test.eq (label_expr t) w))⟩

def Paired (P : Language) (C : Clock) :=
  ∀ n w x, P n w x ↔ ∃ t, C.halt n w t ∧ fst t=x

theorem Printer.timed (p : Printer P) : ∃ C, Paired P C ∧ Optimal C P := by
  obtain ⟨e,idx⟩ := source_index p.prefixCode p.enumerable
  have pair : Paired P (timing e) := by
    intro n w x
    rw [idx]
    exact ⟨fun ⟨t,a,b,c,d⟩ => ⟨_,⟨a,b,c⟩,d⟩,fun ⟨t,⟨a,b,c⟩,d⟩ => ⟨_,a,b,c,d⟩⟩
  refine ⟨_,pair,p.prefixCode,?_,p.compiler⟩
  intro n w x h
  obtain ⟨t,run,rfl⟩ := (pair _ _ _).mp h
  exact ⟨_,run,Nat.sub_le _ _⟩

theorem paired_separation (u : Best U) :
    ∃ P C X, Printer P ∧ Interpreter P ∧ Paired P C ∧ Optimal C P ∧ Largest P X ∧
      (∃ a, ∀ n, K U (record C n) (record C (n+1))≤a) ∧
      (∃ a, ∀ n, K U (pair n (X n)) (X (n+1))≤a) ∧
      (∃ a, ∀ n, K U (X n) (X (n+1)) ≤ n.log2 + 2*(n.log2+1).log2 + a) ∧
      ∃ b, ∀ k, b≤k → ∃ n, 4*2^k+8≤n ∧ n≤5*2^k+8 ∧
        ∀ y, X (n+1)≤y → k<K U (X n) y := by
  obtain ⟨A,test⟩ := evaluator u
  let G := fun (k _ : Nat) => k
  have good := machine (G:=G) spaced test.1 (fun k _ => k)
  obtain ⟨X,rec⟩ := good.records
  obtain ⟨C,paired,opt⟩ := good.timed
  obtain ⟨c,higher⟩ := bound good.prefixCode good.enumerable
  refine ⟨_,C,X,good,universal_source A G _ _,paired,opt,rec,next_constant opt.universal u,
    known u good rec,upper u good rec,c+9,?_⟩
  intro k hk
  obtain ⟨z,fin⟩ := finish A G k _ _ (spaced.valid k)
  have cap := fin.limits (spaced.valid k)
  refine ⟨row z+8,by omega,by omega,?_⟩
  intro y hy
  rw [fin.wins spaced higher hk rec]
  exact fin.hard u test (spaced.valid k) (dyadic k) (Nat.le_trans ((rec _).2 _ fin.seen.2) hy)

end
end BusyBeaver.PrefixClock.Output

#print axioms BusyBeaver.PrefixClock.Output.challenge

#print axioms BusyBeaver.PrefixClock.Output.known

#print axioms BusyBeaver.PrefixClock.Output.hard_output

#print axioms BusyBeaver.PrefixClock.Output.logarithmic

#print axioms BusyBeaver.PrefixClock.Output.paired_separation
