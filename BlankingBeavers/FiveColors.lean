import BlankingBeavers.FiveColors.Factors
import BlankingBeavers.FiveColors.Frontier

/-!
A two-state, five-symbol table with a 7,423-digit first return to the blank tape.
The machine then moves left forever, writing twos on a fresh tape.
-/

namespace BusyBeaver.BlankFiveColors.Five
open Q Dir

def text (op : Act 5) : String :=
  toString op.1.val ++ (if op.2.1=R then "R" else "L") ++ (if op.2.2=A then "A" else "B")

def row (M : Table 5) (q : Q) : String :=
  text (M q 0) ++ text (M q 1) ++ text (M q 2) ++ text (M q 3) ++ text (M q 4)

theorem program :
    row machine A ++ "_" ++ row machine B = "1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB" := by
  decide +kernel

private theorem last_state {t : Nat} (h : Goes machine (blank A) t (blank B)) :
    (trace machine t).state=B := by
  exact congrArg View.q ((view_trace machine t).trans h)

theorem state_at : (trace machine steps).state=B := last_state endpoint_run

theorem movement {m : Nat} [NeZero m] (M : Table m) (t : Nat) :
    ((trace M t).head - t)%2=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace]
    simp only [Config.step]
    split <;> omega

theorem away : (trace machine steps).head ≠ 0 := by
  have odd : steps%2=1 := by decide +kernel
  have h := movement machine steps
  intro e
  rw [e] at h
  omega

private theorem after {t : Nat} {pos : Int} (state : (trace machine t).state=B)
    (empty : ∀ i, (trace machine t).tape i=0) (at_pos : (trace machine t).head=pos) (k : Nat) :
    let c := trace machine (t+k)
    c.state=B ∧ c.head=pos-k ∧
      ∀ i, c.tape i = if pos-k<i ∧ i≤pos then 2 else 0 := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨state,by simpa using at_pos,?_⟩
    intro i
    rw [empty i,if_neg (by omega)]
  | succ k ih =>
    obtain ⟨q,h,z⟩ := ih
    have read := z (trace machine (t+k)).head
    rw [if_neg (by omega)] at read
    rw [←Nat.add_assoc,trace]
    simp only [Config.step,q,read,show machine B 0=(2,L,B) from rfl,↓reduceIte]
    refine ⟨trivial,by omega,?_⟩
    intro i
    rw [z]
    split
    · rw [if_pos (by omega)]
    · split <;> split <;> first | rfl | omega

theorem spin (k : Nat) :
    let c := trace machine (steps+k)
    c.state=B ∧ c.head=(trace machine steps).head-k ∧
      ∀ i, c.tape i = if (trace machine steps).head-k<i ∧ i≤(trace machine steps).head then 2 else 0 :=
  after state_at ((only steps).mpr (.inr rfl)) rfl k

set_option exponentiation.threshold 10000 in
theorem result :
    10^7422 < steps ∧ steps < 10^7423 ∧ steps ≤ BLB 5 ∧
    (∀ t, (∀ i, (trace machine t).tape i=0) ↔ t=0 ∨ t=steps) ∧
    (trace machine steps).state=B ∧ (trace machine steps).head≠0 :=
  ⟨by decide +kernel,by decide +kernel,lower,only,state_at,away⟩

#print axioms program
#print axioms result
#print axioms spin
#print axioms magnitude
#print axioms factors
#print axioms lower
#print axioms only
#print axioms Frontier.three_entries

end BusyBeaver.BlankFiveColors.Five
