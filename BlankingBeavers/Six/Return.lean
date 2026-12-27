import BlankingBeavers.Six.Table
import BlankingBeavers.Maximum
import BlankingBeavers.Six.Sweeps
import BlankingBeavers.Six.Bounds

/-!
A six-state blanker with first positive return strictly between the
decimal towers of heights 85 and 86. The seed configuration at t=22165
has 252 counter marks. Exactly 84 triple-removal rounds follow.
-/

namespace BusyBeaver.Blanking.Six.Ladder

/-- Consume the k zeros immediately to the left of the head. -/
theorem consume (k l : Nat) :
    Segment (P (zeros k l) 4) (walk k) (P l (row k)) := by
  induction k generalizing l with
  | zero => exact .nil _
  | succ k ih =>
    have h : zeros (k+1) l=zeros k (O l) := by rw [zeros_add]; rfl
    obtain ⟨m,pos,e⟩ := row_even k
    rw [h,walk,row,e,show 2*(2*m)+4=4*m+4 by omega]
    have a := ih (O l)
    rw [e] at a
    exact a.append (double l m pos)

/-- A leading sentinel, one zero, x counter marks, the k-zero gap, then
the scanned mark and four more marks to its right. -/
def stage (x k : Nat) := P (zeros k (ones x (O (I 0)))) 4

theorem seed : Segment (.blank A) 22165 (stage 252 4) := by
  have first := enter.append (consume 5 (I (I 0)))
  exact first.append (setup 126)

theorem round (x k : Nat) :
    Segment (stage (x+3) k) (cost k) (stage x (width k)) := by
  let l := ones x (O (I 0))
  have a := consume k (I (I (I l)))
  obtain ⟨m,_,e⟩ := row_even k
  rw [e] at a
  unfold stage cost width
  rw [e,show 3*(2*m)+21=6*m+21 by omega]
  exact a.append (triple l m)

theorem rounds (i x : Nat) (count : x+3*i=252) :
    Segment (.blank A) (clock i) (stage x (gap i)) := by
  induction i generalizing x with
  | zero =>
    rw [show x=252 by omega]
    exact seed
  | succ i ih =>
    exact (ih (x+3) (by omega)).append (round x (gap i))

theorem finish (k : Nat) : Clean machine B (stage 0 k) (tail k) := by
  have a := consume (k+1) (I 0)
  rw [zeros_add k 1] at a
  obtain ⟨m,_,e⟩ := row_even (k+1)
  rw [e] at a
  rw [tail,e]
  exact a.clean (wipe m)

private theorem full (i : Nat) (count : 3*i=252) :
    Clean machine B (.blank A) (total i) ∧ 1 < total i := by
  have a := (rounds i 0 (by omega)).clean (finish (gap i))
  refine ⟨a,?_⟩
  unfold total tail
  omega

theorem full_run : Clean machine B (.blank A) score := (full 84 (by decide)).1

theorem first_B : FirstIn machine B score :=
  full_run.first (full 84 (by decide)).2

/-- The exact step number of the first blank after step zero. -/
theorem cleans : CleansAt machine score := ⟨B,first_B⟩

/-- This is a lower bound for the maximum over all six-state binary tables. -/
theorem bound : tenTower 85 < BLB 6 (by decide) :=
  Nat.lt_of_lt_of_le lower ((BLB_spec _).2 _ ⟨machine,cleans⟩)

theorem result : CleansAt machine score ∧ tenTower 85 < score ∧ score < tenTower 86 :=
  ⟨cleans,lower,upper⟩

end BusyBeaver.Blanking.Six.Ladder
