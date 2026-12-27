import BlankingBeavers.Seven.Clock

/-!
The height of the final decimal tower is itself bracketed sharply
by decimal towers with consecutive heights.
-/
namespace BusyBeaver.Blanking.Seven

theorem gap_lower (i : Nat) : 4*tenTower i ≤ gap i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have a := Nat.pow_le_pow_right (by decide : 0<2) ih
    rw [Nat.pow_mul] at a
    have b := Nat.pow_le_pow_left (by decide : 10≤2^4) (tenTower i)
    rw [gap,width_eq,tenTower]
    omega

private theorem towers (i : Nat) : i+1 ≤ tenTower i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : tenTower i < 2^(tenTower i) := Nat.lt_two_pow_self
    have g := Nat.pow_le_pow_left (by decide : 2≤10) (tenTower i)
    rw [tenTower]
    omega

theorem tower_mono {i j : Nat} (h : i≤j) : tenTower i ≤ tenTower j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have a : tenTower j < 2^(tenTower j) := Nat.lt_two_pow_self
    have b := Nat.pow_le_pow_left (by decide : 2≤10) (tenTower j)
    rw [tenTower]
    omega

theorem second_lower : tenTower (first+1) ≤ second := by
  have a := gap_lower (first+1)
  have b := second_eq
  have h := towers (first+1)
  have g : 3≤first := by rw [initial]; decide
  omega

theorem lower : tenTower (second+1) < score := by
  have a := gap_lower (second+1)
  rw [gap,width] at a
  rw [score_eq,duration.eq_2 second]
  unfold cost
  omega

theorem lower_nested : tenTower (tenTower (first+1)) < score :=
  Nat.lt_of_le_of_lt (tower_mono (Nat.le_trans second_lower (Nat.le_succ _))) lower

/-- Allow enough room for both countdowns, each charged at the cost of the longer. -/
private def budget (i : Nat) := 5698+cost 128+2*duration i

private theorem budget_step (i z : Nat) (hk : gap i+4≤z) (ht : budget i<z) :
    gap (i+1)+4≤10^z ∧ budget (i+1)<10^z := by
  have p : 10000*10^(gap i) ≤ 10^z := by
    rw [Nat.add_comm] at hk
    have h := Nat.pow_le_pow_right (by decide : 0<10) hk
    rw [Nat.pow_add] at h
    exact h
  have q : gap (i+1) ≤ 8*10^(gap i) := by
    rw [gap,width_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have r : gap (i+1)*gap (i+1) ≤ 64*10^(gap i) := by
    rw [gap,width_eq,Nat.mul_mul_mul_comm,←Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2*2≤10) _)
  have h (x : Nat) : 8*x+1≤10^x := by
    induction x with
    | zero => decide
    | succ x ih => rw [Nat.pow_succ]; omega
  have a := h z
  have b : 3*cost (gap i)=gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11 :=
    cost_eq (gap i)
  unfold budget at *
  rw [duration]
  exact ⟨by omega,by omega⟩

private theorem budget_bound (i : Nat) :
    gap (i+2)+4 ≤ tenTower (i+3) ∧ budget (i+2)<tenTower (i+3) := by
  induction i with
  | zero =>
    have h : 10^100 ≤ tenTower 3 := by
      rw [tenTower]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have a := cost_eq 128
    rw [width_eq] at a
    have b : gap 2=8*2^128 := by rw [gap,width_eq]; rfl
    have c : budget 2=5698+cost 128+2*(5597+cost 128) := by
      rw [budget,duration,duration,show gap 1=128 from rfl,show duration 0+cost (gap 0)=5597 from rfl]
    change gap 2+4≤tenTower 3 ∧ budget 2<tenTower 3
    omega
  | succ i ih => exact budget_step _ _ ih.1 ih.2

private theorem budget_upper (j : Nat) (p : 1≤j) :
    gap (j+1)+4 ≤ tenTower (j+2) ∧ budget (j+1)<tenTower (j+2) := by
  cases j with
  | zero => omega
  | succ i => exact budget_bound i

private theorem duration_mono {i j : Nat} (h : i≤j) : duration i≤duration j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [duration]; omega

theorem upper : score < tenTower (second+2) := by
  have a := second_lower
  have b := towers (first+1)
  have c := duration_mono (show first+1≤second+1 by omega)
  have d := (budget_upper second (by omega)).2
  rw [score_eq]
  unfold budget at d
  omega

theorem second_upper : second+2 ≤ tenTower (first+2) := by
  have e := (budget_upper first (by rw [initial]; decide)).1
  have h := second_eq
  omega

theorem upper_nested : score < tenTower (tenTower (first+2)) :=
  Nat.lt_of_lt_of_le upper (tower_mono second_upper)

end BusyBeaver.Blanking.Seven
