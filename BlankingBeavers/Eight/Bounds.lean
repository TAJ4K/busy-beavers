import BlankingBeavers.Eight.Clock

/-!
Decimal tower estimates for the two eight-state blankers.
A single upper envelope covers all the phase lengths when each is
charged as if it were the longest phase.
-/
namespace BusyBeaver.Blanking.Eight

theorem gap_lower (i : Nat) : 4*tenTower i ≤ gap i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have a := Nat.pow_le_pow_right (by decide : 0<2) ih
    rw [Nat.pow_mul] at a
    have b := Nat.pow_le_pow_left (by decide : 10≤2^4) (tenTower i)
    rw [gap,width_eq,tenTower]
    omega

theorem towers (i : Nat) : i+1 ≤ tenTower i := by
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

private theorem duration_lower (i : Nat) : tenTower (i+1) < duration (i+1) := by
  have a := gap_lower (i+1)
  rw [gap,width] at a
  rw [duration,cost]
  omega

private theorem duration_mono {i j : Nat} (h : i≤j) : duration i≤duration j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [duration]; omega

private theorem extraCost (i : Nat) : cost (gap i+1) ≤ duration (i+2) := by
  have a : gap i + 1 ≤ gap (i+1) := by
    rw [gap,width_eq]
    have e : gap i < 2^(gap i) := Nat.lt_two_pow_self
    omega
  have b : width (gap i+1) ≤ width (gap (i+1)) := by
    rw [width_eq,width_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a)
  have sq := Nat.mul_le_mul b b
  have c := cost_eq (gap i+1)
  have d := cost_eq (gap (i+1))
  rw [duration]
  omega

def budget (i : Nat) := 22215+5*duration i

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
  have c := h (gap i)
  unfold budget at *
  rw [duration]
  exact ⟨by omega,by omega⟩

theorem budget_bound (i : Nat) :
    gap (i+1)+4 ≤ tenTower (i+2) ∧ budget (i+1)<tenTower (i+2) := by
  induction i with
  | zero => decide
  | succ i ih => exact budget_step _ _ ih.1 ih.2

private theorem after_bounds (i : Nat) :
    tenTower (i+1) ≤ after i ∧ after i+2 ≤ tenTower (i+2) ∧ i+2≤after i := by
  have a := gap_lower (i+1)
  have b := after_eq i
  have c := (budget_bound i).1
  have d := towers (i+1)
  have e : 10≤tenTower (i+1) := tower_mono (show 1≤i+1 by omega)
  exact ⟨by omega,by omega,by omega⟩

private theorem first_bounds :
    tenTower (base+1) ≤ first ∧ first+2 ≤ tenTower (base+2) ∧ base+2≤first := by
  have a := gap_lower (base+1)
  have b := first_eq
  have c := (budget_bound base).1
  have d := towers (base+1)
  exact ⟨by omega,by omega,by omega⟩

theorem lower : tenTower (third+1)<score := by
  have a := duration_lower third
  have h := score_eq
  omega

theorem upper : score<tenTower (third+2) := by
  have a := first_bounds.2.2
  have b : first+2≤second := by rw [second_def]; exact (after_bounds first).2.2
  have c : second+2≤third := by rw [third_def]; exact (after_bounds second).2.2
  have d := (budget_bound third).2
  unfold budget at d
  have e := extraCost base
  have f := duration_mono (show base≤third+1 by omega)
  have g := duration_mono (show base+2≤third+1 by omega)
  have h := duration_mono (show first+1≤third+1 by omega)
  have j := duration_mono (show second+1≤third+1 by omega)
  have k := score_eq
  omega

theorem small_lower : tenTower (smallSecond+1)<cleanScore := by
  have a := duration_lower smallSecond
  have h := cleanScore_eq
  omega

theorem small_upper : cleanScore<tenTower (smallSecond+2) := by
  have a : seed+2≤smallFirst := by rw [smallFirst_def]; exact (after_bounds seed).2.2
  have b : smallFirst+2≤smallSecond := by
    rw [smallSecond_def]; exact (after_bounds smallFirst).2.2
  have c := duration_mono (show seed+1≤smallSecond+1 by omega)
  have d := duration_mono (show smallFirst+1≤smallSecond+1 by omega)
  have e := (budget_bound smallSecond).2
  unfold budget at e
  have h := cleanScore_eq
  omega

theorem lower_nested :
    tenTower (tenTower (tenTower (tenTower 85))) < score := by
  have a : tenTower 85≤first := by
    have z := first_bounds.1
    rw [base_eq] at z
    exact z
  have b : tenTower (first+1)≤second := by
    rw [second_def]; exact (after_bounds _).1
  have c : tenTower (second+1)≤third := by
    rw [third_def]; exact (after_bounds _).1
  refine Nat.lt_of_le_of_lt (tower_mono ?_) lower
  refine Nat.le_succ_of_le (Nat.le_trans (tower_mono ?_) c)
  refine Nat.le_succ_of_le (Nat.le_trans (tower_mono ?_) b)
  exact Nat.le_succ_of_le a

theorem upper_nested :
    score < tenTower (tenTower (tenTower (tenTower 86))) := by
  have a : first+2≤tenTower 86 := by
    have z := first_bounds.2.1
    rw [base_eq] at z
    exact z
  have b : second+2≤tenTower (first+2) := by
    rw [second_def]; exact (after_bounds _).2.1
  have c : third+2≤tenTower (second+2) := by
    rw [third_def]; exact (after_bounds _).2.1
  exact Nat.lt_of_lt_of_le upper
    (tower_mono (Nat.le_trans c (tower_mono (Nat.le_trans b (tower_mono a)))))

theorem small_lower_nested :
    tenTower (tenTower (tenTower 10))<cleanScore := by
  have a : tenTower 10≤smallFirst := by
    have z := (after_bounds seed).1
    rw [←smallFirst_def,seed_eq] at z
    exact z
  have b : tenTower (smallFirst+1)≤smallSecond := by
    rw [smallSecond_def]; exact (after_bounds _).1
  exact Nat.lt_of_le_of_lt
    (tower_mono (Nat.le_succ_of_le (Nat.le_trans (tower_mono (Nat.le_succ_of_le a)) b)))
    small_lower

theorem small_upper_nested :
    cleanScore<tenTower (tenTower (tenTower 11)) := by
  have a : smallFirst+2≤tenTower 11 := by
    have z := (after_bounds seed).2.1
    rw [←smallFirst_def,seed_eq] at z
    exact z
  have b : smallSecond+2≤tenTower (smallFirst+2) := by
    rw [smallSecond_def]; exact (after_bounds _).2.1
  exact Nat.lt_of_lt_of_le small_upper (tower_mono (Nat.le_trans b (tower_mono a)))

end BusyBeaver.Blanking.Eight
