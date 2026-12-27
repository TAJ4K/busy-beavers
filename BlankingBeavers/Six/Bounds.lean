import BlankingBeavers.Six.Clock

namespace BusyBeaver.Blanking.Six.Ladder

theorem gap_lower (i : Nat) : 4*tenTower i ≤ gap i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have a := Nat.pow_le_pow_right (by decide : 0<2) ih
    rw [Nat.pow_mul] at a
    have b := Nat.pow_le_pow_left (by decide : 10≤2^4) (tenTower i)
    rw [gap,width_eq,tenTower]
    omega

theorem total_lower (i : Nat) : tenTower (i+1) < total i := by
  have b := gap_lower (i+1)
  rw [gap] at b
  have a := width_succ (gap i)
  unfold width at *
  rw [total,tail]
  omega

set_option maxHeartbeats 1000000 in
private theorem advance (i z : Nat) (hk : gap i+4 ≤ z) (ht : clock i ≤ z) :
    gap (i+1)+4 ≤ 10^z ∧ clock (i+1) ≤ 10^z ∧ total i < 10^z := by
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
  have b := clock_eq i
  have c := total_eq i
  exact ⟨by omega,by omega,by omega⟩

theorem total_upper (i : Nat) : total (i+1)<tenTower (i+3) := by
  have bound (j : Nat) : gap (j+1)+4≤tenTower (j+2) ∧ clock (j+1)≤tenTower (j+2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      obtain ⟨a,b,_⟩ := advance _ _ ih.1 ih.2
      exact ⟨a,b⟩
  exact (advance _ _ (bound i).1 (bound i).2).2.2

theorem lower : tenTower 85 < score := total_lower 84

theorem upper : score < tenTower 86 := total_upper 83

end BusyBeaver.Blanking.Six.Ladder
