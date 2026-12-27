import BlankingBeavers.FiveColors.Five

namespace BusyBeaver.BlankFiveColors.Five

def Prime (p : Nat) : Prop := 2≤p ∧ ∀ d : Nat, d ∣ p → d=1 ∨ d=p

def Once (p t : Nat) : Prop := Prime p ∧ p ∣ t ∧ ¬ p^2 ∣ t

private theorem trial {p m : Nat} (lo : 2≤p) (cut : p<m*m)
    (check : ∀ d : Fin m, d.val ∣ p → d.val=1) : Prime p := by
  refine ⟨lo,?_⟩
  intro d div
  by_cases lt : d<m
  · exact .inl (check ⟨d,lt⟩ div)
  obtain ⟨k,h⟩ := div
  have small : k<m := by
    by_cases u : k<m
    · exact u
    have le := Nat.mul_le_mul (show m≤d by omega) (show m≤k by omega)
    omega
  have one : k=1 := check ⟨k,small⟩ ⟨d,h.trans (Nat.mul_comm _ _)⟩
  exact .inr (by simpa [one] using h.symm)

private theorem once {p t r : Nat} (rem : t % p^2 = r) (h : Prime p)
    (mult : p ∣ r) (nz : r ≠ 0) : Once p t := by
  refine ⟨h,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd t
        (show p ∣ p^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _),rem]
    exact Nat.dvd_iff_mod_eq_zero.mp mult
  · rwa [Nat.dvd_iff_mod_eq_zero,rem]

set_option maxRecDepth 8192

theorem factors :
    Once 3 steps ∧ Once 7 steps ∧ Once 79 steps ∧ Once 18917 steps ∧ Once 31873 steps := by
  exact ⟨
    once (p:=3) (r:=3) (by decide +kernel) (trial (m:=2) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=7) (r:=14) (by decide +kernel) (trial (m:=3) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=79) (r:=5372) (by decide +kernel) (trial (m:=9) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=18917) (r:=342624704) (by decide +kernel) (trial (m:=138) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=31873) (r:=316690128) (by decide +kernel) (trial (m:=179) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide)⟩

end BusyBeaver.BlankFiveColors.Five
