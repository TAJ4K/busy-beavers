import BlankingBeavers.Six.Arithmetic

/-!
Certify primality as well as the multiplicity of four divisors.
-/

namespace BusyBeaver.Blanking.Six.Ladder

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def OccursOnce (p t : Nat) : Prop := Prime p ∧ p ∣ t ∧ ¬p^2 ∣ t

private theorem prime {p : Nat} (lo : 2 ≤ p)
    (check : ∀ d : Fin p, d.val ∣ p → d.val = 1) : Prime p := by
  refine ⟨lo,?_⟩
  intro d h
  have bound := Nat.le_of_dvd (by omega : 0 < p) h
  rcases Nat.lt_or_eq_of_le bound with lt | eq
  · exact .inl (check ⟨d,lt⟩ h)
  · exact .inr eq

private theorem simple {p t r : Nat} (rem : t % p^2 = r) (h : Prime p)
    (mult : p ∣ r) (nz : r ≠ 0) : OccursOnce p t := by
  refine ⟨h,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd t
        (show p ∣ p^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _),rem]
    exact Nat.dvd_iff_mod_eq_zero.mp mult
  · rwa [Nat.dvd_iff_mod_eq_zero,rem]

theorem prime_factors :
    score%2=1 ∧ OccursOnce 7 score ∧ OccursOnce 11 score ∧
    OccursOnce 13 score ∧ OccursOnce 67 score := by
  obtain ⟨odd,a,b,c,d,_⟩ := score_factors
  exact ⟨odd,
    simple a (prime (by decide) (by decide)) (by decide) (by decide),
    simple b (prime (by decide) (by decide)) (by decide) (by decide),
    simple c (prime (by decide) (by decide)) (by decide) (by decide),
    simple d (prime (by decide) (by decide)) (by decide) (by decide)⟩

end BusyBeaver.Blanking.Six.Ladder
