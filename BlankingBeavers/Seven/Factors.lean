import BlankingBeavers.Seven.Arithmetic

/-!
Certify primality as well as the multiplicity of three divisors.
-/

namespace BusyBeaver.Blanking.Seven

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Multiplicity (p k t : Nat) : Prop := Prime p ∧ p^k ∣ t ∧ ¬p^(k+1) ∣ t

private theorem prime {p : Nat} (lo : 2 ≤ p)
    (check : ∀ d : Fin p, d.val ∣ p → d.val = 1) : Prime p := by
  refine ⟨lo,?_⟩
  intro d h
  have bound := Nat.le_of_dvd (by omega : 0 < p) h
  rcases Nat.lt_or_eq_of_le bound with lt | eq
  · exact .inl (check ⟨d,lt⟩ h)
  · exact .inr eq

private theorem exact_power {p k t r : Nat} (rem : t % p^(k+1) = r) (h : Prime p)
    (mult : p^k ∣ r) (nz : r ≠ 0) : Multiplicity p k t := by
  refine ⟨h,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd t
        (show p^k ∣ p^(k+1) by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _),rem]
    exact Nat.dvd_iff_mod_eq_zero.mp mult
  · rwa [Nat.dvd_iff_mod_eq_zero,rem]

private theorem three {t : Nat}
    (h : t%2=1 ∧ t%3^5=81 ∧ t%5^2=20 ∧ t%23^2=391 ∧ 9315 ∣ t) :
    t%2=1 ∧ Multiplicity 3 4 t ∧ Multiplicity 5 1 t ∧
    Multiplicity 23 1 t := by
  obtain ⟨odd,a,b,c,_⟩ := h
  exact ⟨odd,
    exact_power (p:=3) (k:=4) a (prime (by decide) (by decide)) (by decide) (by decide),
    exact_power (p:=5) (k:=1) b (prime (by decide) (by decide)) (by decide) (by decide),
    exact_power (p:=23) (k:=1) c (prime (by decide) (by decide)) (by decide) (by decide)⟩

theorem prime_factors :
    score%2=1 ∧ Multiplicity 3 4 score ∧ Multiplicity 5 1 score ∧
    Multiplicity 23 1 score := three score_factors

end BusyBeaver.Blanking.Seven
