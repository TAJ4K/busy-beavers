import BlankingBeavers.Eight.Digits

/-!
Check small prime factors by trial division through the integer square root.
The residues modulo p² then certify multiplicity exactly one.
-/

namespace BusyBeaver.Blanking.Eight.Arithmetic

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

private theorem mainCheck {t : Nat}
    (r0 : t%2^2=2)
    (r1 : t%7^2=21)
    (r2 : t%137^2=12878)
    (r3 : t%9631^2=85407708) :
    Once 2 t ∧ Once 7 t ∧ Once 137 t ∧ Once 9631 t := by
  exact ⟨
    once (p:=2) r0 (trial (m:=2) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=7) r1 (trial (m:=3) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=137) r2 (trial (m:=12) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=9631) r3 (trial (m:=99) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide)⟩

theorem main_primes :
    Once 2 score ∧ Once 7 score ∧ Once 137 score ∧ Once 9631 score := by
  obtain ⟨r0,r1,r2,r3,_⟩ := main_factors
  exact mainCheck r0 r1 r2 r3

private theorem cleanCheck {t : Nat}
    (r0 : t%2^2=2)
    (r1 : t%3^2=3)
    (r2 : t%23^2=207)
    (r3 : t%45259^2=1060735183)
    (r4 : t%112061^2=10316671843) :
    Once 2 t ∧ Once 3 t ∧ Once 23 t ∧ Once 45259 t ∧ Once 112061 t := by
  exact ⟨
    once (p:=2) r0 (trial (m:=2) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=3) r1 (trial (m:=2) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=23) r2 (trial (m:=5) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=45259) r3 (trial (m:=213) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide),
    once (p:=112061) r4 (trial (m:=335) (by decide) (by decide)
      (by decide +kernel)) (by decide) (by decide)⟩

theorem clean_primes :
    Once 2 cleanScore ∧ Once 3 cleanScore ∧ Once 23 cleanScore ∧ Once 45259 cleanScore ∧ Once 112061 cleanScore := by
  obtain ⟨r0,r1,r2,r3,r4,_⟩ := clean_factors
  exact cleanCheck r0 r1 r2 r3 r4

end BusyBeaver.Blanking.Eight.Arithmetic
