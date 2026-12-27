import BlankingBeavers.Eight.Sum

/-!
The last hundred digits and exact factors of both eight-state scores.
-/

namespace BusyBeaver.Blanking.Eight.Arithmetic
section

theorem main_digits :
    score%10^100=1395238303351678632390723050573798691890530275514457390802602664298155069880266865618450633820283686 := by
  rw [←Nat.mod_mod_of_dvd score (show 10^100 ∣ Z by decide),main_mod]
  decide

theorem main_factors :
    score%2^2=2 ∧
    score%7^2=21 ∧
    score%137^2=12878 ∧
    score%9631^2=85407708 ∧ 18472258 ∣ score := by
  have aux (k : Nat) (h : k ∣ Z) : score%k=large%k := by
    rw [← Nat.mod_mod_of_dvd score h,main_mod]
  rw [Nat.dvd_iff_mod_eq_zero,aux (2^2) (by decide),
    aux (7^2) (by decide),
    aux (137^2) (by decide),
    aux (9631^2) (by decide),
    aux 18472258 (by decide)]
  decide

theorem clean_digits :
    cleanScore%10^100=726542028826011544062871558482327108502198531531226999632021066669577143287664093250019310425417834 := by
  rw [←Nat.mod_mod_of_dvd cleanScore (show 10^100 ∣ Z by decide),clean_mod]
  decide

theorem clean_factors :
    cleanScore%2^2=2 ∧
    cleanScore%3^2=3 ∧
    cleanScore%23^2=207 ∧
    cleanScore%45259^2=1060735183 ∧
    cleanScore%112061^2=10316671843 ∧ 699904094262 ∣ cleanScore := by
  have aux (k : Nat) (h : k ∣ Z) : cleanScore%k=small%k := by
    rw [← Nat.mod_mod_of_dvd cleanScore h,clean_mod]
  rw [Nat.dvd_iff_mod_eq_zero,aux (2^2) (by decide),
    aux (3^2) (by decide),
    aux (23^2) (by decide),
    aux (45259^2) (by decide),
    aux (112061^2) (by decide),
    aux 699904094262 (by decide)]
  decide

end
/-- Pad the decimal residue to 100 columns by prepending and removing a one. -/
def suffix100 (t : Nat) := (toString (10^100 + t % 10^100)).drop 1

set_option maxRecDepth 8192 in
theorem main_suffix :
    suffix100 score =
      "1395238303351678632390723050573798691890530275514457390802602664298155069880266865618450633820283686" := by
  rw [suffix100,main_digits]
  decide +kernel

set_option maxRecDepth 8192 in
theorem clean_suffix :
    suffix100 cleanScore =
      "0726542028826011544062871558482327108502198531531226999632021066669577143287664093250019310425417834" := by
  rw [suffix100,clean_digits]
  decide +kernel

end BusyBeaver.Blanking.Eight.Arithmetic
