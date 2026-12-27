import BlankingBeavers.Seven.Checks
import BlankingBeavers.Seven.Post
import BlankingBeavers.Seven.Factors

/-!
A seven-state binary blanker. The tower bracket is exact at both levels.
See BlankingBeavers.Seven.Table for the two-way infinite tape and both tables.
-/

namespace BusyBeaver.Blanking.Seven

theorem certificate :
    render normalized = "1RB0LE_1LC0RC_1RG1LD_1LA0LF_0LF1LE_0LC0LD_1RG1RD" ∧
    FirstIn normalized D score ∧
    (∀ t : Nat, 0 < t → (Returns normalized (.blank A) t ↔ t = score)) ∧
    first = (2^131-5)/3 ∧ second = (gap (first+1)-5)/3 ∧
    tenTower (second+1) < score ∧ score < tenTower (second+2) ∧
    tenTower (tenTower 907419645122502569235665619818048563882) < score ∧
    score < tenTower (tenTower 907419645122502569235665619818048563883) ∧
    score ≤ BLB 7 (by decide) ∧
    score % 10^100 =
      5090436247139358513561534326082924496035538927707015292712775599704388833432503622631489420196215895 ∧
    score % 2 = 1 ∧ Multiplicity 3 4 score ∧ Multiplicity 5 1 score ∧
    Multiplicity 23 1 score := by
  have nested := (nested_height _).mpr rfl
  exact ⟨normalized_string,first_D,normalized_only,first_def,rfl,
    lower,upper,nested.1,nested.2,(BLB_spec _).2 _ ⟨normalized,normalized_cleans⟩,
    score_digits,prime_factors⟩

#print axioms certificate
#print axioms numeric_bound
#print axioms exact_height
#print axioms nested_height
#print axioms normalized_result
#print axioms normalized_endpoint
#print axioms normalized_post
#print axioms normalized_tape
#print axioms normalized_only
#print axioms table_string
#print axioms result
#print axioms only
#print axioms first_visits
#print axioms every_entry
#print axioms first_round
#print axioms cost_128
#print axioms score_residue
#print axioms score_digits
#print axioms score_factors
#print axioms prime_factors

end BusyBeaver.Blanking.Seven
