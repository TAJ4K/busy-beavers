import BlankingBeavers.Six.Checks
import BlankingBeavers.Six.Post
import BlankingBeavers.Six.Factors

/-!
The six-state blanker and its exact first and only positive return.
All statements below use the executable machine of BlankingBeavers.Six.Table.
-/

namespace BusyBeaver.Blanking.Six.Ladder

theorem certificate :
    render normalized = "1RB0LF_1LC0RE_0LE0LD_1LA0LC_1RE1RD_0LC1LF" ∧
    FirstIn normalized D score ∧
    (∀ t : Nat, 0 < t → (Returns normalized (.blank A) t ↔ t = score)) ∧
    tenTower 85 < score ∧ score < tenTower 86 ∧ score ≤ BLB 6 (by decide) ∧
    score % 10^100 =
      4685179799532386275478966957648804020514991483801661884206201000951477482918650347870445050829762077 ∧
    score % 2 = 1 ∧ OccursOnce 7 score ∧ OccursOnce 11 score ∧
    OccursOnce 13 score ∧ OccursOnce 67 score :=
  ⟨normalized_string,first_D,normalized_only,lower,upper,
   (BLB_spec _).2 _ ⟨normalized,normalized_cleans⟩,score_digits,prime_factors⟩

#print axioms certificate
#print axioms bound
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
#print axioms score_residue
#print axioms score_digits
#print axioms score_factors
#print axioms prime_factors

end BusyBeaver.Blanking.Six.Ladder
