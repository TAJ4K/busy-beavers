import BlankingBeavers.Eight.Checks
import BlankingBeavers.Eight.Post
import BlankingBeavers.Eight.Cleaner
import BlankingBeavers.Eight.Factors

/-!
Two certificates for eight-state binary programs. The larger table returns
to blank twice and runs forever. The cleaner halts on its first positive
blank, with the final erasure counted as a step.
-/

namespace BusyBeaver.Blanking.Eight
open Arithmetic (Once)

theorem certificate :
    render normalized = "1RB0LH_1LC0RE_0LD1LB_1LA0LG_1RF0RB_1RF1RD_0LE0LD_0LG1LH" ∧
    FirstIn normalized B score ∧ base=84 ∧
    tenTower 85<sixClock base-1 ∧ sixClock base-1<tenTower 86 ∧
    (∀ t, 0<t → (Returns normalized (.blank A) t ↔
      t=score ∨ t=score+(sixClock base-1))) ∧
    tenTower (third+1)<score ∧ score<tenTower (third+2) ∧
    fourTower 85<score ∧ score<fourTower 86 ∧ score≤BLB 8 (by decide) ∧
    score % 10^100 =
      1395238303351678632390723050573798691890530275514457390802602664298155069880266865618450633820283686 ∧
    Once 2 score ∧ Once 7 score ∧ Once 137 score ∧ Once 9631 score :=
  ⟨normalized_string,first_B,base_eq,delay_size.1,delay_size.2,normalized_only,
   lower,upper,lower_nested,upper_nested,
   (BLB_spec _).2 _ ⟨normalized,normalized_cleans⟩,Arithmetic.main_digits,Arithmetic.main_primes⟩

theorem cleaner_certificate :
    renderProgram cleaner = "1RB0LG_1LC0RE_1LD1LB_1LA0LF_1RE1RD_0LH0LD_0LF1LG_1RE0RZ" ∧
    StrictHalt cleaner cleanScore ∧
    tenTower (smallSecond+1)<cleanScore ∧ cleanScore<tenTower (smallSecond+2) ∧
    tripleTower 10<cleanScore ∧ cleanScore<tripleTower 11 ∧
    (∀ strict : Bool, cleanScore ≤ BBclean 8 strict) ∧
    cleanScore % 10^100 =
      726542028826011544062871558482327108502198531531226999632021066669577143287664093250019310425417834 ∧
    Once 2 cleanScore ∧ Once 3 cleanScore ∧ Once 23 cleanScore ∧
    Once 45259 cleanScore ∧ Once 112061 cleanScore :=
  ⟨cleaner_string,strict_halt,small_lower,small_upper,small_lower_nested,small_upper_nested,
   cleaner_maximum,Arithmetic.clean_digits,Arithmetic.clean_primes⟩

#print axioms certificate
#print axioms cleaner_certificate
#print axioms bound
#print axioms cleaner_bound
#print axioms clean_lt_main
#print axioms exact_height
#print axioms nested_height
#print axioms exact_clean_height
#print axioms nested_clean_height
#print axioms normalized_endpoint
#print axioms normalized_second_endpoint
#print axioms normalized_post
#print axioms normalized_tape
#print axioms delay_size
#print axioms normalized_only
#print axioms delay_lower
#print axioms delay_upper
#print axioms strong_string
#print axioms short_string
#print axioms normalized_short_string
#print axioms small_result
#print axioms haltEndpoint
#print axioms lastWrite
#print axioms cleaner_result
#print axioms first_visits
#print axioms cleaner_visits
#print axioms all_entries
#print axioms working_entries
#print axioms first_round
#print axioms cleaner_round
#print axioms Arithmetic.main_mod
#print axioms Arithmetic.clean_mod
#print axioms Arithmetic.main_digits
#print axioms Arithmetic.clean_digits
#print axioms Arithmetic.main_suffix
#print axioms Arithmetic.clean_suffix
#print axioms Arithmetic.main_factors
#print axioms Arithmetic.clean_factors
#print axioms Arithmetic.main_primes
#print axioms Arithmetic.clean_primes

end BusyBeaver.Blanking.Eight
