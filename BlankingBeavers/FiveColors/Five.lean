import BlankingBeavers.FiveColors.Check
import BlankingBeavers.FiveColors.Max
import BlankingBeavers.FiveColors.Tape

/-!
A long blanking computation on two states and five colors. The table
`1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB` has exactly one positive blank time.
The maximum is taken over total tables with a fixed start in state A.
-/

namespace BusyBeaver.BlankFiveColors.Five
open Q

theorem endpoint_run : Goes machine (blank A) steps (blank B) :=
  certificate

theorem first : CleansAt machine steps :=
  cleans (x:=2) rfl (by decide) endpoint_run (by decide)

/-- Absolute tape semantics. The second blank is also the last one. -/
theorem only (n : Nat) : (∀ i, (trace machine n).tape i = 0) ↔ n=0 ∨ n=steps :=
  sole_return (x:=2) rfl (by decide) endpoint_run (by decide) n

theorem lower : steps ≤ BLB 5 := (BLB_spec 5).2 machine steps first

set_option exponentiation.threshold 10000 in
theorem magnitude : 137 * 10^7420 < steps ∧ steps < 138 * 10^7420 := by decide +kernel

set_option exponentiation.threshold 10000 in
theorem bound : 10^7422 < BLB 5 :=
  Nat.lt_of_lt_of_le (by decide +kernel : 10^7422 < steps) lower

#print axioms first
#print axioms only
#print axioms bound

end BusyBeaver.BlankFiveColors.Five
