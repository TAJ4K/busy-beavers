import BlankingBeavers.Eight.Sweeps
import BlankingBeavers.Eight.Clock

namespace BusyBeaver.Blanking.Eight
variable {flag : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem strongH : machine false H false=some (B,false,true) := by decide
theorem smallH : machine true H false=some (B,true,true) := by decide
theorem strongG : machine false G true=some (D,false,false) := by decide

macro "e_init" : tactic => `(tactic| (
  first
  | e_step
  | (
    first
    | refine right strongH ?_ ?_
    | refine rightEnd strongH ?_ ?_
    | refine right smallH ?_ ?_
    | refine rightEnd smallH ?_ ?_
    | refine left strongG ?_ ?_
    | refine leftStart strongG ?_ ?_
    · e_ink)))

theorem enter :
    Segment false (.blank A) 57 (P (zeros 5 (I (I (O (O (I 0)))))) 4) := by
  apply Trip.start
  unfold View.blank P
  refine leftStart (r:=0) A0 ?_ ?_
  · e_ink
  iterate 56 e_init
  exact Trip.finish (by omega)

theorem enterSmall :
    Segment true (.blank A) 19 (P (zeros 2 (I (I 0))) 4) := by
  apply Trip.start
  unfold View.blank P
  refine leftStart (r:=0) A0 ?_ ?_
  · e_ink
  iterate 18 e_init
  exact Trip.finish (by omega)

theorem enterAgain :
    Segment false (.blank D) 42 (P (zeros 5 (I (I 0))) 4) := by
  apply Trip.start
  unfold View.blank P
  iterate 42 e_init
  exact Trip.finish (by omega)

end BusyBeaver.Blanking.Eight
