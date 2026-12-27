import BlankingBeavers.Six.Table
import BlankingBeavers.Six.Normal
import BlankingBeavers.Prefix

/-!
Small checks on the transition table, first visits and the first complete round.
-/

namespace BusyBeaver.Blanking.Six.Ladder

/-- The table entry about to be used after k steps. -/
def entry (k : Nat) : Option (Fin 6 × Bool) :=
  (prefixView normalized (.blank A) k).map fun v => (v.state,v.scan)

theorem first_visits :
    (List.range 11).map (fun k => (entry k).map Prod.fst) =
      [some A, some B, some C, some D, some A, some B,
       some E, some E, some D, some A, some F] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- All twelve state-symbol combinations occur within the first 39 steps. -/
theorem every_entry : ∀ (q : Fin 6) (b : Bool),
    (q,b) ∈ (List.range 39).filterMap entry := by decide +kernel

theorem first_round : Segment (.blank A) 27762 (stage 249 128) :=
  rounds 1 249 (by decide)

end BusyBeaver.Blanking.Six.Ladder
