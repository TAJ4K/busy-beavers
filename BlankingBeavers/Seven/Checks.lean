import BlankingBeavers.Seven.Table
import BlankingBeavers.Seven.Normal
import BlankingBeavers.Prefix

/-!
Small checks on the transition table, first visits and the first complete round.
-/

namespace BusyBeaver.Blanking.Seven

/-- The table entry about to be used after k steps. -/
def entry (k : Nat) : Option (Fin 7 × Bool) :=
  (prefixView normalized (.blank A) k).map fun v => (v.state,v.scan)

theorem first_visits :
    (List.range 13).map (fun k => (entry k).map Prod.fst) =
      [some A, some B, some C, some D, some A, some B,
       some C, some D, some A, some E, some F, some C, some G] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- All fourteen state-symbol combinations occur within the first 35 steps. -/
theorem every_entry : ∀ (q : Fin 7) (b : Bool),
    (q,b) ∈ (List.range 35).filterMap entry := by decide +kernel

theorem first_round : Segment (.blank A) 5657 (stage 1 1 128) :=
  start.append (round 1 1 4)

theorem cost_128 : cost 128 =
    2470231237062745502369514346852008700872481931802366207216135455694934244677081 := by
  have h := cost_eq 128
  rw [width_eq] at h
  omega

end BusyBeaver.Blanking.Seven
