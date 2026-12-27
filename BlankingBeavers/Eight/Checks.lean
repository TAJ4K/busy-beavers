import BlankingBeavers.Eight.Normal

/-!
Finite transition coverage, first visit order and early checkpoints.
-/
namespace BusyBeaver.Blanking.Eight

def entry (M : Machine 8) (k : Nat) : Option (Fin 8 × Bool) :=
  (prefixView M (.blank A) k).map fun v => (v.state,v.scan)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem first_visits :
    (List.range 25).map (fun k => (entry normalized k).map Prod.fst) =
      [some A, some B, some C, some B, some C, some D,
       some A, some B, some E, some F, some D, some G,
       some D, some G, some E, some B, some C, some D,
       some A, some B, some E, some F, some D, some A,
       some H] := by decide +kernel

theorem cleaner_visits :
    (List.range 16).map (fun k => (entry normalizedHalt k).map Prod.fst) =
      [some A, some B, some C, some B, some C, some D,
       some A, some B, some E, some D, some F, some D,
       some A, some G, some F, some H] := by decide +kernel

/-- All sixteen entries occur in the first 32 transitions. -/
theorem all_entries : ∀ (q : Fin 8) (b : Bool),
    (q,b) ∈ (List.range 32).filterMap (entry normalized) := by decide +kernel

/-- All fifteen working entries occur in the first 23 transitions.
The isolated H1 erasure is the only entry left. -/
theorem working_entries : ∀ (q : Fin 8) (b : Bool),
    (q,b) ∈ (List.range 23).filterMap (entry normalizedHalt) ↔ ¬(q=H ∧ b=true) := by
  decide +kernel

theorem first_round :
    Segment false (.blank A) 27776 (stage (I (O (I 0))) 249 128) :=
  start.append (round _ 249 4)

theorem cleaner_round :
    Segment true (.blank A) 6007 (stage (I 0) 25 128) :=
  startSmall.append (round _ 25 4)

end BusyBeaver.Blanking.Eight
