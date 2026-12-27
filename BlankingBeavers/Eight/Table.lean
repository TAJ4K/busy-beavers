import BlankingBeavers.Model

namespace BusyBeaver
namespace Blanking
namespace Eight

abbrev A : Fin 8 := 0
abbrev B : Fin 8 := 1
abbrev C : Fin 8 := 2
abbrev D : Fin 8 := 3
abbrev E : Fin 8 := 4
abbrev F : Fin 8 := 5
abbrev G : Fin 8 := 6
abbrev H : Fin 8 := 7

/-- Each row gives the actions for reading zero, then one.
An action lists the next state, the write bit and the move direction
(true means right). The two sweep tables start by moving left. -/
def strongRow (q : Fin 8) : (Fin 8 × Bool × Bool) × (Fin 8 × Bool × Bool) :=
  match q.val with
  | 0 => ((D,true,false),  (E,false,true))
  | 1 => ((A,true,true),   (F,false,true))
  | 2 => ((C,true,false),  (B,true,false))
  | 3 => ((H,true,true),   (G,false,false))
  | 4 => ((F,false,true),  (E,true,true))
  | 5 => ((G,false,true),  (B,false,true))
  | 6 => ((C,true,false),  (D,false,false))
  | _ => ((B,false,true),  (D,true,true))

def strong : Machine 8 := fun q b => some (if b then (strongRow q).2 else (strongRow q).1)

def shortRow (q : Fin 8) : (Fin 8 × Bool × Bool) × (Fin 8 × Bool × Bool) :=
  match q.val with
  | 0 => ((D,true,false),  (E,false,true))
  | 1 => ((A,true,true),   (F,false,true))
  | 2 => ((C,true,false),  (B,true,false))
  | 3 => ((H,true,true),   (C,false,false))
  | 4 => ((F,false,true),  (E,true,true))
  | 5 => ((G,false,true),  (B,false,true))
  | 6 => ((C,true,false),  (B,false,false))
  | _ => ((B,true,true),   (D,true,true))

def short : Machine 8 := fun q b => some (if b then (shortRow q).2 else (shortRow q).1)

/-- Withhold the final G1 action throughout the proof of the short run. -/
def haltTable : Machine 8 := fun q b =>
  if q=G ∧ b then none else short q b

/-- Reflect and number states in order of first visit. -/
def normalizedRow (q : Fin 8) : (Fin 8 × Bool × Bool) × (Fin 8 × Bool × Bool) :=
  match q.val with
  | 0 => ((B,true,true),   (H,false,false))
  | 1 => ((C,true,false),  (E,false,true))
  | 2 => ((D,false,false), (B,true,false))
  | 3 => ((A,true,false),  (G,false,false))
  | 4 => ((F,true,true),   (B,false,true))
  | 5 => ((F,true,true),   (D,true,true))
  | 6 => ((E,false,false), (D,false,false))
  | _ => ((G,false,false), (H,true,false))

def normalized : Machine 8 := fun q b => some (if b then (normalizedRow q).2 else (normalizedRow q).1)

def normalizedShortRow (q : Fin 8) : (Fin 8 × Bool × Bool) × (Fin 8 × Bool × Bool) :=
  match q.val with
  | 0 => ((B,true,true),   (G,false,false))
  | 1 => ((C,true,false),  (E,false,true))
  | 2 => ((D,true,false),  (B,true,false))
  | 3 => ((A,true,false),  (F,false,false))
  | 4 => ((E,true,true),   (D,true,true))
  | 5 => ((H,false,false), (D,false,false))
  | 6 => ((F,false,false), (G,true,false))
  | _ => ((E,true,true),   (D,false,true))

def normalizedShort : Machine 8 := fun q b => some (if b then (normalizedShortRow q).2 else (normalizedShortRow q).1)

/-- Working actions only. The halting version uses 0RZ at H1. -/
def normalizedHalt : Machine 8 := fun q b =>
  if q=H ∧ b then none else normalizedShort q b

/-- Check the executable table against the conventional text notation. -/
def render (M : Machine 8) : String :=
  let label (q : Fin 8) := Char.ofNat ('A'.toNat + q.val)
  let action := fun q b => match M q b with
    | none => "---"
    | some (p,w,d) => String.mk [if w then '1' else '0',if d then 'R' else 'L',label p]
  String.intercalate "_" ([A,B,C,D,E,F,G,H].map fun q => action q false ++ action q true)

theorem strong_string :
    render strong = "1LD0RE_1RA0RF_1LC1LB_1RH0LG_0RF1RE_0RG0RB_1LC0LD_0RB1RD" := by decide

theorem short_string :
    render short = "1LD0RE_1RA0RF_1LC1LB_1RH0LC_0RF1RE_0RG0RB_1LC0LB_1RB1RD" := by decide

theorem normalized_string :
    render normalized = "1RB0LH_1LC0RE_0LD1LB_1LA0LG_1RF0RB_1RF1RD_0LE0LD_0LG1LH" := by decide

theorem normalized_short_string :
    render normalizedShort = "1RB0LG_1LC0RE_1LD1LB_1LA0LF_1RE1RD_0LH0LD_0LF1LG_1RE0RD" := by decide

end Eight
end Blanking
end BusyBeaver
