import BlankingBeavers.Model

namespace BusyBeaver
namespace Blanking
namespace Seven

abbrev A : Fin 7 := 0
abbrev B : Fin 7 := 1
abbrev C : Fin 7 := 2
abbrev D : Fin 7 := 3
abbrev E : Fin 7 := 4
abbrev F : Fin 7 := 5
abbrev G : Fin 7 := 6

/-- Each row gives the actions for reading zero, then one.
An action lists the next state, the write bit and the move direction
(true means right). The machine used for the sweep proofs starts left. -/
def rawRow (q : Fin 7) : (Fin 7 × Bool × Bool) × (Fin 7 × Bool × Bool) :=
  match q.val with
  | 0 => ((D,true,false),  (E,false,true))
  | 1 => ((A,true,true),   (F,false,true))
  | 2 => ((C,true,false),  (B,true,false))
  | 3 => ((G,true,true),   (G,false,false))
  | 4 => ((F,false,true),  (E,true,true))
  | 5 => ((G,false,true),  (B,false,true))
  | _ => ((C,true,false),  (B,true,true))

def machine : Machine 7 := fun q b => some (if b then (rawRow q).2 else (rawRow q).1)

/-- Reflect the tape and label states in order of first visit. -/
def normalRow (q : Fin 7) : (Fin 7 × Bool × Bool) × (Fin 7 × Bool × Bool) :=
  match q.val with
  | 0 => ((B,true,true),   (E,false,false))
  | 1 => ((C,true,false),  (C,false,true))
  | 2 => ((G,true,true),   (D,true,false))
  | 3 => ((A,true,false),  (F,false,false))
  | 4 => ((F,false,false), (E,true,false))
  | 5 => ((C,false,false), (D,false,false))
  | _ => ((G,true,true),   (D,true,true))

def normalized : Machine 7 := fun q b => some (if b then (normalRow q).2 else (normalRow q).1)

/-- Check the executable table against the conventional text notation. -/
def render (M : Machine 7) : String :=
  let label (q : Fin 7) := Char.ofNat ('A'.toNat + q.val)
  let action := fun q b => match M q b with
    | none => "---"
    | some (p,w,d) => String.mk [if w then '1' else '0',if d then 'R' else 'L',label p]
  String.intercalate "_" ([A,B,C,D,E,F,G].map fun q => action q false ++ action q true)

theorem table_string :
    render machine = "1LD0RE_1RA0RF_1LC1LB_1RG0LG_0RF1RE_0RG0RB_1LC1RB" := by decide

theorem normalized_string :
    render normalized = "1RB0LE_1LC0RC_1RG1LD_1LA0LF_0LF1LE_0LC0LD_1RG1RD" := by decide

end Seven
end Blanking
end BusyBeaver
