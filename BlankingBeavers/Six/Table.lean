import BlankingBeavers.Model

namespace BusyBeaver
namespace Blanking
namespace Six

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5

namespace Ladder

/-- Each row gives the actions for reading zero, then one.
An action lists the next state, the write bit and the move direction
(true means right). The machine used for the sweep proofs starts left. -/
def rawRow (q : Fin 6) : (Fin 6 × Bool × Bool) × (Fin 6 × Bool × Bool) :=
  match q.val with
  | 0 => ((D,true,false),  (E,false,true))
  | 1 => ((A,true,true),   (F,false,true))
  | 2 => ((C,true,false),  (B,true,false))
  | 3 => ((F,true,true),   (C,false,false))
  | 4 => ((F,false,true),  (E,true,true))
  | _ => ((C,false,true),  (B,false,true))

def machine : Machine 6 := fun q b => some (if b then (rawRow q).2 else (rawRow q).1)

/-- Reflect the tape and label states in order of first visit. -/
def normalRow (q : Fin 6) : (Fin 6 × Bool × Bool) × (Fin 6 × Bool × Bool) :=
  match q.val with
  | 0 => ((B,true,true),   (F,false,false))
  | 1 => ((C,true,false),  (E,false,true))
  | 2 => ((E,false,false), (D,false,false))
  | 3 => ((A,true,false),  (C,false,false))
  | 4 => ((E,true,true),   (D,true,true))
  | _ => ((C,false,false), (F,true,false))

def normalized : Machine 6 := fun q b => some (if b then (normalRow q).2 else (normalRow q).1)

/-- Check the executable table against the conventional text notation. -/
def render (M : Machine 6) : String :=
  let label (q : Fin 6) := Char.ofNat ('A'.toNat + q.val)
  let action := fun q b => match M q b with
    | none => "---"
    | some (p,w,d) => String.mk [if w then '1' else '0',if d then 'R' else 'L',label p]
  String.intercalate "_" ([A,B,C,D,E,F].map fun q => action q false ++ action q true)

theorem table_string : render machine = "1LD0RE_1RA0RF_1LC1LB_1RF0LC_0RF1RE_0RC0RB" := by decide

theorem normalized_string :
    render normalized = "1RB0LF_1LC0RE_0LE0LD_1LA0LC_1RE1RD_0LC1LF" := by decide

end Ladder
end Six
end Blanking
end BusyBeaver
