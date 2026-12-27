import Std

/-!
Deterministic two-symbol Busy Beaver machines. There are exactly `n` working
states. The initial state has index zero and every tape cell initially reads
`false`. A working instruction specifies the new state, the symbol to write,
and the direction (`true` for right). An undefined transition stops the machine. No
write or move is performed in that case.
-/

namespace BusyBeaver

abbrev Machine (n : Nat) := Fin n → Bool → Option (Fin n × Bool × Bool)

structure Config (n : Nat) where
  state : Fin n
  head : Int
  tape : Int → Bool

def Config.blank (q : Fin n) : Config n :=
  ⟨q, 0, fun _ => false⟩

def Config.advance (c : Config n) (a : Fin n × Bool × Bool) : Config n :=
  { state := a.1
    head := if a.2.2 then c.head + 1 else c.head - 1
    tape := fun i => if i = c.head then a.2.1 else c.tape i }

def step (M : Machine n) (c : Config n) : Option (Config n) :=
  (M c.state (c.tape c.head)).map c.advance

/-- Exactly n working steps on a bi-infinite tape. -/
inductive Walk (M : Machine n) (c : Config n) : Nat → Config n → Prop where
  | nil : Walk M c 0 c
  | snoc {d u i} (p : Walk M c i d) (h : step M d = some u) : Walk M c (i+1) u

end BusyBeaver
namespace BusyBeaver

private def bits : List Bool := [false, true]

private theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> decide

private def instructions (n : Nat) : List (Option (Fin n × Bool × Bool)) :=
  none :: (List.finRange n).flatMap fun q =>
    bits.flatMap fun w => bits.map fun d => some (q, w, d)

private theorem mem_instructions {n : Nat} (a : Option (Fin n × Bool × Bool)) :
    a ∈ instructions n := by
  cases a with
  | none => exact List.Mem.head _
  | some t =>
    obtain ⟨q, w, d⟩ := t
    have hq : q ∈ List.finRange n := List.mem_ofFn.mpr ⟨q, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq,
      List.mem_flatMap.mpr ⟨w, mem_bits w, List.mem_map.mpr ⟨d, mem_bits d, rfl⟩⟩⟩)

private def rows (n : Nat) : List (Bool → Option (Fin n × Bool × Bool)) :=
  (instructions n).flatMap fun f =>
    (instructions n).map fun t b => if b then t else f

private theorem mem_rows {n : Nat} (r : Bool → Option (Fin n × Bool × Bool)) :
    r ∈ rows n := by
  apply List.mem_flatMap.mpr
  refine ⟨r false, mem_instructions _, List.mem_map.mpr ⟨r true, mem_instructions _, ?_⟩⟩
  funext b
  cases b <;> rfl

private def tables {α : Type} (values : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => values.flatMap fun a => (tables values k).map fun t => Fin.cases a t

private theorem mem_tables {α : Type} (values : List α) (all : ∀ a : α, a ∈ values)
    {k : Nat} (t : Fin k → α) : t ∈ tables values k := by
  induction k with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → α) = t := funext fun i => Fin.elim0 i
    simp [tables, eq]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨t 0, all _, List.mem_map.mpr ⟨fun i => t i.succ, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- All transition tables on exactly `n` working states and two tape symbols. -/
def allMachines (n : Nat) : List (Machine n) := tables (rows n) n

theorem mem_allMachines {n : Nat} (M : Machine n) : M ∈ allMachines n :=
  mem_tables (rows n) mem_rows M

end BusyBeaver
