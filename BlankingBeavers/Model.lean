import Std

/-!
A binary Turing machine on the two-way infinite tape `Int → Bool`.
Steps are single table lookups. A nonhalting action writes a bit,
moves one cell (true for right), and enters the designated state.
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

namespace Blanking

/-- The configuration after exactly t working steps, if all those steps exist. -/
def execute (M : Machine n) (c : Config n) : Nat → Option (Config n)
  | 0 => some c
  | t+1 => (step M c).bind fun d => execute M d t

theorem execute_add {M : Machine n} {c d : Config n}
    (pre : execute M c t = some d) (i : Nat) :
    execute M c (t+i) = execute M d i := by
  induction t generalizing c with
  | zero =>
    simp [execute] at pre
    simp [pre]
  | succ t ih =>
    cases e : step M c with
    | none => simp [execute,e] at pre
    | some v =>
      rw [Nat.succ_add,execute,e]
      exact ih (c := v) (by simpa [execute,e] using pre)

/-- Blankness refers to every cell. The head position is unrestricted. -/
def Blank (c : Config n) := ∀ x : Int, c.tape x = false

def Returns (M : Machine n) (c : Config n) (t : Nat) :=
  ∃ d, execute M c t = some d ∧ Blank d

/-- The strict first return must be preceded by at least one nonblank step.
Record the state reached when the last mark disappears. -/
def FirstIn (M : Machine n) (q : Fin n) (t : Nat) : Prop :=
  ∃ hn : 0 < n, 1 < t ∧
    (∃ d, execute M (Config.blank ⟨0,hn⟩) t = some d ∧ d.state = q ∧ Blank d) ∧
    ∀ i, 0 < i → i < t → ¬ Returns M (Config.blank ⟨0,hn⟩) i

def CleansAt (M : Machine n) (t : Nat) := ∃ q, FirstIn M q t

theorem CleansAt.unique {M : Machine n} (h : CleansAt M t) (g : CleansAt M u) : t = u := by
  obtain ⟨_,_,ht,⟨d,atT,_,emptyT⟩,beforeT⟩ := h
  obtain ⟨_,_,hu,⟨e,atU,_,emptyU⟩,beforeU⟩ := g
  by_cases lt : t < u
  · exact (beforeU t (by omega) lt ⟨d,atT,emptyT⟩).elim
  by_cases gt : u < t
  · exact (beforeT u (by omega) gt ⟨e,atU,emptyU⟩).elim
  omega

end Blanking
end BusyBeaver
