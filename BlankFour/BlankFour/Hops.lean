import BlankFour.Span

/-! Nonempty, nonblank segments of a run, of unspecified duration. -/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {v z u : View 4} {n m t i : Nat}

def Hops (M : Machine 4) (v z : View 4) := ∃ n, 0<n ∧ Span M v n z

namespace Hops

theorem trans (first : Hops M v u) (second : Hops M u z) : Hops M v z := by
  obtain ⟨n,_,a⟩ := first
  obtain ⟨m,_,b⟩ := second
  exact ⟨n+m,by omega,a.trans b⟩

theorem go {a : Action} (key : M v.state v.scan=some a)
    (mark : ¬Clear (v.move a)) (tail : Hops M (v.move a) z) : Hops M v z := by
  obtain ⟨n,_,h⟩ := tail
  exact ⟨n+1,by omega,.go key mark h⟩

theorem last {a : Action} (key : M v.state v.scan=some a)
    (mark : ¬Clear (v.move a)) (eq : v.move a=z) : Hops M v z :=
  eq ▸ (show Hops M v (v.move a) from ⟨1,by decide,.step key mark⟩)

theorem drop (part : Hops M v z) (run : Clean M v t) :
    ∃ r, r<t ∧ Clean M z r := by
  obtain ⟨n,_,part⟩ := part
  obtain ⟨r,e,h⟩ := part.drop run
  exact ⟨r,by omega,h⟩

theorem forever {f : Nat → View 4} {g : Nat → Nat}
    (step : ∀ k, Hops M (f k) (f (g k))) (k t : Nat) : ¬Clean M (f k) t := by
  induction t using Nat.strongRecOn generalizing k with
  | ind t ih =>
    intro h
    obtain ⟨r,lt,h⟩ := (step k).drop h
    exact ih r lt _ h

end Hops

abbrev marks (n x : Nat) := repeatBit true n x
theorem marks_zero (x : Nat) : marks 0 x=x := rfl
theorem marks_succ (n x : Nat) : marks (n+1) x=Merging.push true (marks n x) := rfl
theorem marks_end (n x : Nat) : marks n (Merging.push true x)=marks (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [marks_succ n,ih,marks_succ (n+1)]

theorem add_marks (n k x : Nat) : marks n (marks k x)=marks (n+k) x := by
  induction n with
  | zero => simp [marks_zero]
  | succ n ih => rw [marks_succ,ih,Nat.succ_add,marks_succ]

end BusyBeaver.BlankFour
