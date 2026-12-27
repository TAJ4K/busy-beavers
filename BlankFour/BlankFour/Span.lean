import BlankFour.Path

/-!
A span is an exact number of steps with no positive return to the blank
tape, including at its destination. A final erasing step can be appended
separately. These lemmas are also used with symbolic, arbitrarily long
blocks in the non-return proofs.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {v z u : View 4} {n m t i : Nat}

inductive Span (M : Machine 4) : View 4 → Nat → View 4 → Prop where
  | nil (v) : Span M v 0 v
  | cons {v x z i} (one : tick M v=some x) (dirty : ¬Clear x) (rest : Span M x i z) :
      Span M v (i+1) z

namespace Span

theorem go {a : Action} (key : M v.state v.scan=some a)
    (mark : ¬Clear (v.move a)) (tail : Span M (v.move a) i z) : Span M v (i+1) z :=
  .cons (by rw [tick,key]; rfl) mark tail

theorem step {a : Action} (key : M v.state v.scan=some a)
    (mark : ¬Clear (v.move a)) : Span M v 1 (v.move a) :=
  .go key mark (.nil _)

theorem trans (first : Span M v n u) (second : Span M u m z) : Span M v (n+m) z := by
  induction first with
  | nil => simpa using second
  | cons one mark _ ih =>
    rw [Nat.succ_add]
    exact .cons one mark (ih second)

theorem finish (part : Span M v i z) (tail : Clean M z t) : Clean M v (i+t) := by
  induction part with
  | nil => simpa using tail
  | cons one mark _ ih =>
    rw [Nat.succ_add]
    exact .next one mark (ih tail)

theorem drop (part : Span M v i z) (run : Clean M v t) :
    ∃ r, t=i+r ∧ Clean M z r := by
  induction part generalizing t with
  | nil => exact ⟨t,by omega,run⟩
  | cons one mark _ ih =>
    cases run with
    | last hit empty => rw [one] at hit; cases hit; exact (mark empty).elim
    | next hit _ tail =>
      rw [one] at hit
      cases hit
      obtain ⟨r,e,h⟩ := ih tail
      exact ⟨r,by omega,h⟩

end Span

def repeatBit (b : Bool) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => Merging.push b (repeatBit b i x)

abbrev ones (n : Nat) := repeatBit true n 0
abbrev zeros (n x : Nat) := repeatBit false n x

theorem ones_succ (n : Nat) : ones (n+1) = Merging.push true (ones n) := rfl
theorem ones_zero : ones 0 = 0 := rfl
theorem zeros_succ (n x : Nat) : zeros (n+1) x = Merging.push false (zeros n x) := rfl
theorem zeros_zero (x : Nat) : zeros 0 x = x := rfl
theorem blank_zero : Merging.push false 0 = 0 := rfl

theorem ones_ne (n : Nat) : ones (n+1)≠0 := by simp only [ones_succ,ne_eq,push_empty]; simp

theorem zeros_ne {x : Nat} (h : x≠0) (n : Nat) : zeros n x≠0 := by
  induction n with
  | zero => exact h
  | succ n ih => simp [zeros_succ, push_empty, ih]

end BusyBeaver.BlankFour
