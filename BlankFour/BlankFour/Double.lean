import BlankFour.Hops
import BlankFour.Replay

/-!
A second pair of counters. The instructions differ at B0. The longer
version takes two extra steps to realize the same effect, since the
machine has just arrived from A0 and left a 1 behind it.

Use a simultaneous induction for traversals to the right and carries to
the left. Tape orientation is conventional when describing words in
comments. In formulas the nearest bit is the least significant bit on
each stack, with the scanned cell on the right stack.
-/
namespace BusyBeaver.BlankFour.Double
open Merging Blanking

local notation "O" => Merging.push false
local notation "I" => Merging.push true

def machine (long : Bool) : Machine 4 :=
  table (if long then 0x967b29d717 else 0x967b29e317)

def A (x r : Nat) : View 4 := ⟨0,x,r⟩
def C (x r : Nat) : View 4 := ⟨2,x,r⟩
/-- In state C, scanning the last bit of x, with word r to its right. -/
def hit (x r : Nat) := C (x/2) (Merging.push (x.testBit 0) r)

theorem on_bit (x r : Nat) (b : Bool) : hit (Merging.push b x) r=C x (Merging.push b r) := by
  simp only [hit,div_push,push_zero]

variable (v : Bool)

local macro "tickS " a:term : tactic => `(tactic|
  (refine Hops.go (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,push_zero,Nat.zero_testBit]
     first | rfl | unfold machine; split <;> rfl
   · simp only [clear_move,div_push,Nat.zero_div,push_empty,
       Bool.true_eq_false,not_false_eq_true,and_false,false_and]
     all_goals simp_all [push_empty]
   simp only [View.move,if_true,if_false,Bool.false_eq_true,
       div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]))

local macro "lastS " a:term : tactic => `(tactic|
  (refine Hops.last (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,push_zero,Nat.zero_testBit]
     first | rfl | unfold machine; split <;> rfl
   · simp only [clear_move,div_push,Nat.zero_div,push_empty,
       Bool.true_eq_false,not_false_eq_true,and_false,false_and]
     all_goals simp_all [push_empty]
   simp only [View.move,if_true,if_false,Bool.false_eq_true,
       div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]
   all_goals rfl))

theorem pair (x y : Nat) : Hops (machine v) (A x (O (I y))) (A (I (I x)) y) := by
  unfold A
  tickS (1,true,true)
  lastS (0,true,true)

theorem write (x y : Nat) : Hops (machine v) (A x (O (O y))) (C x (I (O y))) := by
  unfold A C
  tickS (1,true,true)
  cases v
  · lastS (2,false,false)
  · tickS (1,true,false)
    tickS (0,true,true)
    lastS (2,false,false)

theorem left (x r : Nat) : Hops (machine v) (C (O x) (I r)) (hit x (I (I r))) := by
  unfold C
  tickS (3,true,false)
  lastS (2,true,false)

theorem shift (x y : Nat) :
    Hops (machine v) (A (O x) (O (O y))) (hit x (I (I (O y)))) :=
  (write v _ _).trans (left v _ _)

theorem cross (x r : Nat) (safe : x≠0 ∨ r≠0) :
    Hops (machine v) (C (I x) (I r)) (A (O x) (O r)) := by
  have guard : x=0 → r≠0 := fun a => safe.resolve_left (by simp [a])
  unfold A C
  tickS (3,true,false)
  tickS (0,false,true)
  tickS (2,false,false)
  lastS (0,false,true)

theorem cut (x r : Nat) (safe : x≠0 ∨ r≠0) :
    Hops (machine v) (A (I (I x)) (I r)) (A (O x) (O (O r))) := by
  unfold A
  tickS (2,false,false)
  exact cross v x (O r) (by simpa [push_empty] using safe)

theorem fresh (x y : Nat) :
    Hops (machine v) (A (I (I x)) (O (O y))) (A (O (I x)) (O (O y))) := by
  apply (write v _ _).trans
  exact cross v (I x) (O y) (by simp [push_empty])

theorem front (x r : Nat) :
    Hops (machine v) (hit (O x) (I (I r))) (A (O x) (O (I r))) := by
  rw [on_bit]
  unfold A C
  tickS (0,false,true)
  tickS (2,false,false)
  lastS (0,false,true)


/-- The carry starts with `X 0 1^(2n+i) 0 A> 00 Y` and reaches
`X 0 1^i` with its last bit under C and `1^(2n+2) 0 Y` to the right.
A mark outside the section being processed protects the carry. -/
def Carry (n : Nat) : Prop :=
  ∀ x i y, i≠0 ∨ x≠0 ∨ y≠0 →
    Hops (machine v) (A (O (marks (2*n+i) (O x))) (O (O y)))
      (hit (marks i (O x)) (marks (2*n+2) (O y)))

/-- Rightward traversal with one leading zero already prepared. -/
def Traverse (n : Nat) : Prop :=
  ∀ x y, Hops (machine v) (A (O x) (O (marks (2*n+1) y))) (A (marks (2*n+2) (O x)) y)

variable {v} {n : Nat}

theorem reads (p : Traverse v n) (x y : Nat) :
    Hops (machine v) (hit (O x) (marks (2*n+2) y)) (A (marks (2*n+2) (O x)) y) :=
  (front v x (marks (2*n) y)).trans (p x y)

theorem even (q : Carry v n) (x y : Nat) (safe : x≠0 ∨ y≠0) :
    Hops (machine v) (A (O (marks (2*n) (O x))) (O (O y)))
      (hit (O x) (marks (2*n+2) (O y))) := q x 0 y (.inr safe)

theorem odd (q : Carry v n) (x y : Nat) :
    Hops (machine v) (A (O (marks (2*n+1) (O x))) (O (O y)))
      (hit x (marks (2*n+4) (O y))) := by
  apply (q x 1 y (.inl (by decide))).trans
  rw [marks_succ 0,marks_zero,on_bit]
  exact left v x (marks (2*n+2) (O y))

theorem mark {x y i : Nat} (h : i≠0 ∨ x≠0 ∨ y≠0) : marks i (O x)≠0 ∨ y≠0 := by
  cases i with
  | zero => simpa [marks_zero,push_empty] using h
  | succ i => simp [marks_succ,push_empty]

/-- Two more bits of leftward progress. Smaller carries of both parities
intervene. The first one needs an external mark. The second is protected
by its last unprocessed 1. -/
theorem advance (p : Traverse v n) (q : Carry v n) (s y : Nat) (safe : s≠0 ∨ y≠0) :
    Hops (machine v) (hit (I (I s)) (marks (2*n+2) (O y))) (hit s (marks (2*n+4) (O y))) := by
  rw [on_bit]
  apply (cross v s (marks (2*n+2) (O y)) (by simp [marks_succ,push_empty])).trans
  rw [← marks_end (2*n+1)]
  apply (p s (I (O y))).trans
  have safe' : marks (2*n) (O s)≠0 ∨ O y≠0 :=
    mark (i:=2*n) (x:=s) (y:=O y) (.inr (by simpa [push_empty] using safe))
  apply (cut v (marks (2*n) (O s)) (O y) safe').trans
  apply (even q s (O y) (by simpa [push_empty] using safe)).trans
  apply (reads p s (O (O y))).trans
  apply (fresh v (marks (2*n) (O s)) y).trans
  exact odd q s y

theorem carry_next (p : Traverse v n) (q : Carry v n) : Carry v (n+1) := by
  intro x i y safe
  rw [show 2*(n+1)+i=2*n+(i+2) by omega,show 2*(n+1)+2=2*n+4 by omega]
  apply (q x (i+2) y (.inl (by omega))).trans
  exact advance p q _ y (mark safe)

theorem traverse_next (p : Traverse v n) (q : Carry v n) : Traverse v (n+1) := by
  intro x y
  rw [show 2*(n+1)=2*n+2 by omega,←marks_end (2*n+2),←marks_end (2*n+1)]
  apply (p x (I (I y))).trans
  apply (cut v (marks (2*n) (O x)) (I y) (by simp [push_empty])).trans
  apply (even q x (I y) (by simp [push_empty])).trans
  apply (reads p x (O (I y))).trans
  exact pair v _ _


theorem induction_pair (v : Bool) (n : Nat) : Traverse v n ∧ Carry v n := by
  induction n with
  | zero =>
    refine ⟨fun x y => pair v (O x) y,?_⟩
    intro x i y _
    rw [Nat.mul_zero,Nat.zero_add]
    exact shift v _ _
  | succ n ih => exact ⟨traverse_next ih.1 ih.2,carry_next ih.1 ih.2⟩

def stage (n : Nat) := hit 0 (ones (2*n+2))

theorem grow (v : Bool) (n : Nat) : Hops (machine v) (stage n) (stage (n+1)) := by
  obtain ⟨p,q⟩ := induction_pair v n
  unfold stage
  rw [show 2*(n+1)+2=2*n+4 by omega]
  apply (reads p 0 0).trans
  apply (fresh v (marks (2*n) (O 0)) 0).trans
  exact odd q 0 0

theorem no_return (v : Bool) (t : Nat) : ¬Clean (machine v) (.blank 0) t := by
  intro run
  obtain ⟨r,_,h⟩ := (shift v 0 0).drop run
  exact Hops.forever (f:=stage) (g:=Nat.succ) (grow v) 0 r h

/-- `1RB0LC_1LB1RA_0RA1LD_1LC0RA`. -/
theorem long : Resolved 0x967b29d717 := by
  intro M k t fit run
  have eq : M=machine true := fit.fixed (by decide)
  subst M
  exact (no_return true _ run).elim

/-- `1RB0LC_0LC1RA_0RA1LD_1LC0RA`. -/
theorem short : Resolved 0x967b29e317 := by
  intro M k t fit run
  have eq : M=machine false := fit.fixed (by decide)
  subst M
  exact (no_return false _ run).elim

end BusyBeaver.BlankFour.Double
