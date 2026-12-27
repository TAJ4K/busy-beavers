import BlankFour.Hops
import BlankFour.Replay

/-!
Two counters equivalent up to a change of the starting state. We prove
their common recurrence directly. The key is to cross an arbitrarily long
block of 1s intact. A mark to the left ensures that even erasing a pair of
1s cannot blank the tape in the middle of a carry.
-/

namespace BusyBeaver.BlankFour.Carry
open Merging Blanking

local notation "O" => Merging.push false
local notation "I" => Merging.push true

/-- Counter `1RB0RB_0LC0LD_1RA1LC_0RA1LD`. -/
def machine : Machine 4 := table 0xecb33e62d7

def A (x y : Nat) : View 4 := ⟨0,x,y⟩
def side (c : Bool) : State := if c then 3 else 2

local macro "tickC " a:term : tactic => `(tactic|
  (refine Hops.go (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,marks_succ,marks_zero,push_zero,Nat.zero_testBit]
     rfl
   · simp only [clear_move,marks_succ,marks_zero,div_push,Nat.zero_div,push_empty,
       Bool.true_eq_false,not_false_eq_true,and_false,false_and]
     all_goals simp_all
   simp only [View.move,if_true,if_false,Bool.false_eq_true,marks_succ,marks_zero,
       div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]))

local macro "lastC " a:term : tactic => `(tactic|
  (refine Hops.last (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,marks_succ,marks_zero,push_zero,Nat.zero_testBit]
     rfl
   · simp only [clear_move,marks_succ,marks_zero,div_push,Nat.zero_div,push_empty,
       Bool.true_eq_false,not_false_eq_true,and_false,false_and]
     all_goals simp_all
   simp only [View.move,if_true,if_false,Bool.false_eq_true,marks_succ,marks_zero,
       div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]
   all_goals rfl))

theorem turn (c : Bool) (x r i j : Nat) :
    Hops machine ⟨side c,marks i (O x),I (marks j r)⟩
      (A (Merging.push (!c) x) (marks (i+j+1) r)) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add]
    unfold A
    cases c
    · tickC (2,true,false)
      lastC (0,true,true)
    · tickC (3,true,false)
      lastC (0,false,true)
  | succ i ih =>
    rw [show i+1+j=i+(j+1) by omega]
    cases c
    · tickC (2,true,false)
      exact ih (j+1)
    · tickC (3,true,false)
      exact ih (j+1)

/-- `X 0 1^i A> 0 c Y → X (!c) A> 1^(i+1) 0 Y`. -/
theorem sweep (x i r : Nat) (c : Bool) :
    Hops machine (A (marks i (O x)) (O (Merging.push c r)))
      (A (Merging.push (!c) x) (marks (i+1) (O r))) := by
  unfold A
  tickC (1,true,true)
  cases c
  · tickC (2,false,false)
    exact turn false x (O r) i 0
  · tickC (3,false,false)
    exact turn true x (O r) i 0

/-- `X A> 1 c Y → X (!c) A> 0 Y`, preserving a mark in X. -/
theorem invert (x : Nat) (hx : x≠0) (r : Nat) (c : Bool) :
    Hops machine (A x (I (Merging.push c r))) (A (Merging.push (!c) x) (O r)) := by
  unfold A
  tickC (1,false,true)
  cases c
  · tickC (2,false,false)
    lastC (0,true,true)
  · tickC (3,false,false)
    lastC (0,false,true)


/-- `X A> 1^(n+1) 0 Y → X 1^(n+1) A> 0 Y` for nonblank X.
A nested induction proves the progress of the carry over the remaining block. -/
theorem carry (n x : Nat) (hx : x≠0) (r : Nat) :
    Hops machine (A x (marks (n+1) (O r))) (A (marks (n+1) x) (O r)) := by
  induction n using Nat.strongRecOn generalizing x r with
  | ind n ih =>
    cases n with
    | zero => exact invert x hx r false
    | succ n =>
      apply (invert x hx (marks n (O r)) true).trans
      have advance (l j : Nat) (len : l+j=n) :
          Hops machine (A (marks l (O x)) (O (marks j (O r)))) (A (marks (n+2) x) (O r)) := by
        induction j generalizing l with
        | zero =>
          have e : l=n := by omega
          subst l
          apply (sweep x n r false).trans
          rw [← marks_end (n+1)]
          exact ih n (by omega) (I x) (by simp [push_empty]) r
        | succ j next =>
          apply (sweep x l (marks j (O r)) true).trans
          apply (ih l (by omega) (O x) (by simp [push_empty,hx]) (marks j (O r))).trans
          exact next (l+1) (by omega)
      exact advance 0 n (Nat.zero_add n)

/-- Every visit to the right boundary adds a pair of marks. -/
theorem grow (k : Nat) : Hops machine (A (ones k) 0) (A (ones (k+2)) 0) := by
  apply (sweep 0 k 0 false).trans
  have step := carry k (I 0) (by simp [push_empty]) 0
  rw [marks_end (k+1)] at step
  exact step

theorem no_return (k t : Nat) : ¬Clean machine (A (ones k) 0) t :=
  Hops.forever (f:=fun k => A (ones k) 0) (g:=fun k => k+2) grow k t

theorem first : Resolved 0xecb33e62d7 := by
  intro M k t fit run
  have eq : M=machine := fit.fixed (by decide)
  subst M
  exact (no_return 0 t run).elim

/-- `1RB1LA_1RC0RC_0LA0LD_0RB1LD` is the same machine starting in C. -/
def relabel (q : State) : State := match q.val with
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | _ => 3

theorem other : Resolved 0xedb90d6e37 := by
  intro M k t fit run
  have eq : M=table 0xedb90d6e37 := fit.fixed (by decide)
  subst M
  have emb : Embeds (table 0xedb90d6e37) machine relabel := by unfold Embeds; decide
  have start : Hops machine (.blank 2) (A (ones 1) 0) := by
    unfold View.blank A
    lastC (0,true,true)
  obtain ⟨r,_,h⟩ := start.drop (run.embed emb)
  exact (no_return 1 r h).elim

end BusyBeaver.BlankFour.Carry
