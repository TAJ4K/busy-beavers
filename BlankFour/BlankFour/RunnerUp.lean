import BlankFour.Span

/-!
The runner-up has a different arithmetic recurrence. At a D configuration
the tape is `D> 0^x 1^y`. With at least three marks, a round consumes two
and makes the gap five cells longer. With one mark, a different sweep
restores gap length two and converts the old length x to x+1 marks. With
two marks the computation finally blanks.
-/
namespace BusyBeaver.BlankFour.Runner
open Merging Blanking

local notation "O" => Merging.push false
local notation "I" => Merging.push true

def D (x y : Nat) : View 4 := ⟨3,0,zeros x (ones y)⟩
def C (x y : Nat) : View 4 := ⟨2,ones x,ones y⟩

local macro "tickR " a:term : tactic => `(tactic|
  (refine Span.go (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,ones_succ,ones_zero,zeros_succ,zeros_zero,push_zero,Nat.zero_testBit]
     rfl
   · simp only [clear_move,ones_succ,ones_zero,zeros_succ,zeros_zero,div_push,
       Nat.zero_div,push_empty,Bool.true_eq_false,not_false_eq_true,and_false,false_and]
   simp only [View.move,if_true,if_false,Bool.false_eq_true,ones_succ,ones_zero,zeros_succ,
       zeros_zero,div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]))

theorem sweep (l x y : Nat) :
    Span second ⟨3,ones l,zeros x (ones (y+1))⟩ (x+1) (C (l+x+1) y) := by
  induction x generalizing l with
  | zero =>
    unfold C
    tickR (2,true,true)
    exact .nil _
  | succ x ih =>
    rw [show l+(x+1)=l+1+x by omega]
    tickR (3,true,true)
    exact ih (l+1)

theorem enter (x y : Nat) : Span second (D x (y+1)) (x+1) (C (x+1) y) := by
  simpa only [D,ones_zero,Nat.zero_add] using sweep 0 x y

theorem turn (x j y : Nat) :
    Span second ⟨2,ones x,I (zeros j (ones (y+1)))⟩ (x+1)
      ⟨2,0,zeros (j+x+2) (ones (y+1))⟩ := by
  induction x generalizing j with
  | zero =>
    refine Span.go (a:=(2,false,false)) ?_ ?_ ?_
    · simp only [View.scan,push_zero]; rfl
    · rw [clear_move,div_push]
      exact fun e => zeros_ne (ones_ne y) j e.2.1
    · simp only [View.move,Bool.false_eq_true,if_false,ones_zero,Nat.zero_div,Nat.zero_testBit,
        div_push,zeros_succ,Nat.add_zero]
      exact .nil _
  | succ x ih =>
    rw [show j+(x+1)=j+1+x by omega]
    tickR (2,false,false)
    exact ih (j+1)

theorem refill (x y : Nat) :
    Span second ⟨2,ones (x+1),O (ones y)⟩ (3*x+2) (D 2 (x+y+1)) := by
  induction x generalizing y with
  | zero =>
    rw [Nat.zero_add y]
    unfold D
    tickR (0,true,false)
    tickR (3,false,false)
    exact .nil _
  | succ x ih =>
    rw [show 3*(x+1)+2=(3*x+2)+3 by omega,show (x+1)+y=x+(y+1) by omega]
    tickR (0,true,false)
    tickR (3,false,false)
    tickR (2,true,true)
    exact ih (y+1)

theorem single (x : Nat) : Span second (D x 1) (4*x+3) (D 2 (x+1)) := by
  rw [show 4*x+3=x+1+(3*x+2) by omega]
  apply (enter x 0).trans
  exact refill x 0

theorem erase (x : Nat) : Clean second (C x 1) (x+1) := by
  induction x with
  | zero => exact .last (z:=⟨2,0,0⟩) rfl ⟨rfl,rfl⟩
  | succ x ih =>
    refine .next (z:=C x 1) ?_ (fun h => ones_ne 0 h.2) ih
    have key : second 2 true=some (2,false,false) := rfl
    simp only [C,tick,View.scan,ones_succ,ones_zero,push_zero,key,Option.map,View.move,
      Bool.false_eq_true,if_false,div_push,blank_zero]

theorem pair (x : Nat) : Clean second (D x 2) (2*x+3) := by
  rw [show 2*x+3=x+1+(x+1+1) by omega]
  exact (enter _ 1).finish (erase (x+1))

theorem reset (n y : Nat) :
    Span second ⟨2,0,zeros (n+1) (ones (y+1))⟩ 4 (D (n+3) (y+1)) := by
    unfold D
    tickR (0,true,false)
    tickR (1,true,true)
    tickR (0,false,false)
    refine Span.go (a:=(3,false,false)) ?_ ?_ ?_
    · simp only [View.scan,push_zero]; rfl
    · rw [clear_move,div_push]
      exact fun e => zeros_ne (ones_ne y) (n+1) e.2.1
    · simp only [View.move,Bool.false_eq_true,if_false,Nat.zero_testBit,Nat.zero_div,
        div_push,zeros_succ]
      exact .nil _


theorem round (x y : Nat) :
    Span second (D x (y+3)) (2*x+7) (D (x+5) (y+1)) := by
  rw [show 2*x+7=x+1+(x+2+4) by omega]
  apply (enter x (y+2)).trans
  apply (turn (x+1) 0 y).trans
  rw [Nat.zero_add]
  exact reset (x+2) y

def cost (x k : Nat) := k*(2*x+5*k+2)

theorem ordinary (x y k : Nat) :
    Span second (D x (2*k+(y+1))) (cost x k) (D (x+5*k) (y+1)) := by
  induction k generalizing x with
  | zero => simp [cost,Span.nil]
  | succ k ih =>
    have len : cost x (k+1)=2*x+7+cost (x+5) k := by
      simp only [cost,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      omega
    rw [len,show 2*(k+1)+(y+1)=2*k+y+3 by omega,show x+5*(k+1)=x+5+5*k by omega]
    apply (round x (2*k+y)).trans
    rw [show 2*k+y+1=2*k+(y+1) by omega]
    exact ih (x+5)

theorem odd (k : Nat) {t : Nat} (h : Clean second (D 2 (5*k+3)) t) :
    Clean second (D 2 (2*k+1)) (cost 2 k + (20*k+11+t)) := by
  apply (ordinary 2 0 k).finish
  rw [show 20*k+11=4*(2+5*k)+3 by omega]
  exact (single _).finish (by rw [show 2+5*k+1=5*k+3 by omega]; exact h)

theorem even (k : Nat) :
    Clean second (D 2 (2*k+2)) (cost 2 k + (10*k+7)) := by
  apply (ordinary 2 1 k).finish
  rw [show 10*k+7=2*(2+5*k)+3 by omega]
  exact pair _

theorem start : Span second (.blank 0) 7 (D 4 1) := by
  unfold View.blank D
  tickR (1,true,true)
  tickR (2,true,false)
  tickR (2,false,false)
  tickR (0,true,false)
  tickR (1,true,true)
  tickR (0,false,false)
  tickR (3,false,false)
  exact .nil _

end BusyBeaver.BlankFour.Runner
namespace BusyBeaver.BlankFour
open Merging Blanking Runner

theorem second_run : CleansAt second 66345 := by
  have h : Clean second (D 2 208) 54700 := even 103
  have h : Clean second (D 2 83) 64182 := odd 41 h
  have h : Clean second (D 2 33) 65889 := odd 16 h
  have h : Clean second (D 2 13) 66236 := odd 6 h
  have h : Clean second (D 2 5) 66319 := odd 2 h
  exact ⟨by decide,by decide,start.finish ((single 4).finish h)⟩

theorem second_case : Resolved 0xdff1186797 := by
  intro M k t fit run
  have eq : M=second := fit.fixed (by decide)
  subst M
  exact .next (run.unique second_run.choose_spec.2) (.refl _)

end BusyBeaver.BlankFour
