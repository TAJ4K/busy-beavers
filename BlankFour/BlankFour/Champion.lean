import BlankFour.Span

/-!
Nick Drozd's four-state record. We follow the macro-configuration D(a,b)
from Shawn Ligocki's analysis at
https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RB_1LC1LA_0RC0RD .
The extra timing terms below count individual transitions. Every span
also proves nonblankness at each intermediate step.
-/
namespace BusyBeaver.BlankFour.Champion
open Merging Blanking

local notation "O" => Merging.push false
local notation "I" => Merging.push true

/-- `1^a 0^b D> 0^∞`, with the head scanning the first zero on the right. -/
def D (a b : Nat) : View 4 := ⟨3,zeros b (ones a),0⟩

/-- At the left end of a run of k ones. -/
def A (k : Nat) : View 4 := ⟨0,0,O (ones k)⟩

/-- State C has found the rightmost old mark, after filling the gap. -/
def C (a b : Nat) : View 4 := ⟨2,ones a,ones (b+3)⟩

/-- When a+3 old marks were present, the sweep to the right starts here. -/
def E (a b : Nat) : View 4 := ⟨3,ones a,ones (b+5)⟩

local macro "tickD " a:term : tactic => `(tactic|
  (refine Span.go (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,ones_succ,ones_zero,zeros_succ,zeros_zero,push_zero,Nat.zero_testBit]
     rfl
   · simp only [clear_move,ones_succ,ones_zero,zeros_succ,zeros_zero,div_push,
       Nat.zero_div,push_empty,Bool.true_eq_false,not_false_eq_true,and_false,false_and]
   simp only [View.move,if_true,if_false,Bool.false_eq_true,ones_succ,ones_zero,zeros_succ,
       zeros_zero,div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]))

theorem fill (a b c : Nat) :
    Span drozd ⟨2,zeros b (ones (a+1)),O (ones c)⟩ (b+1) ⟨2,ones a,ones (b+c+2)⟩ := by
  induction b generalizing c with
  | zero =>
    rw [Nat.zero_add c]
    tickD (2,true,false)
    exact .nil _
  | succ b ih =>
    rw [Nat.succ_add b c]
    tickD (2,true,false)
    exact ih (c+1)

theorem approach (a b : Nat) : Span drozd (D (a+1) b) (b+3) (C a b) := by
  have h := fill a (b+1) 0
  unfold D C
  refine Span.go (a:=(2,false,true)) ?_ ?_ ?_
  · simp only [View.scan,Nat.zero_testBit]; rfl
  · exact fun e => zeros_ne (ones_ne a) b ((clear_move _ _).mp e).1
  · simpa only [View.move,if_true,Nat.zero_div,zeros_succ,ones_zero,blank_zero] using h

theorem cross (a b : Nat) : Span drozd (D (a+3) b) (b+5) (E a b) := by
  rw [show b+5=b+3+2 by omega]
  apply (approach (a+2) b).trans
  unfold C E
  tickD (0,true,false)
  tickD (3,true,false)
  exact .nil _

theorem erase (a b i : Nat) :
    Span drozd ⟨3,zeros b (ones (a+1)),ones i⟩ i (D (a+1) (b+i)) := by
  induction i generalizing b with
  | zero => exact .nil _
  | succ i ih =>
    refine Span.go (a:=(3,false,true)) ?_ ?_ ?_
    · simp only [View.scan,ones_succ,push_zero]; rfl
    · exact fun e => zeros_ne (ones_ne a) b ((clear_move _ _).mp e).1
    · rw [show b+(i+1)=b+1+i by omega]
      simpa only [View.move,if_true,ones_succ,div_push,zeros_succ] using ih (b+1)

theorem last (i : Nat) : Clean drozd ⟨3,0,ones (i+1)⟩ (i+1) := by
  induction i with
  | zero => exact .last (z:=⟨3,0,0⟩) rfl ⟨rfl,rfl⟩
  | succ i ih =>
    refine .next (z:=⟨3,0,ones (i+1)⟩) ?_ (fun h => ones_ne i h.2) ih
    have key : drozd 3 true=some (3,false,true) := rfl
    simp only [tick,View.scan,ones_succ,push_zero,key,Option.map,View.move,if_true,div_push,blank_zero]

theorem across (l r : Nat) :
    Span drozd ⟨1,ones l,ones r⟩ r ⟨1,ones (l+r),0⟩ := by
  induction r generalizing l with
  | zero => exact .nil _
  | succ r ih =>
    rw [show l+(r+1)=l+1+r by omega]
    tickD (1,true,true)
    exact ih (l+1)

theorem launch (a : Nat) : Span drozd (A (a+2)) (a+11) (D (a+1) 4) := by
  unfold A
  tickD (1,true,true)
  rw [show a+10=a+2+(4+4) by omega]
  apply (across 1 (a+2)).trans
  rw [show 1+(a+2)=a+3 by omega]
  tickD (2,true,true)
  tickD (2,true,false)
  tickD (0,true,false)
  tickD (3,true,false)
  simpa only [Nat.zero_add,zeros_zero,ones_succ,ones_zero,blank_zero] using erase a 0 4

theorem start : Span drozd (.blank 0) 19 (D 2 4) := by
  apply Span.trans (n:=7) (m:=12) (u:=A 3)
  · unfold View.blank A
    tickD (1,true,true)
    tickD (2,true,true)
    tickD (2,true,false)
    tickD (0,true,false)
    tickD (3,true,false)
    tickD (2,false,true)
    tickD (0,true,false)
    exact .nil _
  · exact launch 1


/-- One ordinary round, with at least four old marks. -/
theorem triple (a b : Nat) :
    Span drozd (D (a+4) b) (2*b+10) (D (a+1) (b+5)) := by
  rw [show 2*b+10=b+5+(b+5) by omega]
  apply (cross (a+1) b).trans
  simpa only [E,zeros_zero,Nat.zero_add] using erase a 0 (b+5)

theorem one (b : Nat) : Span drozd (D 1 b) (2*b+16) (D (b+2) 4) := by
  rw [show 2*b+16=b+3+(1+(b+12)) by omega]
  apply (approach 0 b).trans
  apply Span.trans (u:=A (b+3)) (n:=1) (m:=b+12)
  · unfold C A
    tickD (0,true,false)
    exact .nil _
  · exact launch (b+1)

theorem two (b : Nat) : Span drozd (D 2 b) (2*b+20) (D (b+3) 4) := by
  rw [show 2*b+20=b+3+(4+(b+13)) by omega]
  apply (approach 1 b).trans
  apply Span.trans (u:=A (b+4)) (n:=4) (m:=b+13)
  · unfold C A
    tickD (0,true,false)
    tickD (3,true,false)
    tickD (2,false,true)
    tickD (0,true,false)
    exact .nil _
  · exact launch (b+2)

theorem three (b : Nat) : Clean drozd (D 3 b) (2*b+10) := by
  rw [show 2*b+10=b+5+(b+5) by omega]
  exact (cross 0 b).finish (last (b+4))

/-- Total time for k ordinary rounds, starting at gap width b. -/
def cost (k b : Nat) := k * (2*b+5*k+5)

theorem ordinary (a k b : Nat) :
    Span drozd (D (3*k+(a+1)) b) (cost k b) (D (a+1) (b+5*k)) := by
  induction k generalizing b with
  | zero => simp [cost,Span.nil]
  | succ k ih =>
    have len : cost (k+1) b = 2*b+10+cost k (b+5) := by
      simp only [cost,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      omega
    rw [len,show 3*(k+1)+(a+1)=3*k+a+4 by omega,show b+5*(k+1)=b+5+5*k by omega]
    apply (triple (3*k+a) b).trans
    rw [show 3*k+a+1=3*k+(a+1) by omega]
    exact ih (b+5)

/-- A complete macro-round on the one-parameter family D(x,4). -/
theorem next1 (k : Nat) {t : Nat} (h : Clean drozd (D (5*k+6) 4) t) :
    Clean drozd (D (3*k+1) 4) (cost k 4+(10*k+24+t)) := by
  apply (ordinary 0 k 4).finish
  rw [show 10*k+24=2*(4+5*k)+16 by omega]
  exact (one _).finish (by rw [show 4+5*k+2=5*k+6 by omega]; exact h)

theorem next2 (k : Nat) {t : Nat} (h : Clean drozd (D (5*k+7) 4) t) :
    Clean drozd (D (3*k+2) 4) (cost k 4+(10*k+28+t)) := by
  apply (ordinary 1 k 4).finish
  rw [show 10*k+28=2*(4+5*k)+20 by omega]
  exact (two _).finish (by rw [show 4+5*k+3=5*k+7 by omega]; exact h)

theorem final (k : Nat) :
    Clean drozd (D (3*k+3) 4) (cost k 4+(10*k+18)) := by
  apply (ordinary 2 k 4).finish
  rw [show 10*k+18=2*(4+5*k)+10 by omega]
  exact three _

end BusyBeaver.BlankFour.Champion
namespace BusyBeaver.BlankFour
open Merging Blanking Champion

/-- The trajectory starts with D(2,4) at step 19 and reaches D(6141,4).
The numeral in each type is the remaining running time. -/
theorem record_run : CleansAt drozd 32779477 := by
  have h : Clean drozd (D 6141 4) 20977656 := Champion.final 2046
  have h : Clean drozd (D 3682 4) 28533546 := next1 1227 h
  have h : Clean drozd (D 2207 4) 31251604 := next2 735 h
  have h : Clean drozd (D 1322 4) 32229752 := next2 440 h
  have h : Clean drozd (D 791 4) 32581674 := next2 263 h
  have h : Clean drozd (D 472 4) 32708554 := next1 157 h
  have h : Clean drozd (D 281 4) 32753966 := next2 93 h
  have h : Clean drozd (D 166 4) 32770380 := next1 55 h
  have h : Clean drozd (D 97 4) 32776260 := next1 32 h
  have h : Clean drozd (D 56 4) 32778322 := next2 18 h
  have h : Clean drozd (D 31 4) 32779076 := next1 10 h
  have h : Clean drozd (D 16 4) 32779340 := next1 5 h
  have h : Clean drozd (D 7 4) 32779430 := next1 2 h
  have h : Clean drozd (D 2 4) 32779458 := next2 0 h
  exact ⟨by decide,by decide,start.finish h⟩

theorem record_case : Resolved 0xf6a39befb7 := by
  intro M k t fit run
  have eq : M=drozd := fit.fixed (by decide)
  subst M
  exact .top (run.unique record_run.choose_spec.2) (.refl _)

end BusyBeaver.BlankFour
