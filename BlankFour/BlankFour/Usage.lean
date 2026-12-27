import BlankFour.Bounds

/-!
A table can be restricted to the queries actually made during a successful
run. Bounds on the number of defined instructions therefore also bound
the number of distinct queries used.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking
variable {M N : Machine 4} {t i : Nat} {v : View 4}

/-- Did this state-symbol pair occur before the t-th transition finished? -/
def Queried (M : Machine 4) (t : Nat) (q : State) (b : Bool) :=
  ∃ i, i<t ∧ ∃ c, Walk M (.blank 0) i c ∧ c.state=q ∧ c.tape c.head=b

noncomputable def usedPart (M : Machine 4) (t : Nat) : Machine 4 := by
  classical
  exact fun q b => if Queried M t q b then M q b else none

theorem follow_same (h : Clean M v t)
    (keys : ∀ i, i<t → ∀ u, prefixView M v i=some u → M u.state u.scan=N u.state u.scan) :
    Clean N v t := by
  induction h with
  | @last v z step clear =>
    exact .last (z:=z) (by rw [tick,←keys 0 (by decide) v rfl]; exact step) clear
  | @next v z t step dirty _ ih =>
    refine .next (z:=z) (by rw [tick,←keys 0 (by omega) v rfl]; exact step) dirty (ih ?_)
    intro i lt u pre
    exact keys (i+1) (by omega) u (by simp [prefixView,step,pre])

theorem restrict_run (h : CleansAt M t) : CleansAt (usedPart M t) t := by
  obtain ⟨_,pos,run⟩ := h
  refine ⟨by decide,pos,follow_same run ?_⟩
  intro i lt u pre
  obtain ⟨c,w,rep⟩ := prefix_walk (.blank _) pre
  have read : Queried M t u.state u.scan := ⟨i,lt,c,w,rep.state,rep.scan⟩
  simp [usedPart,read]

theorem seen_all (all : Total (usedPart M t)) (q : State) (b : Bool) : Queried M t q b := by
  by_cases h : Queried M t q b
  · exact h
  exact (all q b (by simp [usedPart,h])).elim

end BusyBeaver.BlankFour
