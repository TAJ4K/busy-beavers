import BlankingBeavers.Six.Return

/-!
The table obtained by reflecting the tape and numbering states in
order of first entry. This file checks all twelve action translations
and transports the first-return proof to the normalized table.
-/
namespace BusyBeaver.Blanking.Six.Ladder

def relabel (q : Fin 6) : Fin 6 :=
  #[A,D,E,B,F,C][q.val]?.getD A

def mirror (v : V) := cfg (relabel v.state) (v.right/2) (push v.scan v.left)

theorem actions : ∀ (q : Fin 6) (b : Bool),
    normalized (relabel q) b = (machine q b).map fun a => (relabel a.1,a.2.1,!a.2.2) := by
  decide

private theorem join (n : Nat) : push (n.testBit 0) (n/2)=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => exact push_zero _ _
  | succ i => rw [push_succ,Nat.testBit_succ]

theorem mirror_clear (v : V) : Clear (mirror v) ↔ Clear v := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := h
    change v.right/2=0 at l
    change push (v.right.testBit 0) v.left=0 at r
    have a : v.left=0 := by unfold push at r; omega
    refine ⟨a,?_⟩
    rw [a] at r
    have j := join v.right
    rw [l] at j
    exact j.symm.trans r
  · rintro ⟨l,r⟩
    simp [mirror,Clear,View.scan,cfg,l,r,push]

theorem mirror_tick {v z : V} (h : tick machine v=some z) :
    tick normalized (mirror v)=some (mirror z) := by
  cases e : machine v.state v.scan with
  | none => simp [tick,e] at h
  | some a =>
    obtain ⟨p,w,d⟩ := a
    have hz : v.move (p,w,d)=z := by simpa [tick,e] using h
    subst z
    have b : (mirror v).scan=v.scan := by exact push_zero _ _
    unfold tick
    rw [b,show (mirror v).state=relabel v.state from rfl,actions,e]
    cases d <;> simp [mirror,cfg,View.move,View.scan,push_zero]
    simpa using (join v.left).symm

theorem mirror_clean {v : V} {t : Nat} (h : Clean machine B v t) :
    Clean normalized D (mirror v) t := by
  induction h with
  | last step clear state =>
    exact .last (mirror_tick step) ((mirror_clear _).mpr clear) (congrArg relabel state)
  | next step dirty _ ih =>
    exact .next (mirror_tick step) (fun a => dirty ((mirror_clear _).mp a)) ih

theorem normalized_run : Clean normalized D (.blank A) score :=
  mirror_clean full_run

theorem first_D : FirstIn normalized D score :=
  normalized_run.first first_B.choose_spec.1

theorem normalized_cleans : CleansAt normalized score := ⟨D,first_D⟩

theorem normalized_result :
    CleansAt normalized score ∧ tenTower 85 < score ∧ score < tenTower 86 :=
  ⟨normalized_cleans,lower,upper⟩

end BusyBeaver.Blanking.Six.Ladder
