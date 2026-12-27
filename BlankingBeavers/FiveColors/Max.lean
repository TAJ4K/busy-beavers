import BlankingBeavers.FiveColors.Core

/-!
The maximum, over total two-state tables on m colors, of the strict
first-blank duration. Tables with no such duration score zero.
-/

namespace BusyBeaver.BlankFiveColors

noncomputable section
open Classical Q Dir

private def Attains (α : Type) : Prop := ∀ f : α → Nat, ∃ a, ∀ b, f b ≤ f a

private theorem two {α : Type} (u v : α) (cover : ∀ a, a=u ∨ a=v) : Attains α := by
  intro f
  by_cases h : f u ≤ f v
  · refine ⟨v,fun b => ?_⟩
    rcases cover b with rfl|rfl <;> omega
  · refine ⟨u,fun b => ?_⟩
    rcases cover b with rfl|rfl <;> omega

private theorem pair {α β : Type} (a : Attains α) (b : Attains β) : Attains (α × β) := by
  intro f
  let g := fun x : α => (b (fun y => f (x,y))).choose
  have opt (x : α) := (b (fun y => f (x,y))).choose_spec
  obtain ⟨u,hu⟩ := a (fun x => f (x,g x))
  exact ⟨(u,g u),fun z => Nat.le_trans (opt z.1 z.2) (hu z.1)⟩

private theorem onto {α β : Type} (a : Attains α) (g : α → β)
    (surj : ∀ b, ∃ x, g x = b) : Attains β := by
  intro f
  obtain ⟨u,hu⟩ := a (fun x => f (g x))
  refine ⟨g u,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := surj z
  exact hu x

private theorem finPos (n : Nat) : Attains (Fin (n+1)) := by
  induction n with
  | zero => exact fun f => ⟨0,fun b => by rw [show b=0 by omega]; exact Nat.le_refl _⟩
  | succ n ih =>
    intro f
    obtain ⟨u,hu⟩ := ih (fun x => f x.succ)
    by_cases h : f 0 ≤ f u.succ
    · refine ⟨u.succ,fun z => ?_⟩
      cases z using Fin.cases with
      | zero => exact h
      | succ i => exact hu i
    · refine ⟨0,fun z => ?_⟩
      cases z using Fin.cases with
      | zero => exact Nat.le_refl _
      | succ i => exact Nat.le_trans (hu i) (Nat.le_of_not_ge h)

private theorem indexed {α : Type} (a : Attains α) (n : Nat) : Attains (Fin n → α) := by
  induction n with
  | zero =>
    intro f
    refine ⟨fun i => Fin.elim0 i,fun b => ?_⟩
    rw [show b=(fun i => Fin.elim0 i) by funext i; exact Fin.elim0 i]
    exact Nat.le_refl _
  | succ n ih =>
    apply onto (pair a ih) (fun p => Fin.cases p.1 p.2)
    intro f
    refine ⟨(f 0,fun i => f i.succ),?_⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem maxTable (m : Nat) [NeZero m] : Attains (Table m) := by
  have h : Attains (Fin m) := by
    cases m with
    | zero => exact (NeZero.ne (0 : Nat) rfl).elim
    | succ m => exact finPos m
  have row := indexed (pair h (pair (two L R (by intro x; cases x <;> simp))
    (two A B (by intro x; cases x <;> simp)))) m
  apply onto (pair row row) (fun p q => match q with | A => p.1 | B => p.2)
  exact fun f => ⟨(f A,f B),by funext q; cases q <;> rfl⟩

def score {m : Nat} [NeZero m] (M : Table m) : Nat :=
  if h : ∃ t, CleansAt M t then h.choose else 0

theorem score_eq {m : Nat} [NeZero m] {M : Table m} {t : Nat} (h : CleansAt M t) :
    score M = t := by
  have p := Exists.intro t h
  rw [score,dif_pos p]
  exact p.choose_spec.unique h

def BLB (m : Nat) [NeZero m] := score ((maxTable m score).choose)

theorem BLB_spec (m : Nat) [NeZero m] :
    (BLB m = 0 ∨ ∃ M : Table m, CleansAt M (BLB m)) ∧
    ∀ M : Table m, ∀ t, CleansAt M t → t ≤ BLB m := by
  let M := (maxTable m score).choose
  constructor
  · by_cases h : ∃ t, CleansAt M t
    · obtain ⟨t,p⟩ := h
      exact .inr ⟨M, show CleansAt M (score M) by rw [score_eq p]; exact p⟩
    · exact .inl (show score M = 0 by rw [score,dif_neg h])
  · intro N t h
    rw [← score_eq h]
    exact (maxTable m score).choose_spec N

end
end BusyBeaver.BlankFiveColors
