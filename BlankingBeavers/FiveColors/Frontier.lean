import BlankingBeavers.FiveColors.Core

/-!
A sufficient obstruction to blanking. Certain marks are protected at the
left edge of the visited region. When the machine reads one of them, it
can replace it by another protected mark going right or move left into a
state that is guaranteed to plant the next protected mark.

In particular no two-state completion of Daniel Yuan's 2024 table
`1RB3LA4RB0RB2LA_1LB2LA3LA1RA---` blanks, even after adding arbitrary
extra colors. Only A0, A1 and B1 are needed.
https://groups.google.com/g/busy-beaver-discuss/c/PGOBAz46K6I
-/

namespace BusyBeaver.BlankFiveColors.Frontier
open Q Dir

variable {m : Nat} [NeZero m] {M : Table m} {P : Fin m → Prop} {u : View m}

def Seed (M : Table m) (P : Fin m → Prop) (q : Q) : Prop :=
  ∃ x p, M q 0 = (x,R,p) ∧ P x

structure Protected (M : Table m) (P : Fin m → Prop) : Prop where
  ink : ¬P 0
  start : Seed M P A
  right : ∀ q x w p, P x → M q x=(w,R,p) → P w
  left : ∀ q x w p, P x → M q x=(w,L,p) → w≠0 ∧ Seed M P p

private def Guard (M : Table m) (P : Fin m → Prop) (u : View m) : Prop :=
  (∃ k, P (u.l k) ∧ ∀ j, k<j → u.l j=0) ∨
  (u.l=z ∧ P (u.r 0)) ∨
  (u.l=z ∧ u.r 0=0 ∧ Seed M P u.q)

private theorem markedL (h : Protected M P) (q : Q) (l r : Side m)
    (k : Nat) (a : P (l k)) (tail : ∀ j, k<j → l j=0) :
    Guard M P ⟨q,l,r⟩ ∧ ¬ IsBlank ⟨q,l,r⟩ := by
  refine ⟨.inl ⟨k,a,tail⟩,?_⟩
  rintro ⟨p,e⟩
  have b : l k=0 := congrFun (congrArg View.l e) k
  exact h.ink (b ▸ a)

private theorem markedR (h : Protected M P) (q : Q) (r : Side m)
    (a : P (r 0)) : Guard M P ⟨q,z,r⟩ ∧ ¬ IsBlank ⟨q,z,r⟩ := by
  refine ⟨.inr (.inl ⟨rfl,a⟩),?_⟩
  rintro ⟨p,e⟩
  have b : r 0=0 := congrFun (congrArg View.r e) 0
  exact h.ink (b ▸ a)

private theorem new_mark (h : Protected M P) {x : Fin m} (a : P x) (q : Q) (r : Side m) :
    Guard M P ⟨q,push x z,r⟩ ∧ ¬ IsBlank ⟨q,push x z,r⟩ := by
  apply markedL h q _ r 0 a
  intro j gt
  cases j with
  | zero => omega
  | succ => rfl

private theorem move (h : Protected M P) (g : Guard M P u) :
    Guard M P (step M u) ∧ ¬ IsBlank (step M u) := by
  obtain ⟨q,l,r⟩ := u
  rcases g with ⟨k,a,tail⟩|⟨hl,a⟩|⟨hl,b,s⟩
  · change P (l k) at a
    change ∀ j, k<j → l j=0 at tail
    obtain ⟨w,d,p,e⟩ : ∃ w d p, M q (r 0)=(w,d,p) := ⟨_,_,_,rfl⟩
    simp only [step,e]
    cases d with
    | R =>
      apply markedL h p _ _ (k+1) a
      intro j gt
      cases j with
      | zero => omega
      | succ j => exact tail j (by omega)
    | L =>
      cases k with
      | zero =>
        have hz : rest l=z := funext fun i => tail (i+1) (by omega)
        rw [hz]
        exact markedR h _ _ a
      | succ k =>
        apply markedL h p _ _ k a
        exact fun j gt => tail (j+1) (by omega)
  · change l=z at hl
    change P (r 0) at a
    subst l
    obtain ⟨w,d,p,e⟩ : ∃ w d p, M q (r 0)=(w,d,p) := ⟨_,_,_,rfl⟩
    simp only [step,e]
    cases d with
    | R => exact new_mark h (h.right _ _ _ _ a e) p _
    | L =>
      obtain ⟨ink,seed⟩ := h.left _ _ _ _ a e
      refine ⟨.inr (.inr ⟨rfl,rfl,seed⟩),?_⟩
      rintro ⟨_,eq⟩
      exact ink (congrFun (congrArg View.r eq) 1)
  · change l=z at hl
    change r 0=0 at b
    change Seed M P q at s
    subst l
    obtain ⟨x,p,e,a⟩ := s
    simp only [step,b,e]
    exact new_mark h a p _

theorem no_return (h : Protected M P) (n : Nat) (pos : 0<n) :
    ¬ IsBlank (run M (blank A) n) := by
  have inv (t : Nat) : Guard M P (run M (blank A) t) := by
    induction t with
    | zero => exact .inr (.inr ⟨rfl,rfl,h.start⟩)
    | succ t ih => exact (move h ih).1
  cases n with
  | zero => omega
  | succ n => exact (move h (inv n)).2

/-- An alphabet of any size can be used. No values outside the three
specified entries affect the conclusion. -/
theorem three_entries {x a b : Fin m} {p : Q}
    (init : M A 0=(x,R,p)) (ax : M A x=(a,L,A)) (bx : M B x=(b,L,A))
    (hx : x≠0) (ha : a≠0) (hb : b≠0) (n : Nat) (pos : 0<n) :
    ¬ IsBlank (run M (blank A) n) := by
  let P := fun y => y=x
  have s : Seed M P A := ⟨x,p,init,rfl⟩
  apply no_return (P:=P) _ _ pos
  refine ⟨Ne.symm hx,s,?_,?_⟩
  · intro q y w z hy e
    change y=x at hy
    subst y
    cases q <;> simp [ax,bx] at e
  · intro q y w z hy e
    change y=x at hy
    subst y
    cases q with
    | A => rw [ax] at e; cases e; exact ⟨ha,s⟩
    | B => rw [bx] at e; cases e; exact ⟨hb,s⟩

theorem yuan {M : Table 5}
    (a0 : M A 0=(1,R,B)) (a1 : M A 1=(3,L,A)) (b1 : M B 1=(2,L,A))
    (n : Nat) (pos : 0<n) : ¬ IsBlank (run M (blank A) n) :=
  three_entries a0 a1 b1 (by decide) (by decide) (by decide) n pos

#print axioms yuan

end BusyBeaver.BlankFiveColors.Frontier
