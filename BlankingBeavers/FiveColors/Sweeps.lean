import BlankingBeavers.FiveColors.Core

/-!
Primitive-step derivation of the two unbounded macros for
`1RB4RA1RA4RB0LA_2LB3LA0RB4RA2RB`.

`C l n` has B scanning the nearest cell of l, with n twos to its right.
`D l n` has A scanning the first of n twos (or a blank if n = 0),
with l to its left. Each stream l is indexed outward from the boundary.
-/

namespace BusyBeaver.BlankFiveColors.Five
open Q Dir

def machine : Table 5
  | A, s => match s.val with
    | 0 => (1,R,B)
    | 1 => (4,R,A)
    | 2 => (1,R,A)
    | 3 => (4,R,B)
    | _ => (0,L,A)
  | B, s => match s.val with
    | 0 => (2,L,B)
    | 1 => (3,L,A)
    | 2 => (0,R,B)
    | 3 => (4,R,A)
    | _ => (2,R,B)

abbrev S := Side 5
abbrev V := View 5
abbrev T := Goes machine

def twos (n : Nat) : S := copies 2 z n
def C (l : S) (n : Nat) : V := ⟨B, rest l, push (l 0) (twos n)⟩
def D (l : S) (n : Nat) : V := ⟨A,l,twos n⟩

/-- B erases a right-hand block. -/
theorem erase (l : S) (n : Nat) :
    T ⟨B,l,twos n⟩ n ⟨B,copies 0 l n,z⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have one : T ⟨B,l,twos (n+1)⟩ 1 ⟨B,push 0 l,twos n⟩ := rfl
    have p := one.trans (ih (push 0 l))
    rw [copies_push,Nat.add_comm 1] at p
    exact p

/-- B rebuilds the block moving left. -/
theorem fill (l : S) (n k : Nat) :
    T (C (copies 0 l k) n) k (C l (n+k)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have one : T (C (copies 0 l (k+1)) n) 1 (C (copies 0 l k) (n+1)) := rfl
    have p := one.trans (ih (n+1))
    rw [show n+1+k=n+(k+1) by omega] at p
    exact p.time (by omega)

/-- Erase, turn on blank and restore the erased region. -/
theorem rebound (l : S) (n : Nat) :
    T ⟨B,l,twos n⟩ (2*n+1) (C l (n+1)) := by
  have one : T ⟨B,copies 0 l n,z⟩ 1 (C (copies 0 l n) 1) := rfl
  have p := ((erase l n).trans one).trans (fill l 1 n)
  rw [Nat.add_comm 1 n] at p
  exact p.time (by omega)

/-- A four temporarily becomes a two, then disappears. -/
theorem four (l : S) (n : Nat) :
    T (C (push 4 l) n) (4*n+7) (C l (n+3)) := by
  have a : T (C (push 4 l) n) 1 ⟨B,push 2 l,twos n⟩ := rfl
  have b : T (C (push 2 l) (n+1)) 1 ⟨B,push 0 l,twos (n+1)⟩ := rfl
  have c : T (C (push 0 l) (n+2)) 1 (C l (n+3)) := rfl
  have p := (((a.trans (rebound _ n)).trans b).trans (rebound _ (n+1))).trans c
  exact p.time (by omega)

/-- Two ones turn into two fours, ultimately gaining seven twos. -/
theorem pair (l : S) (n : Nat) :
    T (C (push 1 (push 1 l)) n) (10*n+38) (C l (n+7)) := by
  let r := twos n
  have a : T (C (push 1 (push 1 l)) n) 1 ⟨A,l,push 1 (push 3 r)⟩ := rfl
  have b : T ⟨A,l,push 1 (push 3 r)⟩ 1 ⟨A,push 4 l,push 3 r⟩ := rfl
  have c : T ⟨A,push 4 l,push 3 r⟩ 1 ⟨B,push 4 (push 4 l),r⟩ := rfl
  have p := ((a.trans b).trans c).trans (rebound _ n)
  have h := (p.trans (four _ (n+1))).trans (four _ (n+4))
  exact h.time (by omega)

/-- Iterating the pair rule gives a closed quadratic clock. -/
theorem pairs (l : S) (n k : Nat) :
    T (C (copies 1 l (2*k)) n) (35*k*k+(10*n+3)*k) (C l (n+7*k)) := by
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero,copies,Nat.add_zero]; exact Goes.nil _ _
  | succ k ih =>
    have p := pair (copies 1 l (2*k)) n
    have h := p.trans (ih (n+7))
    rw [show n+7+7*k=n+7*(k+1) by omega] at h
    rw [show 2*(k+1)=2*k+2 by omega]
    apply h.time
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- A moves to the right, turning twos into ones. -/
theorem forward (l : S) (n : Nat) :
    T (D l n) (n+2) (C (copies 1 l (n+1)) 1) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have one : T (D l (n+1)) 1 (D (push 1 l) n) := rfl
    have p := one.trans (ih (push 1 l))
    rw [copies_push] at p
    exact p.time (by omega)

def cost (n : Nat) :=
  let k := (n+1)/2
  n+2+35*k*k+13*k

theorem grow (l : S) (n : Nat) :
    T (D l n) (cost n) (C (copies 1 l ((n+1)%2)) (1+7*((n+1)/2))) := by
  have p := forward l n
  have e : copies 1 l (n+1) = copies 1 (copies 1 l ((n+1)%2)) (2*((n+1)/2)) := by
    rw [← copies_append, Nat.mod_add_div]
  rw [e] at p
  exact (p.trans (pairs _ 1 ((n+1)/2))).time (by unfold cost; dsimp; omega)

end BusyBeaver.BlankFiveColors.Five
