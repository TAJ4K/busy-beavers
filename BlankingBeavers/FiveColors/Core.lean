import Std

/-!
Two working states and m colors. A tape consists of two infinite streams
in head-relative order. The right stream includes the scanned cell.
The table is total, as in Drozd's strict blanking problem.

A useful simplification for this problem is that in a two-state machine
whose B0 instruction spins out, a B-blank endpoint certifies a *first*
blank. There is no need to propagate a nonempty-tape invariant through
any of the internal macro steps.
-/

namespace BusyBeaver.BlankFiveColors

inductive Q where | A | B deriving DecidableEq
inductive Dir where | L | R deriving DecidableEq
open Q Dir

abbrev Act (m : Nat) := Fin m × Dir × Q
abbrev Table (m : Nat) := Q → Fin m → Act m
abbrev Side (m : Nat) := Nat → Fin m

structure View (m : Nat) where
  q : Q
  l : Side m
  r : Side m

variable {m : Nat}

def push (x : Fin m) (u : Side m) : Side m
  | 0 => x
  | i+1 => u i

def rest (u : Side m) : Side m := fun i => u (i+1)

def copies (x : Fin m) (u : Side m) : Nat → Side m
  | 0 => u
  | n+1 => push x (copies x u n)

theorem copies_append (x : Fin m) (u : Side m) (n k : Nat) :
    copies x u (n+k) = copies x (copies x u n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (push x) ih

theorem copies_push (x : Fin m) (u : Side m) (n : Nat) :
    copies x (push x u) n = copies x u (n+1) := by
  rw [Nat.add_comm n, copies_append]
  rfl

theorem eta_side (u : Side m) : push (u 0) (rest u) = u := by
  funext i
  cases i <;> rfl

def step (M : Table m) (c : View m) : View m :=
  let (w,d,p) := M c.q (c.r 0)
  match d with
  | .L => ⟨p,rest c.l,push (c.l 0) (push w (rest c.r))⟩
  | .R => ⟨p,push w c.l,rest c.r⟩

def run (M : Table m) (u : View m) : Nat → View m
  | 0 => u
  | n+1 => step M (run M u n)

theorem run_add (M : Table m) (u : View m) (n k : Nat) :
    run M u (n+k) = run M (run M u n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,ih,run]

def Goes (M : Table m) (u : View m) (n : Nat) (v : View m) : Prop := run M u n = v

variable {M : Table m} {u v w : View m} {i j t : Nat}

theorem Goes.trans (a : Goes M u i v) (b : Goes M v j w) : Goes M u (i+j) w := by
  unfold Goes at *
  rw [run_add, a, b]

theorem Goes.time (a : Goes M u i v) (e : i=j) : Goes M u j v := e ▸ a

theorem Goes.nil (M : Table m) (u : View m) : Goes M u 0 u := rfl

theorem Goes.step (a : step M u=v) : Goes M u 1 v := a

variable [NeZero m]

def z : Side m := fun _ => 0

def blank (q : Q) : View m := ⟨q,z,z⟩

theorem push_z : push (m:=m) 0 z = z := by funext i; cases i <;> rfl

theorem zeroes (n : Nat) : copies (m:=m) 0 z n = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,push_z]

def IsBlank (c : View m) := ∃ q, c = blank q

/-- First blank after leaving the initial blank at step one. -/
def CleansAt (M : Table m) (t : Nat) : Prop :=
  1 < t ∧ IsBlank (run M (blank A) t) ∧
  ∀ i, 0 < i → i < t → ¬ IsBlank (run M (blank A) i)

theorem CleansAt.unique (h : CleansAt M i) (g : CleansAt M j) : i=j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact (g.2.2 i (by have := h.1; omega) a h.2.1).elim
  · exact a
  · exact (h.2.2 j (by have := g.1; omega) a g.2.1).elim

theorem spinout {x : Fin m} (h : M B 0=(x,L,B)) (ink : x ≠ 0)
    {i : Nat} (hi : 0<i) : ¬ IsBlank (run M (blank B) i) := by
  have inv (n : Nat) : ∃ r, run M (blank B) n = ⟨B,z,push 0 r⟩ := by
    induction n with
    | zero => exact ⟨z,by rw [push_z]; rfl⟩
    | succ n ih =>
      obtain ⟨r,e⟩ := ih
      refine ⟨push x r,?_⟩
      rw [run,e]
      change (let (w,d,p) := M B 0
              match d with
              | .L => View.mk p z (push 0 (push w r))
              | .R => View.mk p (push w z) r) = _
      rw [h]
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨r,e⟩ := inv i
    rintro ⟨q,hq⟩
    rw [run,e] at hq
    have obs := congrArg (fun u => u.r 1) hq
    apply ink
    simpa [step,push,h,z,blank] using obs

/-- No positive B-blank recurrence implies any B-blank endpoint is first.
An earlier A-blank would force a positive period of the B-blank itself. -/
theorem endpoint (fresh : ∀ i, 0<i → ¬ IsBlank (run M (blank B) i))
    (h : Goes M (blank A) t (blank B)) (long : 1<t) : CleansAt M t := by
  refine ⟨long,⟨B,h⟩,?_⟩
  unfold Goes at h
  rintro i hi lt ⟨q,e⟩
  cases q with
  | A =>
    apply fresh i hi
    refine ⟨B,?_⟩
    rw [← h, ← run_add, Nat.add_comm, run_add, e]
  | B =>
    apply fresh (t-i) (by omega)
    refine ⟨B,?_⟩
    rw [← e, ← run_add, Nat.add_sub_of_le (by omega), h,e]

theorem cleans {x : Fin m} (reflexive : M B 0=(x,L,B)) (ink : x ≠ 0)
    (h : Goes M (blank A) t (blank B)) (long : 1<t) : CleansAt M t :=
  endpoint (fun _ hi => spinout reflexive ink hi) h long

end BusyBeaver.BlankFiveColors
