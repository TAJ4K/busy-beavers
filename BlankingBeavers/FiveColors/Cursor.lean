import BlankingBeavers.FiveColors.Sweeps

/-!
Keep a short explicit prefix on each side of the head, plus the count
of trailing twos. The two macros apply at the right edge of the explicit
prefix. Every other operation performs exactly one primitive transition.
-/

namespace BusyBeaver.BlankFiveColors.Five
open Q Dir

abbrev Word := List (Fin 5)

def spell : Word → S → S
  | [], f => f
  | x::xs, f => push x (spell xs f)

def cons (w : Fin 5) (l : Word) : Word :=
  match l with
  | [] => if w.val = 0 then [] else [w]
  | _::_ => w::l

theorem spell_cons (w : Fin 5) (l : Word) :
    spell (cons w l) z = push w (spell l z) := by
  cases l with
  | nil =>
    by_cases h : w.val = 0
    · have e : w=0 := Fin.ext h
      subst w
      exact push_z.symm
    · simp [cons,h,spell]
  | cons => rfl

structure Cursor where
  q : Q
  l : Word
  r : Word
  n : Nat
  deriving DecidableEq

def Cursor.view (u : Cursor) : V :=
  ⟨u.q,spell u.l z, spell u.r (twos u.n)⟩

def asC (l : Word) (n : Nat) : Cursor := ⟨B,l.tail,[l.headD 0],n⟩

theorem view_asC (l : Word) (n : Nat) : (asC l n).view = C (spell l z) n := by
  cases l <;> rfl

def small (a : Act 5) (l r : Word) (n : Nat) : Cursor :=
  match a with
  | (w,R,p) => ⟨p,cons w l,r,n⟩
  | (w,L,p) => ⟨p,l.tail,l.headD 0 :: w :: r,n⟩

theorem small_ok (q : Q) (x : Fin 5) (l r : Word) (n : Nat) :
    T (Cursor.view ⟨q,l,x::r,n⟩) 1 (small (machine q x) l r n).view := by
  apply Goes.step
  change (let (w,d,p) := machine q x
          match d with
          | .L => View.mk p (rest (spell l z))
              (push (spell l z 0) (push w (spell r (twos n))))
          | .R => View.mk p (push w (spell l z)) (spell r (twos n))) = _
  cases e : machine q x with
  | mk w a =>
    cases a with
    | mk d p =>
      cases d with
      | L => cases l <;> rfl
      | R => simp only [small,Cursor.view,spell_cons]

def over : Cursor := ⟨B,[],[],0⟩
def start : Cursor := ⟨A,[],[],0⟩

def edge (q : Q) (l : Word) (n : Nat) : Nat × Cursor :=
  match q with
  | A =>
    let k := (n+1)/2
    let l' := if (n+1)%2=0 then l else 1::l
    (cost n, asC l' (1+7*k))
  | B =>
    match l with
    | [] => (n,over)
    | x::xs => (2*n+1,asC (x::xs) (n+1))

theorem edge_ok (q : Q) (l : Word) (n : Nat) :
    T (Cursor.view ⟨q,l,[],n⟩) (edge q l n).1 (edge q l n).2.view := by
  cases q with
  | B =>
    cases l with
    | nil =>
      have h := erase z n
      rw [zeroes] at h
      exact h
    | cons x xs =>
      simp only [edge,view_asC]
      exact rebound _ _
  | A =>
    have h := grow (spell l z) n
    simp only [edge,view_asC]
    by_cases e : (n+1)%2=0
    · rw [e] at h
      rw [if_pos e]
      exact h
    · rw [show (n+1)%2=1 by omega] at h
      rw [if_neg e]
      exact h

def localMove (q : Q) (x : Fin 5) (l r : Word) (n : Nat) : Cursor :=
  match q,r with
  | B,[] => if x.val=0 then asC l (n+1) else small (machine q x) l r n
  | _,_ => small (machine q x) l r n

theorem local_ok (q : Q) (x : Fin 5) (l r : Word) (n : Nat) :
    T (Cursor.view ⟨q,l,x::r,n⟩) 1 (localMove q x l r n).view := by
  cases q with
  | A => exact small_ok _ _ _ _ _
  | B =>
    cases r with
    | cons => exact small_ok _ _ _ _ _
    | nil =>
      by_cases e : x.val=0
      · have h : x=0 := Fin.ext e
        subst x
        change T _ _ (asC l (n+1)).view
        rw [view_asC]
        rfl
      · simp only [localMove,if_neg e]
        exact small_ok _ _ _ _ _

def advance (u : Cursor) : Nat × Cursor :=
  match u.r with
  | [] => edge u.q u.l u.n
  | x::xs => (1, localMove u.q x u.l xs u.n)

theorem advance_ok (u : Cursor) :
    T u.view (advance u).1 (advance u).2.view := by
  cases u with
  | mk q l r n =>
    cases r with
    | nil => exact edge_ok _ _ _
    | cons => exact local_ok _ _ _ _ _

/-- A fixed amount of fuel permits direct certificate checking.
The terminal cursor has a zero-cost self-loop. -/
def play : Nat → Nat → Cursor → Nat × Cursor
  | 0, t, u => (t,u)
  | k+1, t, u =>
    let (d,v) := advance u
    play k (t+d) v

theorem play_ok (k t : Nat) (u : Cursor) :
    ∀ v s, T v t u.view → play k t u = s →
    T v s.1 s.2.view := by
  induction k generalizing t u with
  | zero =>
    rintro v s h rfl
    exact h
  | succ k ih =>
    intro v s h e
    exact ih _ _ v s (h.trans (advance_ok u)) e

theorem play_add (a b t : Nat) (u : Cursor) :
    play (a+b) t u = play b (play a t u).1 (play a t u).2 := by
  induction a generalizing t u with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih _ _

theorem checked (k t : Nat) (h : play k 0 start = (t,over)) (long : 1<t) :
    CleansAt machine t :=
  cleans (x:=2) rfl (by decide)
    (play_ok k 0 start (blank A) (t,over) (Goes.nil _ _) h) long

end BusyBeaver.BlankFiveColors.Five
