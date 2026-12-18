import Std

/-!
# Executable programs on a binary tape

A tape is encoded by two natural numbers. Instructions can write and
move, branch on a bit, and loop. The proofs give a finite-control
implementation of primitive recursion and unbounded least search.
No time bound is imposed on the predictor.
-/

/-! ## Tapes and finite transition tables -/

namespace BusyBeaver

abbrev Machine (n : Nat) := Fin n → Bool → Option (Fin n × Bool × Bool)

end BusyBeaver
namespace BusyBeaver.Merging

/-- The two natural numbers encode the bits nearest the head first. The
right half includes the scanned bit. Leading blanks need no storage. -/
structure View (n : Nat) where
  state : Fin n
  left : Nat
  right : Nat
deriving DecidableEq

def View.blank (s : Fin n) : View n := ⟨s,0,0⟩
def View.scan (v : View n) := v.right.testBit 0
def push (b : Bool) (k : Nat) := 2*k+b.toNat

@[simp] private theorem push_mod (b : Bool) (k : Nat) : decide (push b k % 2 = 1) = b := by
  cases b <;> simp [push,Nat.add_mod]

@[simp] private theorem push_div (b : Bool) (k : Nat) : push b k/2 = k := by
  cases b <;> simp [push] <;> omega

theorem push_zero (b : Bool) (k : Nat) : (push b k).testBit 0 = b := by
  cases b <;> simp [push,Nat.testBit_zero,Nat.add_mod]

theorem push_succ (b : Bool) (k i : Nat) : (push b k).testBit (i+1) = k.testBit i := by
  rw [Nat.testBit_succ]
  have eq : push b k/2 = k := by cases b <;> simp [push] <;> omega
  rw [eq]

def View.move (v : View n) (a : Fin n × Bool × Bool) : View n :=
  if a.2.2 then ⟨a.1,push a.2.1 v.left,v.right/2⟩
  else ⟨a.1,v.left/2,push (v.left.testBit 0) (push a.2.1 (v.right/2))⟩

def tick (M : Machine n) (v : View n) : Option (View n) :=
  (M v.state v.scan).map v.move

inductive Ends (M : Machine n) : View n → Nat → Prop where
  | halt {v} (h : tick M v = none) : Ends M v 1
  | next {v z t} (h : tick M v = some z) (tail : Ends M z t) : Ends M v (t+1)

end BusyBeaver.Merging

namespace BusyBeaver.Introspective

open Merging

abbrev z := push false
abbrev o := push true

def fill (b : Bool) : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => push b (fill b i x)

private abbrev zeros := fill false
abbrev ones := fill true

theorem fill_push (b : Bool) (i x : Nat) :
    fill b i (push b x) = push b (fill b i x) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [fill, ih]

private theorem zeros_empty (i : Nat) : zeros i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg z ih

theorem pop (b : Bool) (x : Nat) : push b x / 2 = x := by
  cases b <;> simp [push] <;> omega

theorem field_eq {a b x y : Nat} (h : ones a (z x) = ones b (z y)) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      change z x = z y at h
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h⟩
    | succ b =>
      change z x = o _ at h
      have := congrArg (fun u : Nat => u.testBit 0) h
      simp only [z, o, push_zero] at this
      contradiction
  | succ a ih =>
    cases b with
    | zero =>
      change o _ = z y at h
      have := congrArg (fun u : Nat => u.testBit 0) h
      simp only [z, o, push_zero] at this
      contradiction
    | succ b =>
      change o (ones a (z x)) = o (ones b (z y)) at h
      have eq := congrArg (· / 2) h
      simp only [o, pop] at eq
      exact ⟨congrArg Nat.succ (ih eq).1, (ih eq).2⟩

end BusyBeaver.Introspective

/-! ## Structured programs and compilation to binary tables -/

namespace BusyBeaver.Introspective.Code

open Merging

structure Tape where
  l : Nat
  r : Nat

def Tape.read (x : Tape) : Bool := x.r.testBit 0

def Tape.right (x : Tape) (b : Bool) : Tape := ⟨push b x.l,x.r/2⟩

def Tape.left (x : Tape) (b : Bool) : Tape :=
  ⟨x.l/2,push (x.l.testBit 0) (push b (x.r/2))⟩

theorem unpack_bit (x : Nat) : push (x.testBit 0) (x/2) = x := by
  simp only [push,Nat.testBit_zero]
  by_cases h : x%2=1 <;> simp [h] <;> omega

private theorem back (x : Tape) : (x.right x.read).left (x.right x.read).read = x := by
  cases x
  simp only [Tape.left,Tape.right,Tape.read,pop,push_zero,unpack_bit]

inductive Program where
  | right (write : Bool → Bool)
  | left (write : Bool → Bool)
  | seq (p q : Program)
  | branch (yes no : Program)
  | loop (body : Program)

scoped infixr:58 " ⋙ " => Program.seq

inductive Eval : Program → Tape → Tape → Prop where
  | right : Eval (.right w) x (x.right (w x.read))
  | left : Eval (.left w) x (x.left (w x.read))
  | seq (first : Eval p x y) (last : Eval q y v) : Eval (p ⋙ q) x v
  | yes (bit : x.read = true) (run : Eval p x y) : Eval (.branch p q) x y
  | no (bit : x.read = false) (run : Eval q x y) : Eval (.branch p q) x y
  | done (bit : x.read = false) : Eval (.loop p) x x
  | more (bit : x.read = true) (run : Eval p x y) (rest : Eval (.loop p) y v) :
      Eval (.loop p) x v

def width : Program → Nat
  | .right _ | .left _ => 1
  | .seq p q => width p + width q
  | .branch p q => 3 + width p + width q
  | .loop p => 3 + width p

private abbrev CodeTable := Nat → Bool → Option (Nat × Bool × Bool)

/- The three control states implement a conditional and its two possible
returns to the scanned cell. A loop uses the same test and jumps back
to it on leaving the body. -/
private def test (start yes no i : Nat) (b : Bool) : Option (Nat × Bool × Bool) :=
  if i = start then some (if b then start+1 else start+2,b,true)
  else some (if i = start+1 then yes else no,b,false)

private def layout : Program → Nat → Nat → CodeTable
  | .right w, _, out => fun _ b => some (out,w b,true)
  | .left w, _, out => fun _ b => some (out,w b,false)
  | .seq p q, base, out => fun i =>
    if i < base+width p then layout p base (base+width p) i
    else layout q (base+width p) out i
  | .branch p q, base, out => fun i =>
    if i < base+3 then test base (base+3) (base+3+width p) i
    else if i < base+3+width p then layout p (base+3) out i
    else layout q (base+3+width p) out i
  | .loop p, base, out => fun i =>
    if i < base+3 then test base (base+3) out i else layout p (base+3) base i

private def ix (bound i : Nat) : Fin (bound+1) := ⟨min i bound, by omega⟩

private def table (a : CodeTable) (bound : Nat) : Machine (bound+1) :=
  fun i b => (a i.val b).map fun v => (ix bound v.1,v.2.1,!v.2.2)

private def config (bound i : Nat) (x : Tape) : View (bound+1) :=
  ⟨ix bound i,x.r/2,push x.read x.l⟩

private theorem one {a : CodeTable} (h : i ≤ bound) (x : Tape)
    (act : a i x.read = some (j,w,d)) :
    tick (table a bound) (config bound i x) =
      some (config bound j (if d then x.right w else x.left w)) := by
  have eq : (ix bound i).val = i := Nat.min_eq_left h
  unfold Tape.read at act
  cases d <;> simp only [tick,config,View.scan,push_zero,table,eq,act,Option.map,View.move,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,Tape.right,Tape.left,
    Tape.read,pop,unpack_bit]

/-- An actual finite path between head-relative configurations.
The final tape, not only the time of a continuation, can be inspected. -/
inductive Route (M : Machine n) : View n → View n → Prop where
  | refl (v) : Route M v v
  | next {v z u} (h : tick M v=some z) (t : Route M z u) : Route M v u

theorem Route.then (a : Route M x y) (b : Route M y z') : Route M x z' := by
  induction a with
  | refl => exact b
  | next h _ ih => exact .next h (ih b)

theorem Route.run (a : Route M x y) (t : Nat) (r : Ends M y t) :
    ∃ u, t ≤ u ∧ Ends M x u := by
  induction a with
  | refl => exact ⟨_,Nat.le_refl _,r⟩
  | next h _ ih =>
    obtain ⟨u,le,e⟩ := ih r
    exact ⟨_,Nat.le_succ_of_le le,.next h e⟩

private def Segment (a : CodeTable) (bound i j : Nat) (x y : Tape) : Prop :=
  Route (table a bound) (config bound i x) (config bound j y)

private theorem Segment.step {a : CodeTable} (h : i ≤ bound)
    (act : a i x.read = some (j,w,d)) :
    Segment a bound i j x (if d then x.right w else x.left w) :=
  Route.next (one h x act) (.refl _)

private theorem Segment.then (u : Segment a bound i j x y) (v : Segment a bound j k y z') :
    Segment a bound i k x z' := Route.then u v

private theorem condition {a : CodeTable} (room : base+3 ≤ bound)
    (code : ∀ i, base ≤ i → i < base+3 → a i = test base yes no i) (x : Tape) :
    Segment a bound base (if x.read then yes else no) x x := by
  let j := if x.read then base+1 else base+2
  have f : a base x.read = some (j,x.read,true) := by
    rw [code base (by omega) (by omega)]
    simp [test,j]
  have hj : j = base+1 ∨ j = base+2 := by unfold j; split <;> simp
  have g (b) : a j b = some (if x.read then yes else no,b,false) := by
    rw [code j (by omega) (by omega)]
    cases e : x.read <;> simp [test, j, e]
  have l : Segment a bound base j x (x.right x.read) :=
    Segment.step (x := x) (by omega) f
  have r : Segment a bound j (if x.read then yes else no) (x.right x.read)
      ((x.right x.read).left (x.right x.read).read) :=
    Segment.step (x := x.right x.read) (by omega) (g _)
  rw [back] at r
  exact l.then r

private theorem compile_segment {a : CodeTable} (e : Eval p x y)
    (room : base+width p ≤ bound)
    (same : ∀ i, base ≤ i → i < base+width p → a i = layout p base out i) :
    Segment a bound base out x y := by
  induction e generalizing base out with
  | @right w x =>
    have eq := same base (by omega) (by simp [width])
    exact Segment.step (x := x) (d := true) (by omega) (by rw [eq]; rfl)
  | @left w x =>
    have eq := same base (by omega) (by simp [width])
    exact Segment.step (x := x) (d := false) (by omega) (by rw [eq]; rfl)
  | @seq p x y q v _ _ ih jh =>
    simp only [width] at room same
    refine (ih (base := base) (out := base+width p) (by omega) ?_).then (jh (by omega) ?_)
    · intro i lo hi
      simp only [same i lo (by omega),layout,if_pos hi]
    · intro i lo hi
      simp only [same i (by omega) (by omega),layout,if_neg (Nat.not_lt_of_ge lo)]
  | @yes p x y q bit _ ih =>
    simp only [width] at room same
    have testRun := condition (a := a) (base := base) (bound := bound)
      (yes := base+3) (no := base+3+width p) (by omega)
      (fun i lo hi => by simp only [same i lo (by omega),layout,if_pos hi]) x
    rw [if_pos bit] at testRun
    refine testRun.then (ih (by omega) ?_)
    intro i lo hi
    simp only [same i (by omega) (by omega),layout,if_neg (Nat.not_lt_of_ge lo),if_pos hi]
  | @no q x y p bit _ ih =>
    simp only [width] at room same
    have testRun := condition (a := a) (base := base) (bound := bound)
      (yes := base+3) (no := base+3+width p) (by omega)
      (fun i lo hi => by simp only [same i lo (by omega),layout,if_pos hi]) x
    simp only [bit, Bool.false_eq_true,if_false] at testRun
    refine testRun.then (ih (by omega) ?_)
    intro i lo hi
    simp only [same i (by omega) (by omega),layout,if_neg (show ¬ i < base+3 by omega),
      if_neg (Nat.not_lt_of_ge lo)]
  | @done p x bit =>
    simp only [width] at room same
    have testRun := condition (a := a) (base := base) (bound := bound)
      (yes := base+3) (no := out) (by omega)
      (fun i lo hi => by simp only [same i lo (by omega),layout,if_pos hi]) x
    simpa only [bit,Bool.false_eq_true,if_false] using testRun
  | @more p x y v bit _ _ ih jh =>
    have rest := jh room same
    simp only [width] at room same
    have testRun := condition (a := a) (base := base) (bound := bound)
      (yes := base+3) (no := out) (by omega)
      (fun i lo hi => by simp only [same i lo (by omega),layout,if_pos hi]) x
    rw [if_pos bit] at testRun
    refine testRun.then ((ih (by omega) ?_).then rest)
    intro i lo hi
    simp only [same i (by omega) (by omega),layout,if_neg (Nat.not_lt_of_ge lo)]

def field (a x : Nat) : Nat := ones a (z x)

def Run (p : Program) (x y : Nat) : Prop := Eval p ⟨0,x⟩ ⟨0,y⟩

theorem Run.then (h : Run p x y) (g : Run q y u) : Run (p ⋙ q) x u := .seq h g

private def full (p : Program) : CodeTable := fun i b =>
  if i = 0 then some (2,b,true)
  else if i = 1 then (if b then some (1,b,true) else none)
  else layout p 2 1 i b

def compiled (p : Program) : Machine (width p + 3) :=
  table (full p) (width p + 2)

private theorem output (p : Program) (n l r : Nat) :
    Ends (compiled p) (config (width p+2) 1 ⟨l,field n r⟩) (n+1) := by
  induction n generalizing l with
  | zero =>
    apply Ends.halt
    have idx : (ix (width p+2) 1).val = 1 := Nat.min_eq_left (by omega)
    simp only [tick,compiled,table,config,View.scan,push_zero,idx]
    rw [show (Tape.mk l (field 0 r)).read = false from push_zero false r]
    rfl
  | succ n ih =>
    let x : Tape := ⟨l,field (n+1) r⟩
    have bit : x.read = true := push_zero true _
    have rule : full p 1 x.read = some (1,true,true) := by rw [bit]; rfl
    have st := one (bound := width p+2) (by omega) x rule
    have e : x.right true = ⟨o l,field n r⟩ := by
      change Tape.mk (o l) (o (field n r) / 2) = _
      rw [pop]
    rw [if_pos rfl,e] at st
    exact .next st (ih _)

/-- Compilation is uniform in the input and the desired output. The
program need not terminate on every input. -/
theorem compiled_runs {p : Program} (run : Run p x (field n r)) :
    ∃ t, n < t ∧ Ends (compiled p) ⟨0,x,0⟩ t := by
  have part : Segment (full p) (width p+2) 2 1 ⟨0,x⟩ ⟨0,field n r⟩ := by
    apply compile_segment run (by omega)
    intro i lo _
    funext b
    simp [full,show i ≠ 0 by omega,show i ≠ 1 by omega]
  obtain ⟨t,h,e⟩ := Route.run part _ (output p n 0 r)
  have first : tick (compiled p) ⟨0,x,0⟩ =
      some (config (width p+2) 2 ⟨0,x⟩) := by
    simp [tick,compiled,table,View.scan,full,View.move,config,Tape.read]
    rfl
  exact ⟨t+1,by omega,.next first e⟩

/-! ## Calling a program as a subroutine

A port table is an ordinary transition table except that the next
state can be a call to the program. The program returns at a fixed
external state. This permits a variable-size data table and a fixed-size
interpreter to alternate without duplicating either of them. -/

abbrev Ports (n : Nat) :=
  Fin n → Bool → Option (Option (Fin n) × Bool × Bool)

private def linkedCode (p : Program) (out : Fin n) (M : Ports n) : CodeTable := fun i b =>
  if h : i < n then
    (M ⟨i,h⟩ b).map fun a => (a.1.elim n Fin.val,a.2.1,!a.2.2)
  else layout p n out.val i b

def link (p : Program) (out : Fin n) (M : Ports n) : Machine (n+width p+1) :=
  table (linkedCode p out M) (n+width p)

def label (p : Program) (q : Option (Fin n)) : Fin (n+width p+1) :=
  ix (n+width p) (q.elim n Fin.val)

theorem link_action (p : Program) (out : Fin n) (M : Ports n) (i : Fin n) (b : Bool) :
    link p out M (label p (some i)) b = (M i b).map (fun a => (label p a.1,a.2)) := by
  have num : (label p (some i)).val = i.val :=
    Nat.min_eq_left (show i.val ≤ n+width p by omega)
  simp only [link,table,num,linkedCode,dif_pos i.isLt]
  cases M i b with
  | none => rfl
  | some a =>
    obtain ⟨q,w,d⟩ := a
    cases d <;> rfl

def facing (q : Fin n) (x : Nat) : View n := ⟨q,x/2,push (x.testBit 0) 0⟩

theorem link_route {p : Program} {x y : Nat} (run : Run p x y)
    (out : Fin n) (M : Ports n) :
    Route (link p out M) (facing (label p none) x) (facing (label p (some out)) y) := by
  have part : Segment (linkedCode p out M) (n+width p) n out.val ⟨0,x⟩ ⟨0,y⟩ := by
    apply compile_segment run (Nat.le_refl _)
    intro i lo _
    funext b
    simp only [linkedCode,dif_neg (Nat.not_lt_of_ge lo)]
  exact part

theorem link_run {p : Program} {x y : Nat} (run : Run p x y)
    (out : Fin n) (M : Ports n) :
    ∀ t, Ends (link p out M) (facing (label p (some out)) y) t →
      ∃ u, t ≤ u ∧ Ends (link p out M) (facing (label p none) x) u :=
  (link_route run out M).run

end BusyBeaver.Introspective.Code

/-! ## Integers on a stack -/

namespace BusyBeaver.Introspective.Code

open Merging

def store (xs : List Nat) (r : Nat) : Nat := xs.foldr field r

private def cache (xs : List Nat) (l : Nat) : Nat := xs.foldl (fun u a => z (ones a u)) l

private theorem store_snoc (xs : List Nat) (a r : Nat) :
    store (xs ++ [a]) r = store xs (field a r) := by
  simp [store,List.foldr_append]

private theorem cache_snoc (xs : List Nat) (a : Nat) :
    cache (xs ++ [a]) 0 = z (ones a (cache xs 0)) := by
  simp [cache,List.foldl_append]

private theorem snoc {xs : List Nat} (h : xs.length = i+1) :
    ∃ ys a, xs = ys ++ [a] ∧ ys.length = i := by
  cases e : xs.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp e] at h
  | cons a ys =>
    have he := congrArg List.reverse e
    simp only [List.reverse_reverse,List.reverse_cons] at he
    exact ⟨ys.reverse,a,he,by simpa [he] using h⟩

private theorem cache_end (xs : List Nat) : (cache xs 0).testBit 0 = false := by
  cases h : xs.length with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    decide
  | succ i =>
    obtain ⟨ys,a,rfl,_⟩ := snoc h
    rw [cache_snoc]
    exact push_zero false _

private abbrev R := Tape.mk
private def L (l r : Nat) : Tape := R (l/2) (push (l.testBit 0) r)
private def next : Program := .right id
private def prev : Program := .left id
private def wr (w : Bool) : Program := .right (fun _ => w)
private def wl (w : Bool) : Program := .left (fun _ => w)

private theorem turn (b : Bool) (l r : Nat) : L (push b l) r = R l (push b r) := by
  simp only [L,pop,push_zero]

private theorem readL (l r : Nat) : (L l r).read = l.testBit 0 := push_zero _ _

private theorem fwd (l r : Nat) (b : Bool) :
    Eval next (R l (push b r)) (R (push b l) r) := by
  have h : Eval next (R l (push b r)) ((R l (push b r)).right (R l (push b r)).read) :=
    .right
  simpa only [Tape.right,Tape.read,push_zero,pop] using h

private theorem bwd (l r : Nat) (b : Bool) :
    Eval prev (L (push b l) r) (L l (push b r)) := by
  rw [turn]
  have h : Eval prev (R l (push b r)) ((R l (push b r)).left (R l (push b r)).read) :=
    .left
  simpa only [L,Tape.left,Tape.read,push_zero,pop] using h

private theorem goLeft (l r : Nat) : Eval prev (R l r) (L l r) := by
  have h : Eval prev (R l r) ((R l r).left (R l r).read) := .left
  simpa only [L,Tape.left,Tape.read,unpack_bit] using h

private theorem goRight (l r : Nat) : Eval next (L l r) (R l r) := by
  have h : Eval next (L l r) ((L l r).right (L l r).read) := .right
  simpa only [L,Tape.right,Tape.read,push_zero,pop,unpack_bit] using h

private theorem setR (l r : Nat) (b w : Bool) :
    Eval (wr w) (R l (push b r)) (R (push w l) r) := by
  have h : Eval (wr w) (R l (push b r)) ((R l (push b r)).right w) := .right
  simpa only [Tape.right,pop] using h

private theorem setL (l r : Nat) (b w : Bool) :
    Eval (wl w) (R l (push b r)) (L l (push w r)) := by
  have h : Eval (wl w) (R l (push b r)) ((R l (push b r)).left w) := .left
  simpa only [L,Tape.left,pop] using h

private theorem scanR (a l r : Nat) :
    Eval (.loop next) (R l (field a r)) (R (ones a l) (z r)) := by
  induction a generalizing l with
  | zero => exact .done (push_zero false r)
  | succ a ih =>
    have tail := ih (o l)
    simp only [ones,o,fill_push] at tail
    exact .more (push_zero true _) (fwd l (field a r) true) tail

private theorem scanL (a l r : Nat) (h : l.testBit 0 = false) :
    Eval (.loop prev) (L (ones a l) r) (L l (ones a r)) := by
  induction a generalizing r with
  | zero => exact .done ((readL _ _).trans h)
  | succ a ih =>
    have tail := ih (o r)
    simp only [ones,o,fill_push] at tail
    exact .more ((readL _ _).trans (push_zero true _)) (bwd (ones a l) r true) tail

def skip : Program := prev ⋙ next

theorem idle (x : Nat) : Run skip x x := .seq (goLeft 0 x) (goRight _ _)

private def enter : Nat → Program
  | 0 => skip
  | i+1 => .loop next ⋙ next ⋙ enter i

private theorem enter_spec (xs : List Nat) (l r : Nat) :
    Eval (enter xs.length) (R l (store xs r)) (R (cache xs l) r) := by
  induction xs generalizing l with
  | nil => exact .seq (goLeft _ _) (goRight _ _)
  | cons a xs ih =>
    exact .seq (scanR a l (store xs r)) (.seq (fwd _ _ false) (ih _))

private def backtrack : Nat → Program
  | 0 => next
  | i+1 => prev ⋙ .loop prev ⋙ backtrack i

private theorem backtrack_spec (i : Nat) (xs : List Nat) (r : Nat) (len : xs.length=i) :
    Eval (backtrack i) (L (cache xs 0) r) (R 0 (store xs r)) := by
  induction i generalizing xs r with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    exact goRight _ _
  | succ i ih =>
    obtain ⟨ys,a,rfl,hy⟩ := snoc len
    rw [store_snoc,cache_snoc]
    exact .seq (bwd _ _ false)
      (.seq (scanL a _ (z r) (cache_end ys)) (ih ys (field a r) hy))

private def leave (i : Nat) : Program := prev ⋙ backtrack i

private theorem leave_spec (xs : List Nat) (r : Nat) :
    Eval (leave xs.length) (R (cache xs 0) r) (R 0 (store xs r)) :=
  .seq (goLeft _ _) (backtrack_spec _ xs r rfl)

/- Insert a bit on the far side of the cached prefix. At each delimiter
we consume the next field and propagate its leading bit one place back. -/
private def insertAt : Nat → Bool → Program
  | 0, w => wr w ⋙ prev
  | i+1, w => wl w ⋙ .branch (wl false ⋙ .loop prev ⋙ insertAt i true) (insertAt i false)

private theorem insert_spec (i : Nat) (xs : List Nat) (len : xs.length=i)
    (w : Bool) (r : Nat) :
    Eval (insertAt i w) (L (cache xs 0) r) (R 0 (store xs (push w r))) := by
  induction i generalizing xs w r with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    have e := goLeft (push w 0) r
    rw [turn] at e
    exact .seq (setR 0 r false w) e
  | succ i ih =>
    obtain ⟨ys,a,rfl,hy⟩ := snoc len
    rw [store_snoc,cache_snoc,turn]
    refine .seq (setL _ r false w) ?_
    cases a with
    | zero => exact .no ((readL _ _).trans (cache_end ys)) (ih ys hy false _)
    | succ a =>
      apply Eval.yes ((readL _ _).trans (push_zero true _))
      rw [turn]
      exact .seq (setL _ _ true false) (.seq (scanL a _ _ (cache_end ys)) (ih ys hy true _))

/- Propagate a one-cell hole back through a unary field. -/
private def pull := Program.loop (next ⋙ wl true ⋙ prev)

private theorem pull_spec (a l r : Nat) (h : l.testBit 0 = false) (b : Bool) :
    ∃ c, Eval pull (L (ones a l) (push b r)) (L l (push c (ones a r))) := by
  induction a generalizing b r with
  | zero => exact ⟨b,.done ((readL _ _).trans h)⟩
  | succ a ih =>
    obtain ⟨c,e⟩ := ih (o r) true
    simp only [o,ones,fill_push] at e
    refine ⟨c,.more ((readL _ _).trans (push_zero true _)) ?_ e⟩
    exact .seq (goRight _ _) (.seq (setL _ _ b true) (bwd _ _ true))

private def eraseAt : Nat → Program
  | 0 => wr false
  | i+1 => wl false ⋙ prev ⋙ pull ⋙ next ⋙ eraseAt i

private theorem erase_spec (i : Nat) (xs : List Nat) (len : xs.length=i)
    (b : Bool) (r : Nat) :
    Eval (eraseAt i) (R (cache xs 0) (push b r)) (R 0 (store xs r)) := by
  induction i generalizing xs b r with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    exact setR 0 r b false
  | succ i ih =>
    obtain ⟨ys,a,rfl,hy⟩ := snoc len
    rw [store_snoc,cache_snoc]
    obtain ⟨c,e⟩ := pull_spec a _ (z r) (cache_end ys) false
    exact .seq (setL _ _ b false) (.seq (bwd _ _ false)
      (.seq e (.seq (goRight _ _) (ih ys hy c _))))

def inc (i : Nat) : Program := enter i ⋙ prev ⋙ insertAt i true
def dec (i : Nat) : Program := enter i ⋙ eraseAt i
def pushZero : Program := prev
def dropTop : Program := .loop (wr false) ⋙ wr false

theorem inc_field (xs : List Nat) (a r : Nat) :
    Run (inc xs.length) (store xs (field a r)) (store xs (field (a+1) r)) :=
  .seq (enter_spec _ _ _) (.seq (goLeft _ _) (insert_spec _ xs rfl true _))

theorem dec_field (xs : List Nat) (a r : Nat) :
    Run (dec xs.length) (store xs (field (a+1) r)) (store xs (field a r)) :=
  .seq (enter_spec _ _ _) (erase_spec _ xs rfl true _)

theorem drop_bit (xs : List Nat) (b : Bool) (r : Nat) :
    Run (dec xs.length) (store xs (push b r)) (store xs r) :=
  .seq (enter_spec _ _ _) (erase_spec _ xs rfl b _)

theorem push_zero_field (x : Nat) : Run pushZero x (field 0 x) := goLeft 0 x

theorem drop_field (a x : Nat) : Run dropTop (field a x) x := by
  suffices Eval (.loop (wr false)) (R 0 (field a x)) (R 0 (z x)) from
    .seq this (setR _ _ false false)
  induction a with
  | zero => exact .done (push_zero false _)
  | succ a ih => exact .more (push_zero true _) (setR 0 _ true false) ih

/-- A while loop testing counter i. Every iteration enters the body with
the entire stack restored. -/
def loopAt (i : Nat) (p : Program) :=
  enter i ⋙ .loop (leave i ⋙ p ⋙ enter i) ⋙ leave i

inductive Repeat (i : Nat) (p : Program) : Nat → Nat → Prop where
  | done (len : xs.length = i) :
      Repeat i p (store xs (field 0 r)) (store xs (field 0 r))
  | step (len : xs.length = i) (run : Run p (store xs (field (a+1) r)) y)
      (tail : Repeat i p y x) : Repeat i p (store xs (field (a+1) r)) x

theorem Repeat.run (h : Repeat i p x y) : Run (loopAt i p) x y := by
  suffices ∃ v w, Eval (enter i) (R 0 x) v ∧ Eval (.loop (leave i ⋙ p ⋙ enter i)) v w ∧
      Eval (leave i) w (R 0 y) by
    obtain ⟨_,_,a,b,c⟩ := this
    exact .seq a (.seq b c)
  induction h with
  | @done xs r len =>
    subst i
    exact ⟨_,_,enter_spec xs _ _,.done (push_zero false r),leave_spec xs _⟩
  | @step xs a r u y len run _ ih =>
    subst i
    obtain ⟨v,w,e,f,g⟩ := ih
    exact ⟨_,w,enter_spec xs _ _,.more (push_zero true _)
      (.seq (leave_spec xs _) (.seq run e)) f,g⟩

/-- Clear a counter, retaining its delimiter. -/
def clearAt (i : Nat) := loopAt i (dec i)

theorem clear_field (xs : List Nat) (a r : Nat) :
    Run (clearAt xs.length) (store xs (field a r)) (store xs (field 0 r)) := by
  apply Repeat.run
  induction a with
  | zero => exact .done rfl
  | succ a ih => exact .step rfl (dec_field xs a r) ih

/-- Delete a counter, including its delimiter. -/
def dropAt (i : Nat) := clearAt i ⋙ dec i

theorem drop_at_field (xs : List Nat) (a r : Nat) :
    Run (dropAt xs.length) (store xs (field a r)) (store xs r) :=
  (clear_field xs a r).then (.seq (enter_spec xs _ _) (erase_spec _ xs rfl false _))

private def moveFromTop (i : Nat) := loopAt 0 (dec 0 ⋙ inc (i+1)) ⋙ dropTop

private theorem move_field (xs : List Nat) (a b r : Nat) :
    Run (moveFromTop xs.length) (field a (store xs (field b r))) (store xs (field (b+a) r)) := by
  suffices Repeat 0 (dec 0 ⋙ inc (xs.length+1)) (field a (store xs (field b r)))
      (field 0 (store xs (field (b+a) r))) from this.run.then (drop_field _ _)
  induction a generalizing b with
  | zero => exact .done (xs := []) rfl
  | succ a ih =>
    rw [show b+(a+1) = b+1+a by omega]
    exact .step (xs := []) rfl ((dec_field [] _ _).then (inc_field (a::xs) b r)) (ih (b+1))

/-- Pop the top register and use its contents to replace register i in
the remaining stack. -/
def replace (i : Nat) := clearAt (i+1) ⋙ moveFromTop i

theorem replace_field (xs : List Nat) (a b r : Nat) :
    Run (replace xs.length) (field a (store xs (field b r))) (store xs (field a r)) := by
  have e := move_field xs a 0 r
  rw [Nat.zero_add] at e
  exact (clear_field (a::xs) b r).then e

/-- Copy a register by transferring it to two temporary top registers,
then transferring one copy back. -/
def dup (i : Nat) :=
  pushZero ⋙ pushZero ⋙ loopAt (i+2) (dec (i+2) ⋙ inc 0 ⋙ inc 1) ⋙ moveFromTop (i+1)

theorem dup_field (xs : List Nat) (a r : Nat) :
    Run (dup xs.length) (store xs (field a r)) (field a (store xs (field a r))) := by
  have split (b j : Nat) : Repeat (xs.length+2) (dec (xs.length+2) ⋙ inc 0 ⋙ inc 1)
      (field j (field j (store xs (field b r))))
      (field (j+b) (field (j+b) (store xs (field 0 r)))) := by
    induction b generalizing j with
    | zero => exact .done (xs := j::j::xs) rfl
    | succ b ih =>
      rw [show j+(b+1) = j+1+b by omega]
      exact .step (xs := j::j::xs) rfl
        ((dec_field (j::j::xs) b r).then
          ((inc_field [] j _).then (inc_field [j+1] j _))) (ih (j+1))
  have e := (split a 0).run
  have f := move_field (a::xs) a 0 r
  rw [Nat.zero_add] at e f
  exact (push_zero_field _).then ((push_zero_field _).then (e.then f))

def peel (x : Nat) : Nat × Nat :=
  if x%2 = 1 then
    let u := peel (x/2)
    (u.1+1,u.2)
  else (0,x/2)
termination_by x
decreasing_by omega

theorem field_peel (x : Nat) : field (peel x).1 (peel x).2 = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2 = 1
    · rw [peel,if_pos h]
      change o (field (peel (x/2)).1 (peel (x/2)).2) = x
      rw [ih (x/2) (by omega)]
      simp [o,push]
      omega
    · rw [peel,if_neg h]
      change z (x/2) = x
      simp [z,push]
      omega

theorem peel_field (a r : Nat) : peel (field a r) = (a,r) := by
  have e := field_eq (a := (peel (field a r)).1) (b := a)
    (x := (peel (field a r)).2) (y := r) (field_peel _)
  exact Prod.ext e.1 e.2

/-- As usual, an empty suffix of the tape denotes infinitely many zero
registers. Thus register access is total. -/
def peek : Nat → Nat → Nat
  | 0,x => (peel x).1
  | i+1,x => peek i (peel x).2

@[simp] theorem peek_zero (a r : Nat) : peek 0 (field a r) = a := by
  simp only [peek,peel_field]

@[simp] theorem peek_succ (i a r : Nat) : peek (i+1) (field a r) = peek i r := by
  simp only [peek,peel_field]

theorem split_stack (i x : Nat) : ∃ xs r, xs.length = i ∧ x = store xs (field (peek i x) r) := by
  induction i generalizing x with
  | zero => exact ⟨[],(peel x).2,rfl,(field_peel x).symm⟩
  | succ i ih =>
    obtain ⟨xs,r,e,tail⟩ := ih (peel x).2
    refine ⟨(peel x).1::xs,r,by simp [e],?_⟩
    change x = field (peel x).1 (store xs (field (peek i (peel x).2) r))
    exact (field_peel x).symm.trans (congrArg (field (peel x).1) tail)

theorem dup_spec (i x : Nat) : Run (dup i) x (field (peek i x) x) := by
  obtain ⟨xs,r,h,e⟩ := split_stack i x
  have run := dup_field xs (peek i x) r
  rwa [h,←e] at run

end BusyBeaver.Introspective.Code

/-! ## Arithmetic, primitive recursion and bounded tests -/

namespace BusyBeaver.Introspective.Code

open Merging

abbrev Env := Nat → Nat

def vars (ρ : Nat → Nat) (x : Nat) : Env := fun i => peek (ρ i) x

def Expr (f : Env → Nat) : Prop :=
  ∀ ρ : Nat → Nat, ∃ p, ∀ x, Run p x (field (f (vars ρ x)) x)

abbrev Unary (f : Nat → Nat) : Prop :=
  ∀ {x : Env → Nat}, Expr x → Expr (fun e => f (x e))

abbrev Binary (f : Nat → Nat → Nat) : Prop :=
  ∀ {x y : Env → Nat}, Expr x → Expr y → Expr (fun e => f (x e) (y e))

abbrev Ternary (f : Nat → Nat → Nat → Nat) : Prop :=
  ∀ {x y u : Env → Nat}, Expr x → Expr y → Expr u → Expr (fun e => f (x e) (y e) (u e))

def fold (a : Nat) (step : Nat → Nat → Nat) : Nat → Nat
  | 0 => a
  | n+1 => step n (fold a step n)

def base (e : Env) : Env := fun i => e (i+2)

namespace Expr

variable {f g h : Env → Nat}

theorem congr (hf : Expr f) (eq : ∀ e, f e = g e) : Expr g := funext eq ▸ hf

theorem reindex (hf : Expr f) (σ : Nat → Nat) : Expr (fun e => f (fun i => e (σ i))) :=
  fun ρ => hf (fun i => ρ (σ i))

theorem under (hf : Expr f) : Expr (fun e => f (base e)) := hf.reindex (· + 2)

theorem var (i : Nat) : Expr (fun e => e i) :=
  fun ρ => ⟨dup (ρ i),dup_spec (ρ i)⟩

theorem succ (hf : Expr f) : Expr (fun e => f e + 1) := by
  intro ρ
  obtain ⟨p,hp⟩ := hf ρ
  exact ⟨p ⋙ inc 0,fun x => (hp x).then (inc_field [] _ _)⟩

theorem const (a : Nat) : Expr (fun _ => a) := by
  induction a with
  | zero => exact fun _ => ⟨pushZero,push_zero_field⟩
  | succ a ih => exact ih.succ

private theorem pred_field (a x : Nat) :
    Run (.branch (dec 0) skip) (field a x) (field (a-1) x) := by
  cases a with
  | zero => exact .no (push_zero false _) (idle _)
  | succ a => exact .yes (push_zero true _) (dec_field [] a _)

theorem pred (hf : Expr f) : Expr (fun e => f e - 1) := by
  intro ρ
  obtain ⟨p,hp⟩ := hf ρ
  exact ⟨p ⋙ .branch (dec 0) skip,fun x => (hp x).then (pred_field _ _)⟩

theorem iteZero (hf : Expr f) (hg : Expr g) (hh : Expr h) :
    Expr (fun e => if f e = 0 then g e else h e) := by
  intro ρ
  obtain ⟨p,hp⟩ := hf ρ
  obtain ⟨q,hq⟩ := hg ρ
  obtain ⟨v,hv⟩ := hh ρ
  refine ⟨p ⋙ .branch (dropTop ⋙ v) (dropTop ⋙ q),?_⟩
  intro x
  refine (hp x).then ?_
  dsimp only
  cases e : f (vars ρ x) with
  | zero => exact .no (push_zero false _) ((drop_field 0 x).then (hq x))
  | succ a => exact .yes (push_zero true _) ((drop_field (a+1) x).then (hv x))

private def bodyEnv (ρ : Nat → Nat) : Nat → Nat
  | 0 => 1
  | 1 => 2
  | i+2 => ρ i + 3

private theorem body_inputs (ρ : Nat → Nat) (x i a u : Nat) :
    let e := vars (bodyEnv ρ) (field u (field i (field a x)))
    base e = vars ρ x ∧ e 0 = i ∧ e 1 = a := by
  refine ⟨?_,?_,?_⟩
  · funext j
    simp only [base,vars,bodyEnv,peek_succ]
  · simp only [vars,bodyEnv,peek_succ,peek_zero]
  · simp only [vars,bodyEnv,peek_succ,peek_zero]

private theorem counted {p : Program} (x : Nat) (step : Nat → Nat → Nat)
    (body : ∀ u i a, Run p (field u (field i (field a x)))
      (field (step i a) (field u (field i (field a x))))) (start n : Nat) :
    Run (loopAt 0 (dec 0 ⋙ p ⋙ replace 2 ⋙ inc 1) ⋙ dropTop ⋙ dropTop)
      (field n (field 0 (field start x))) (field (fold start step n) x) := by
  let F := fold start step
  have steps (u i : Nat) :
      Repeat 0 (dec 0 ⋙ p ⋙ replace 2 ⋙ inc 1) (field u (field i (field (F i) x)))
        (field 0 (field (i+u) (field (F (i+u)) x))) := by
    induction u generalizing i with
    | zero => exact .done (xs := []) rfl
    | succ u ih =>
      rw [show i+(u+1) = i+1+u by omega]
      refine .step (xs := []) rfl ?_ (ih (i+1))
      exact (dec_field [] _ _).then ((body u i (F i)).then
        ((replace_field [u,i] _ _ _).then (inc_field [u] i _)))
  have h := (steps n 0).run
  rw [Nat.zero_add] at h
  exact h.then ((drop_field 0 _).then (drop_field n _))

/-- Primitive recursion. The step sees the index in variable zero, the
accumulator in variable one, and the original variables from two on. -/
theorem recursor (ha : Expr f) (hn : Expr g) {step : Env → Nat → Nat → Nat}
    (hb : Expr (fun e => step (base e) (e 0) (e 1))) :
    Expr (fun e => fold (f e) (step e) (g e)) := by
  intro ρ
  obtain ⟨a,ia⟩ := ha ρ
  obtain ⟨c,ic⟩ := hn (fun j => ρ j+2)
  obtain ⟨b,ib⟩ := hb (bodyEnv ρ)
  refine ⟨a ⋙ pushZero ⋙ c ⋙ loopAt 0 (dec 0 ⋙ b ⋙ replace 2 ⋙ inc 1) ⋙
    dropTop ⋙ dropTop,?_⟩
  intro x
  have enter := ic (field 0 (field (f (vars ρ x)) x))
  have rest : vars (fun j => ρ j+2) (field 0 (field (f (vars ρ x)) x)) = vars ρ x := by
    funext i
    simp only [vars,peek_succ]
  rw [rest] at enter
  refine (ia x).then ((push_zero_field _).then (enter.then (counted x (step (vars ρ x)) ?_ _ _)))
  intro u i a'
  obtain ⟨e,h,j⟩ := body_inputs ρ x i a' u
  have h' := ib (field u (field i (field a' x)))
  simpa only [e,h,j] using h'

theorem add (hf : Expr f) (hg : Expr g) : Expr (fun e => f e + g e) := by
  apply (recursor hf hg (step := fun _ _ a => a+1) (var 1).succ).congr
  intro e
  induction g e with
  | zero => rfl
  | succ n ih => rw [fold,ih]; omega

theorem sub (hf : Expr f) (hg : Expr g) : Expr (fun e => f e - g e) := by
  apply (recursor hf hg (step := fun _ _ a => a-1) (var 1).pred).congr
  intro e
  induction g e with
  | zero => rfl
  | succ n ih => rw [fold,ih]; omega

theorem mul (hf : Expr f) (hg : Expr g) : Expr (fun e => f e * g e) := by
  apply (recursor (const 0) hg (step := fun e _ a => a+f e)
    ((var 1).add hf.under)).congr
  intro e
  induction g e with
  | zero => rfl
  | succ n ih => rw [fold,ih,Nat.mul_succ]

theorem pow (hf : Expr f) (hg : Expr g) : Expr (fun e => f e ^ g e) := by
  apply (recursor (const 1) hg (step := fun e _ a => a*f e)
    ((var 1).mul hf.under)).congr
  intro e
  induction g e with
  | zero => rfl
  | succ n ih => rw [fold,ih,Nat.pow_succ]

end Expr

/-- Indicators are specifications, even for undecided propositions.
A proof of Test supplies a program actually computing the indicator. -/
noncomputable def flag (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

@[simp] theorem flag_true (h : p) : flag p = 1 := by simp [flag,h]
@[simp] theorem flag_false (h : ¬p) : flag p = 0 := by simp [flag,h]

def Test (p : Env → Prop) : Prop := Expr (fun e => flag (p e))

namespace Test
variable {p q : Env → Prop} {f g : Env → Nat}

theorem congr (hp : Test p) (eq : ∀ e, p e ↔ q e) : Test q :=
  (funext (fun e => propext (eq e))) ▸ hp

theorem under (hp : Test p) : Test (fun e => p (base e)) := Expr.under hp

theorem ite (hp : Test p) (hf : Expr f) (hg : Expr g) [d : ∀ e, Decidable (p e)] :
    Expr (fun e => if p e then f e else g e) := by
  apply (Expr.iteZero hp hg hf).congr
  intro e
  by_cases b : p e <;> simp [b]

theorem neg (hp : Test p) : Test (fun e => ¬p e) := by
  apply (Expr.iteZero hp (Expr.const 1) (Expr.const 0)).congr
  intro e
  by_cases b : p e <;> simp [b,flag]

theorem both (hp : Test p) (hq : Test q) : Test (fun e => p e ∧ q e) := by
  apply (Expr.iteZero hp (Expr.const 0) hq).congr
  intro e
  by_cases b : p e <;> by_cases c : q e <;> simp [b,c]

theorem either (hp : Test p) (hq : Test q) : Test (fun e => p e ∨ q e) := by
  apply (Expr.iteZero hp hq (Expr.const 1)).congr
  intro e
  by_cases b : p e <;> by_cases c : q e <;> simp [b,c]

theorem isZero (hf : Expr f) : Test (fun e => f e = 0) := by
  apply (hf.iteZero (Expr.const 1) (Expr.const 0)).congr
  intro e
  simp [flag]

theorem le (hf : Expr f) (hg : Expr g) : Test (fun e => f e ≤ g e) :=
  (isZero (hf.sub hg)).congr fun _ => Nat.sub_eq_zero_iff_le

theorem lt (hf : Expr f) (hg : Expr g) : Test (fun e => f e < g e) :=
  le hf.succ hg

theorem eq (hf : Expr f) (hg : Expr g) : Test (fun e => f e = g e) :=
  ((le hf hg).both (le hg hf)).congr fun _ => Nat.le_antisymm_iff.symm

end Test

/-- Count the integers in [0,n) satisfying p. -/
noncomputable def tally (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => tally p n + flag (p n)

theorem tally_mono (p : Nat → Prop) (h : n ≤ m) : tally p n ≤ tally p m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tally]; omega

theorem tally_pos {p : Nat → Prop} : 0 < tally p n ↔ ∃ i < n, p i := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    by_cases h : p n
    · rw [flag_true h]
      exact ⟨fun _ => ⟨n,by omega,h⟩,fun _ => by omega⟩
    · rw [flag_false h,Nat.add_zero,ih]
      constructor
      · rintro ⟨i,hi,hp⟩
        exact ⟨i,by omega,hp⟩
      · rintro ⟨i,hi,hp⟩
        have : i ≠ n := fun e => h (e ▸ hp)
        exact ⟨i,by omega,hp⟩

theorem Expr.count {p : Env → Nat → Prop} {n : Env → Nat} (hn : Expr n)
    (hp : Test (fun e => p (base e) (e 0))) : Expr (fun e => tally (p e) (n e)) := by
  apply (Expr.recursor (Expr.const 0) hn (step := fun e j a => a + flag (p e j))
    ((Expr.var 1).add hp)).congr
  intro e
  induction n e with
  | zero => rfl
  | succ n ih => rw [fold,tally,ih]

theorem Test.exists_lt {p : Env → Nat → Prop} {n : Env → Nat} (hn : Expr n)
    (hp : Test (fun e => p (base e) (e 0))) : Test (fun e => ∃ i < n e, p e i) :=
  (Test.lt (Expr.const 0) (hn.count (p := p) hp)).congr fun _ => tally_pos

/-- The largest positive hit at most n, or zero when there is none. -/
noncomputable def lastHit (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if flag (p (n+1)) = 0 then lastHit p n else n+1

theorem lastHit_eq {p : Nat → Prop} (le : a ≤ n) (yes : p a)
    (above : ∀ j, a < j → j ≤ n → ¬p j) : lastHit p n = a := by
  induction n with
  | zero => rw [lastHit]; omega
  | succ n ih =>
    rw [lastHit]
    by_cases h : a = n+1
    · subst a
      simp [yes]
    · rw [flag_false (above _ (by omega : a < n+1) (by omega)),if_pos rfl]
      exact ih (by omega) (fun _ h₁ h₂ => above _ h₁ (by omega))

theorem Expr.last {p : Env → Nat → Prop} {n : Env → Nat} (hn : Expr n)
    (hp : Test (fun e => p (base e) (e 0 + 1))) : Expr (fun e => lastHit (p e) (n e)) := by
  apply (Expr.recursor (Expr.const 0) hn
    (step := fun e j a => if flag (p e (j+1)) = 0 then a else j+1)
    (Expr.iteZero hp (Expr.var 1) (Expr.var 0).succ)).congr
  intro e
  induction n e with
  | zero => rfl
  | succ n ih => rw [fold,lastHit,ih]

theorem Expr.div {f g : Env → Nat} (hf : Expr f) (hg : Expr g) :
    Expr (fun e => f e / g e) := by
  have search := hf.last (p := fun e j => j*g e ≤ f e)
    (Test.le ((Expr.var 0).succ.mul hg.under) hf.under)
  apply (hg.iteZero (Expr.const 0) search).congr
  intro e
  by_cases h : g e = 0
  · simp [h]
  · rw [if_neg h]
    exact lastHit_eq (Nat.div_le_self _ _) (Nat.div_mul_le_self _ _)
      (fun _ hj _ => Nat.not_le.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mp hj))

theorem Expr.mod {f g : Env → Nat} (hf : Expr f) (hg : Expr g) :
    Expr (fun e => f e % g e) :=
  (hf.sub ((hf.div hg).mul hg)).congr fun _ => Nat.mod_eq_sub_div_mul.symm

end BusyBeaver.Introspective.Code

/-! ## Pairing, unbounded search and effective predicates -/

namespace BusyBeaver.Introspective.Code
open Merging

/-- Executable predicates can be applied to any two computed integers. -/
def Testable (P : Nat → Nat → Prop) : Prop :=
  ∀ {f g : Env → Nat}, Expr f → Expr g → Test (fun e => P (f e) (g e))

theorem Testable.both (a : Testable P) (b : Testable Q) :
    Testable (fun n t => P n t ∧ Q n t) :=
  fun hf hg => (a hf hg).both (b hf hg)

theorem Testable.neg (a : Testable P) : Testable (fun n t => ¬P n t) :=
  fun hf hg => (a hf hg).neg

def digit (b x i : Nat) := x / b^i % b

def pair (a b : Nat) := (a+b)*(a+b)+a
noncomputable def root (x : Nat) := lastHit (fun j => j*j ≤ x) x
noncomputable def fst (x : Nat) := x - root x * root x
noncomputable def snd (x : Nat) := root x - fst x

theorem root_pair (a b : Nat) : root (pair a b) = a+b := by
  let s := a+b
  have low : s ≤ s*s := by
    by_cases h : s = 0
    · simp [h]
    · simpa using Nat.mul_le_mul_left s (show 1≤s by omega)
  apply lastHit_eq (a := s)
  · unfold pair
    dsimp [s] at *
    omega
  · exact Nat.le_add_right _ _
  · intro j hj _
    have h := Nat.mul_le_mul hj hj
    rw [Nat.succ_mul,Nat.mul_succ] at h
    unfold pair
    dsimp [s] at *
    omega

@[simp] theorem fst_pair (a b : Nat) : fst (pair a b) = a := by
  rw [fst,root_pair,pair]
  omega

@[simp] theorem snd_pair (a b : Nat) : snd (pair a b) = b := by
  rw [snd,root_pair,fst_pair]
  omega

theorem expr_pair : Binary pair := fun a b => ((a.add b).mul (a.add b)).add a

theorem expr_root : Unary root := by
  intro f h
  exact h.last (p := fun e j => j*j ≤ f e)
    (Test.le ((Expr.var 0).succ.mul (Expr.var 0).succ) h.under)

theorem expr_fst : Unary fst := fun h => h.sub ((expr_root h).mul (expr_root h))
theorem expr_snd : Unary snd := fun h => (expr_root h).sub (expr_fst h)

def Processes (R : Nat → Nat → Prop) : Prop :=
  ∃ p, ∀ x y, R x y → ∃ r, Run p (field x 0) (field y r)

def Computes (f : Nat → Nat) : Prop := Processes (fun x y => f x = y)

theorem computes_of_expr {f : Nat → Nat} (h : Unary f) : Computes f := by
  obtain ⟨p,hp⟩ := h (Expr.var 0) id
  refine ⟨p,?_⟩
  rintro x _ rfl
  exact ⟨field x 0,by simpa only [vars,id_eq,peek_zero] using hp (field x 0)⟩

theorem least_program {P : Nat → Nat → Prop} (hP : Testable P) :
    ∃ b, ∀ x y r, P x y → (∀ i < y, ¬P x i) →
      Run b (field x r) (field y r) := by
  obtain ⟨test,h⟩ := (hP (Expr.var 1) (Expr.var 0)).neg id
  let body := dropTop ⋙ inc 0 ⋙ test
  refine ⟨pushZero ⋙ test ⋙ loopAt 0 body ⋙ dropTop ⋙ dropAt 1,?_⟩
  intro x y r yes no
  let s := field x r
  let frame (i : Nat) := field (flag (¬P x i)) (field i s)
  have check (i : Nat) : Run test (field i s) (frame i) := by
    simpa only [vars,id_eq,peek_succ,peek_zero] using h (field i (field x r))
  have loop (j i : Nat) (sum : i+j=y) : Repeat 0 body (frame i) (field 0 (field y s)) := by
    induction j generalizing i with
    | zero =>
      have e : frame i = field 0 (field y s) := by simp [frame,show i=y by omega,yes]
      rw [e]
      exact .done (xs := []) rfl
    | succ j ih =>
      have e : frame i = field 1 (field i s) := by simp [frame,no i (by omega)]
      rw [e]
      exact .step (xs := []) rfl ((drop_field 1 _).then
        ((inc_field [] i _).then (check (i+1)))) (ih (i+1) (by omega))
  exact (push_zero_field s).then ((check 0).then ((loop y 0 (by omega)).run.then
    ((drop_field 0 _).then (drop_at_field [y] x r))))

/-- Execute a numerical computation on the result of an unbounded search. -/
theorem Processes.after_least {P R : Nat → Nat → Prop} (eval : Processes R) (hP : Testable P) :
    Processes (fun x y => ∃ t, P x t ∧ (∀ i < t, ¬P x i) ∧ R t y) := by
  obtain ⟨a,search⟩ := least_program hP
  obtain ⟨b,run⟩ := eval
  refine ⟨a ⋙ b,?_⟩
  rintro x y ⟨t,h,no,xy⟩
  obtain ⟨r,e⟩ := run t y xy
  exact ⟨r,(search x t 0 h no).then e⟩

def IndexedTest (P : Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ {n k x t : Env → Nat}, Expr n → Expr k → Expr x → Expr t →
    Test (fun e => P (n e) (k e) (x e) (t e))

/-- A predicate on the state budget n, an auxiliary input q, and a time
t, with an unbounded witness w and an executable verification rule. -/
def Enumerable (P : Nat → Nat → Nat → Prop) : Prop :=
  ∃ W, IndexedTest W ∧ ∀ n q t, P n q t ↔ ∃ w, W n q t w

theorem Enumerable.of_test {P : Nat → Nat → Nat → Prop}
    (h : ∀ {n q t : Env → Nat}, Expr n → Expr q → Expr t →
      Test (fun e => P (n e) (q e) (t e))) : Enumerable P :=
  ⟨fun n q t _ => P n q t,fun n q t _ => h n q t,fun _ _ _ => ⟨fun p => ⟨0,p⟩,fun p => p.choose_spec⟩⟩

theorem Enumerable.restrict {P Q : Nat → Nat → Nat → Prop} (a : Enumerable P)
    (b : ∀ {n q t : Env → Nat}, Expr n → Expr q → Expr t →
      Test (fun e => Q (n e) (q e) (t e))) :
    Enumerable (fun n q t => P n q t ∧ Q n q t) := by
  obtain ⟨W,hW,eq⟩ := a
  refine ⟨fun n q t w => W n q t w ∧ Q n q t,fun n q t w => (hW n q t w).both (b n q t),?_⟩
  intro n q t
  simp only [eq]
  constructor
  · rintro ⟨⟨w,h⟩,yes⟩
    exact ⟨w,h,yes⟩
  · rintro ⟨w,h,yes⟩
    exact ⟨⟨w,h⟩,yes⟩

end BusyBeaver.Introspective.Code
