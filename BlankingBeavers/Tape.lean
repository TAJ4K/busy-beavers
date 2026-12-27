import BlankingBeavers.Model

/-!
The sweep proofs use two natural numbers as stacks of bits, with the
nearest bits stored first. The representation invariant relates every
bit to its absolute coordinate on the two-way infinite tape.
-/

namespace BusyBeaver.Blanking

/-- The two natural numbers encode the bits nearest the head first. The
right half includes the scanned bit. Leading blanks need no storage. -/
structure View (n : Nat) where
  state : Fin n
  left : Nat
  right : Nat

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

structure Represents (v : View n) (c : Config n) : Prop where
  state : c.state = v.state
  left (i : Nat) : c.tape (c.head - (i:Int) - 1) = v.left.testBit i
  right (i : Nat) : c.tape (c.head + (i:Int)) = v.right.testBit i

theorem Represents.scan (h : Represents v c) : c.tape c.head = v.scan := by
  simpa [View.scan] using h.right 0

theorem Represents.blank (q : Fin n) : Represents (View.blank q) (Config.blank q) := by
  constructor <;> simp [View.blank,Config.blank]

theorem Represents.move {v : View n} {c : Config n} (h : Represents v c) (a : Fin n × Bool × Bool) :
    Represents (v.move a) (c.advance a) := by
  obtain ⟨q,w,d⟩ := a
  cases d
  · constructor
    · rfl
    · intro i
      have same : c.head-1-(i:Int)-1=c.head-((i+1:Nat):Int)-1 := by omega
      simpa [Config.advance,View.move,show c.head-1-(i:Int)-1≠c.head by omega,
        same,Nat.testBit_succ,show c.head-((i:Int)+1)-1≠c.head by omega] using h.left (i+1)
    · intro i
      cases i with
      | zero => simpa [Config.advance,View.move,push_zero,show c.head-1≠c.head by omega] using h.left 0
      | succ i =>
        cases i with
        | zero => simp [Config.advance,View.move,push_zero,push_succ]
        | succ j =>
          have pos : c.head-1+((j:Int)+1+1)=c.head+((j+1:Nat):Int) := by omega
          simpa [Config.advance,View.move,push_succ,Nat.testBit_succ,pos,
            show c.head+((j:Int)+1) ≠ c.head by omega] using h.right (j+1)
  · constructor
    · rfl
    · intro i
      cases i with
      | zero => simp [View.move,Config.advance,push_zero]
      | succ i =>
        have pos : c.head+1-((i:Int)+1)-1=c.head-(i:Int)-1 := by omega
        simpa [View.move,Config.advance,push_succ,pos,show c.head-(i:Int)-1≠c.head by omega]
          using h.left i
    · intro i
      have pos : c.head+1+(i:Int)=c.head+((i+1:Nat):Int) := by omega
      simpa [View.move,Config.advance,pos,Nat.testBit_succ,show c.head+((i:Int)+1)≠c.head by omega]
        using h.right (i+1)

variable {n t : Nat} {M : Machine n} {v z : View n} {c : Config n} {q : Fin n}

def Clear (v : View n) := v.left = 0 ∧ v.right = 0

theorem repr_clear (r : Represents v c) : Clear v ↔ ∀ x, c.tape x = false := by
  constructor
  · rintro ⟨l,r'⟩ x
    by_cases side : x<c.head
    · have h := r.left (c.head-x-1).toNat
      rwa [show c.head - ((c.head-x-1).toNat : Int) - 1 = x by omega,l,Nat.zero_testBit] at h
    · have h := r.right (x-c.head).toNat
      rwa [show c.head + ((x-c.head).toNat : Int) = x by omega,r',Nat.zero_testBit] at h
  · intro e
    exact ⟨Nat.eq_of_testBit_eq (fun i => by rw [←r.left i,e,Nat.zero_testBit]),
      Nat.eq_of_testBit_eq (fun i => by rw [←r.right i,e,Nat.zero_testBit])⟩

/-- A finite marked segment ending on a blank tape in state q.
Every positive proper prefix still has at least one mark. -/
inductive Clean (M : Machine n) (q : Fin n) : View n → Nat → Prop where
  | last {v z} (step : tick M v = some z) (blank : Clear z) (state : z.state = q) :
      Clean M q v 1
  | next {v z t} (step : tick M v = some z) (dirty : ¬ Clear z) (tail : Clean M q z t) :
      Clean M q v (t+1)

theorem real_step (one : tick M v = some z) (r : Represents v c) :
    ∃ d, step M c = some d ∧ Represents z d := by
  obtain ⟨a,act,rfl⟩ := Option.map_eq_some'.mp one
  exact ⟨c.advance a,by simp [step,r.state,r.scan,act],r.move a⟩

theorem Clean.sound (w : Clean M q v t) (r : Represents v c) :
    (∃ d, execute M c t = some d ∧ d.state = q ∧ Blank d) ∧
    ∀ i, 0 < i → i < t → ¬ Returns M c i := by
  induction w generalizing c with
  | last one blank state =>
    obtain ⟨d,h,rep⟩ := real_step one r
    exact ⟨⟨d,by simp [execute,h],rep.state.trans state,(repr_clear rep).mp blank⟩,
      fun i hi lt => by omega⟩
  | next one dirty _ ih =>
    obtain ⟨d,h,rep⟩ := real_step one r
    obtain ⟨⟨e,eq,last,blank⟩,early⟩ := ih rep
    refine ⟨⟨e,by simpa [execute,h] using eq,last,blank⟩,?_⟩
    rintro (_|i) pos lt ⟨x,hx,clear⟩
    · omega
    have hit : execute M d i = some x := by simpa [execute,h] using hx
    cases i with
    | zero =>
      have same := Option.some.inj hit
      subst x
      exact dirty ((repr_clear rep).mpr clear)
    | succ i => exact early _ (by omega) (by omega) ⟨x,hit,clear⟩

theorem Clean.first {hn : 0<n} (w : Clean M q (.blank ⟨0,hn⟩) t)
    (long : 1 < t) : FirstIn M q t :=
  ⟨hn,long,w.sound (.blank _)⟩

end BusyBeaver.Blanking
