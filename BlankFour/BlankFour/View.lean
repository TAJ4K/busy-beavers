import BlankFour.Machine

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

def prefixView (M : Machine n) (v : View n) : Nat → Option (View n)
  | 0 => some v
  | k+1 => (tick M v).bind (fun w => prefixView M w k)

end BusyBeaver.Merging
