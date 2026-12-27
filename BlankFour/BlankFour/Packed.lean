import BlankFour.Model

/-! Compact primitives for a first-use decision tree on four binary states.
A table uses five bits per query. Bit four marks an assigned working
instruction. The low four bits specify state, direction and write. -/

namespace BusyBeaver.BlankFour

def index (q r : Nat) := Nat.add (Nat.mul q 10) (Nat.mul (Nat.land r 1) 5)
def slot (m q r : Nat) := Nat.land (Nat.shiftRight m (index q r)) 31
def put (m q r a : Nat) := Nat.lor m (Nat.shiftLeft (Nat.add 16 a) (index q r))
def fullMask : Nat := 0x8421084210

def push (l code : Nat) := Nat.add (Nat.mul l 2) (Nat.land code 1)
def retreat (l r code : Nat) :=
  Nat.add (Nat.add (Nat.mul (Nat.shiftRight r 1) 4) (Nat.mul (Nat.land code 1) 2)) (Nat.land l 1)
def dest (code : Nat) := Nat.shiftRight (Nat.sub code 16) 2

abbrev EndTest := Nat → Nat → Nat → Bool

def all (p : Nat → Bool) (k : Nat) :=
  Nat.rec (motive:=fun _ => Bool) true (fun i tail => p i && tail) k

inductive Plan where
  | row (data : Nat) (children : List Plan)

def data : Plan → Nat
  | .row x _ => x

def child : Plan → Nat → Plan
  | .row _ cs, i => cs[i]?.getD (.row 0 [])

abbrev Decision := Plan → Nat → Nat → Nat → Nat → Nat → Nat → Bool

end BusyBeaver.BlankFour
