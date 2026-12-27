import BlankFour.Packed

/-!
A certificate for avoiding both a return to blank and an undefined instruction consists of a deterministic automaton
reading the left tape from the outside in, a nondeterministic one
reading the right tape from the head out, and a flag for reflection.
Both transitions and acceptances are stored as bit fields.
-/

namespace BusyBeaver.BlankFour
namespace Auto

def field (m idx mask : Nat) := Nat.land (Nat.shiftRight m idx) mask
def bit (m i : Nat) := Nat.beq (field m i 1) 1
def size (s : Nat) := Nat.land s 15
def forward (s : Nat) := bif bit s 4 then 0 else 2
def bad (s : Nat) := Nat.mul (size s) 4
def sink (s : Nat) := Nat.add (bad s) 1
def width (s : Nat) := Nat.add (bad s) 2
def delta (s i x : Nat) :=
  field s (Nat.add 5 (Nat.mul 4 (Nat.add (Nat.mul i 2) x))) 15
def label (s q i : Nat) := Nat.add (Nat.mul q (size s)) i

def lanes (s j : Nat) :=
  field s (Nat.add (Nat.add 5 (Nat.mul (size s) 8)) (Nat.mul (width s) j))
    (Nat.sub (Nat.shiftLeft 1 (width s)) 1)

def acc (s : Nat) := lanes s 0
def row (s i x : Nat) :=
  lanes s (Nat.add 1 (Nat.add (Nat.mul 2 i) x))

def bt (s dest w q b j d : Nat) :=
  let exits := row s (label s dest j) d
  let req := row s (label s q (delta s j d)) b
  all (fun x => !(bit exits x) ||
    let more := row s x w
    Nat.beq (Nat.land more req) more) (width s)

def test (m s q b : Nat) :=
  let code := slot m q b
  let w := Nat.land code 1
  let r := dest code
  bif Nat.ble 16 code then
    bif Nat.beq (Nat.land code 2) (forward s) then
      all (fun i => bit (row s (label s q i) b) (label s r (delta s i w))) (size s)
    else all (fun j => bt s r w q b j 0 && bt s r w q b j 1) (size s)
  else all (fun i => bit (row s (label s q i) b) (sink s)) (size s)

def check (m s : Nat) :=
  Nat.ble 1 (size s) && Nat.beq (delta s 0 0) 0 &&
  all (fun i => Nat.ble (Nat.add (delta s i 0) 1) (size s) &&
      Nat.ble (Nat.add (delta s i 1) 1) (size s)) (size s) &&
  bit (acc s) (bad s) && !(bit (acc s) 0) &&
  bit (acc s) (sink s) && bit (row s (sink s) 0) (sink s) && bit (row s (sink s) 1) (sink s) &&
  all (fun i => bit (acc s) i == !(Nat.beq (Nat.land (row s i 0) (acc s)) 0)) (width s) &&
  all (fun q => test m s q 0 && test m s q 1) 4 &&
  all (fun q => bit (slot m q 1) 0 || bit (row s (label s q 0) 1) (bad s)) 4

end Auto
end BusyBeaver.BlankFour
