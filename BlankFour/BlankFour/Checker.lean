import BlankFour.Longer

/-!
A finite certificate checker for first positive returns. The checker is
separate from its soundness proof so batches can be checked in isolation.

A node identifies the next unassigned query on the computation. Each
20-bit entry records an answer for one possible assignment. The low seven
bits give a step count or a depth. The next byte chooses the test. The
four bits above that select auxiliary data from the list of children.

* 0 continues to the next unassigned query.
* 127 and 254 certify a first return, with short or long timing.
* 128 runs backward reasoning on a full table.
* 255 checks a regular language, or routes to a separately proved case.
* The remaining values specify the period and direction of a translated cycle.

All operations are total. In particular, missing data cannot make an
unjustified claim true, even if a branch would be impossible to simulate.
-/

namespace BusyBeaver.BlankFour

def emptyTape (l r : Nat) : Bool := Nat.beq (Nat.add l r) 0

def walk (m : Nat) (finish : EndTest) (steps : Nat) : EndTest :=
  Nat.rec (motive:=fun _ => EndTest) finish (fun _ loop q l r =>
    let code := slot m q r
    bif Nat.ble 16 code && !(emptyTape l r) then
      bif Nat.beq (Nat.land code 2) 2
      then loop (dest code) (push l code) (Nat.shiftRight r 1)
      else loop (dest code) (Nat.shiftRight l 1) (retreat l r code)
    else false) steps

/-- The last argument is the distance from the left edge of the cycle.
In the reflected orientation this is the distance from the right edge. -/
def seek (m f first front : Nat) (steps : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun q l r _ => Nat.beq q first && Nat.beq r front && !(emptyTape l r))
    (fun _ loop q l r d =>
      let code := slot m q r
      bif Nat.ble 16 code && !(emptyTape l r) then
        bif Nat.beq (Nat.land code 2) f
        then loop (dest code) (push l code) (Nat.shiftRight r 1) (Nat.add d 1)
        else bif Nat.ble 1 d
          then loop (dest code) (Nat.shiftRight l 1) (retreat l r code) (Nat.sub d 1)
          else false
      else false) steps

def ray (m f period q l r : Nat) : Bool :=
  bif Nat.beq f 2 then seek m f q r (period+1) q l r 0 else
    let front := push l r
    seek m f q front (period+1) q (Nat.shiftRight r 1) front 0

/-- Invert a working instruction. The head is now on the other side of
the written bit, so its value must agree with the candidate predecessor. -/
def undo (m : Nat) (prev : EndTest) (q l r i : Nat) : Bool :=
  let s := Nat.shiftRight i 1
  let b := Nat.land i 1
  let a := slot m s b
  let w := Nat.land a 1
  bif Nat.beq (dest a) q then
    bif Nat.beq (Nat.land a 2) 2 then
      !(Nat.beq w (Nat.land l 1)) ||
        prev s (Nat.shiftRight l 1) (push r b)
    else
      !(Nat.beq w (Nat.land (Nat.shiftRight r 1) 1)) ||
        prev s (push l r) (push (Nat.shiftRight r 2) b)
  else true

def back (m depth : Nat) : EndTest :=
  Nat.rec (motive:=fun _ => EndTest)
    (fun q l r => emptyTape l r && !(Nat.beq q 0))
    (fun _ prev q l r => bif emptyTape l r then !(Nat.beq q 0)
      else all (undo m prev q l r) 8) depth

def full (m : Nat) : Bool := Nat.beq (Nat.land m fullMask) fullMask

def backward (m depth : Nat) : Bool :=
  full m && all (fun q => Auto.bit (slot m q 1) 0 || back m depth q 0 1) 4

def active (m q : Nat) : Bool := Nat.ble 16 (slot m q 0) || Nat.ble 16 (slot m q 1)

def instructions (m : Nat) :=
  let row := fun q => Nat.add (Nat.shiftRight (slot m q 0) 4) (Nat.shiftRight (slot m q 1) 4)
  Nat.add (Nat.add (Nat.add (row 0) (row 1)) (row 2)) (row 3)

def needed (t : Nat) : Nat :=
  bif Nat.ble t 4 then 3 else bif Nat.ble t 12 then 4 else bif Nat.ble t 24 then 5
  else bif Nat.ble t 41 then 6 else bif Nat.ble t 169 then 7 else 8

def threeScore (t : Nat) :=
  Nat.ble t 23 || (Nat.ble 25 t && Nat.ble t 27) || Nat.beq t 34

def short (m t : Nat) : Bool :=
  Nat.ble t 2566 && Auto.bit mask t &&
  (Nat.ble t 8 || all (active m) 3) &&
  (threeScore t || all (active m) 4) &&
  (Nat.ble t 169 || full m) &&
  Nat.ble (needed t) (instructions m) &&
  (Nat.ble t 47 || longer.contains (t,m))

def finish (m t _q l r : Nat) := emptyTape l r && short m t

def verify (m s : Nat) : Bool :=
  bif Nat.beq s 0 then special.contains m else Auto.check m s

def branch (next : Decision) (tree : Plan) (m k q l r time a : Nat) :=
  let entry := Nat.shiftRight (data tree) (Nat.mul 20 a)
  let kind := Nat.land (Nat.shiftRight entry 7) 255
  let steps := Nat.land entry 127
  let more := child tree (Nat.land (Nat.shiftRight entry 15) 15)
  let m' := put m q r a
  bif Nat.beq kind 128 then backward m' steps
  else bif Nat.beq kind 0 then
    let k' := Nat.max k (Nat.add (Nat.shiftRight a 2) 1)
    walk m' (fun s x y => next more m' k' s x y (Nat.add time steps)) steps q l r
  else bif Nat.beq kind 127 then walk m' (finish m' (Nat.add time steps)) steps q l r
  else bif Nat.beq kind 255 then verify m' (data more)
  else bif Nat.beq kind 254 then walk m' (finish m' (Nat.add time (data more))) (data more) q l r
  else
    let f := bif Nat.ble 128 kind then 0 else 2
    let per := Nat.land kind 127
    walk m' (ray m' f (per-1)) steps q l r

def search (depth : Nat) : Decision :=
  Nat.rec (motive:=fun _ => Decision)
    (fun _ _ _ _ _ _ _ => false)
    (fun _ next tree m k q l r time =>
      !(emptyTape l r) && Nat.beq (slot m q r) 0 &&
      all (branch next tree m k q l r time) (Nat.min (Nat.mul (Nat.add k 1) 4) 16))
    depth

end BusyBeaver.BlankFour
