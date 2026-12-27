import BlankFour.Checker

/-!
Two finite graphs describe the two stacks on either side of the scanned
cell. Each vertex records a top bit and whether there is a mark anywhere
in the stack. Edges give the possible vertices after popping.

One row lists two vertices, a state and a scanned bit. It also identifies
a vertex for the pushed stack, a witness edge back to the old vertex,
and one successor row for each possible edge of the stack being popped.
-/
namespace BusyBeaver.BlankFour.Gram
open Auto

structure Graph where
  vertices : Nat
  edges : Nat

structure Cert where
  left : Graph
  right : Graph
  table : Nat
  links : Nat
  count : Nat

def vertex (g : Graph) (i : Nat) := Nat.shiftRight g.vertices (Nat.mul 24 i)
def top (g : Graph) (i : Nat) := Nat.land (vertex g i) 1
def marked (g : Graph) (i : Nat) := bit (vertex g i) 1
def degree (g : Graph) (i : Nat) := field (vertex g i) 2 63
def tail (g : Graph) (i d : Nat) :=
  let offset := field (vertex g i) 8 65535
  field g.edges (Nat.mul 12 (Nat.add offset d)) 4095

def validPush (g : Graph) (i b j d : Nat) :=
  Nat.beq (top g i) b && (marked g i == (Nat.beq b 1 || marked g j)) &&
  Nat.ble (Nat.add d 1) (degree g i) && Nat.beq (tail g i d) j

def start (g : Graph) :=
  Nat.beq (top g 0) 0 && !(marked g 0) && Nat.ble 1 (degree g 0) && Nat.beq (tail g 0 0) 0

def entry (c : Cert) (i : Nat) := Nat.shiftRight c.table (Nat.mul 64 i)
def state (e : Nat) := field e 1 3
def read (e : Nat) := Nat.land e 1
def lhs (e : Nat) := field e 3 4095
def rhs (e : Nat) := field e 15 4095
def add (e : Nat) := field e 27 4095
def which (e : Nat) := field e 39 63

def follow (c : Cert) (e d : Nat) :=
  let offset := field e 45 524287
  field c.links (Nat.mul 12 (Nat.add offset d)) 4095

def link (c : Cert) (i q b l r : Nat) :=
  let e := entry c i
  Nat.ble (Nat.add i 1) c.count && Nat.beq (state e) q && Nat.beq (read e) b &&
    Nat.beq (lhs e) l && Nat.beq (rhs e) r

def checkRow (m : Nat) (c : Cert) (i : Nat) :=
  let e := entry c i
  let a := slot m (state e) (read e)
  let w := Nat.land a 1
  let q := dest a
  let p := add e
  let l := lhs e
  let r := rhs e
  let x := c.left
  let y := c.right
  Nat.ble 16 a && (Nat.beq w 1 || marked x l || marked y r) &&
    bif Nat.beq (Nat.land a 2) 2 then
      validPush x p w l (which e) &&
      all (fun d => link c (follow c e d) q (top y r) p (tail y r d)) (degree y r)
    else
      validPush y p w r (which e) &&
      all (fun d => link c (follow c e d) q (top x l) (tail x l d) p) (degree x l)

def check (m : Nat) (c : Cert) :=
  start c.left && start c.right && link c 0 0 0 0 0 && all (checkRow m c) c.count

end BusyBeaver.BlankFour.Gram
