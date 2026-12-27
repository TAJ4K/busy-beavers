import Std

/-!
Primitive time for 84 complete rounds, followed by a last run through
the extra zero separating the sentinel from the counter.
-/
namespace BusyBeaver.Blanking.Six.Ladder

/-- A power tower with h tens. In particular tenTower 1 is ten. -/
def tenTower : Nat → Nat
  | 0 => 1
  | h+1 => 10^(tenTower h)

/-- Ones beyond the scanned mark after consuming k zeros. -/
def row : Nat → Nat
  | 0 => 4
  | k+1 => 2*row k+4

def width (k : Nat) := row k + 4

/-- Primitive cost of consuming k zeros. -/
def walk : Nat → Nat
  | 0 => 0
  | k+1 => walk k + (row k+3)^2

/-- Width of the gap after i completed triples. -/
def gap : Nat → Nat
  | 0 => 4
  | i+1 => width (gap i)

def cost (k : Nat) := walk k + (3*row k+21)

def clock : Nat → Nat
  | 0 => 22165
  | i+1 => clock i + cost (gap i)

def tail (k : Nat) := walk (k+1) + (row (k+1)+3)

def total (i : Nat) := clock i + tail (gap i)

def score := total 84

theorem row_even (k : Nat) : ∃ m, 0<m ∧ row k=2*m := by
  cases k with
  | zero => exact ⟨2,by decide,by decide⟩
  | succ k => exact ⟨row k+2,by omega,by rw [row]; omega⟩

theorem width_succ (k : Nat) : width (k+1)=2*width k := by
  unfold width
  rw [row]
  omega

theorem width_eq (k : Nat) : width k=8*2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [width_succ,ih,Nat.pow_succ,←Nat.mul_assoc 8,Nat.mul_comm 2]

/-- Telescope the sum of squares (8⋅2^j − 1)^2 for 0 ≤ j < k. -/
theorem walk_eq (k : Nat) :
    3*walk k + 6*width k + 16 = width k*width k + 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,width_succ]
    unfold width at *
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] at *
    omega

theorem clock_eq (i : Nat) :
    3*clock (i+1)=3*clock i+gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11 := by
  have h := walk_eq (gap i)
  rw [clock,cost,gap]
  unfold width at *
  omega

theorem total_eq (i : Nat) :
    3*total i+6*gap (i+1)+16=3*clock i+4*(gap (i+1)*gap (i+1))+3*gap i := by
  have h := walk_eq (gap i+1)
  rw [width_succ,Nat.mul_mul_mul_comm 2 (width _) 2 (width _)] at h
  have r := width_succ (gap i)
  rw [total,tail,gap]
  unfold width at *
  omega

end BusyBeaver.Blanking.Six.Ladder
