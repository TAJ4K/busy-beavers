import Std

/-!
Two countdowns use the same local rule on different counter lengths.
The first uses (2^131-5)/3 rounds before the two-mark restart.
-/

namespace BusyBeaver.Blanking.Seven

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

/-- Cost of i regular triples with initial gap 4. -/
def duration : Nat → Nat
  | 0 => 0
  | i+1 => duration i + cost (gap i)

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

theorem duration_eq (i : Nat) :
    3*duration (i+1)=3*duration i+gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11 := by
  have h := walk_eq (gap i)
  rw [duration,cost,gap]
  unfold width at *
  omega

/-- Keep closed countdowns from reducing under their recursive clocks. -/
private opaque firstValue : {q : Nat // q=(2^131-5)/3} := ⟨_,rfl⟩
def first := firstValue.val
theorem first_def : first=(2^131-5)/3 := firstValue.property
def after (i : Nat) := (gap (i+1)-5)/3
def second := after first

def score := 5698+cost 128+duration (first+1)+duration (second+1)

theorem score_eq : score=5698+cost 128+duration (first+1)+duration (second+1) := rfl

theorem cost_eq (k : Nat) :
    3*cost k=width k*width k+3*width k+3*k+11 := by
  have h := walk_eq k
  unfold width at *
  unfold cost
  omega

theorem initial : first=907419645122502569235665619818048563881 := by rw [first_def]

theorem first_eq : 3*(first+1)+2=2^131 := by rw [first_def]

theorem index_one : row 128+1=3*first+2 := by
  have e := width_eq 128
  unfold width at e
  have h := first_eq
  omega

private theorem pow_even (n : Nat) : 2^(2*n)%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem gap_even (i : Nat) : ∃ m, gap i=2*m := by
  cases i with
  | zero => exact ⟨2,rfl⟩
  | succ i => exact ⟨4*2^(gap i),by rw [gap,width_eq]; omega⟩

theorem gap_mod (i : Nat) : gap (i+1)%3=2 := by
  obtain ⟨m,e⟩ := gap_even i
  rw [gap,width_eq,e,Nat.mul_mod,pow_even]

theorem index_two (i : Nat) : row (gap i)=3*after i+1 := by
  have e := gap_mod i
  have b : 8≤gap (i+1) := by
    rw [gap,width_eq]
    have h : 1≤2^(gap i) := Nat.pow_pos (by decide)
    omega
  have a : gap (i+1)=row (gap i)+4 := by rw [gap,width]
  unfold after
  omega

theorem after_eq (i : Nat) : 3*(after i+1)+2=gap (i+1) := by
  rw [gap,width,index_two]
  omega

theorem second_eq : 3*(second+1)+2=gap (first+1) := by
  unfold second
  exact after_eq first

end BusyBeaver.Blanking.Seven
