import Std

/-!
Two eight-state binary blankers sharing the same inner clock. The
larger one has an extra marker, forcing a fourth countdown. The other
reaches its last erasure on the first visit to G1, allowing a halt.
-/
namespace BusyBeaver.Blanking.Eight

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

def after (i : Nat) := (gap (i+1)-5)/3
theorem cost_eq (k : Nat) :
    3*cost k=width k*width k+3*width k+3*k+11 := by
  have h := walk_eq k
  unfold width at *
  unfold cost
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

/-- Hide the countdown indices from reduction while retaining their proved values. -/
private opaque baseValue : {q : Nat // q=84} := ⟨_,rfl⟩
private opaque seedValue : {q : Nat // q=9} := ⟨_,rfl⟩
def base := baseValue.val
def seed := seedValue.val
theorem base_eq : base=84 := baseValue.property
theorem seed_eq : seed=9 := seedValue.property

private opaque firstValue : {q : Nat // q=(2*gap (base+1)-4)/3} := ⟨_,rfl⟩
def first := firstValue.val
theorem first_def : first=(2*gap (base+1)-4)/3 := firstValue.property
private opaque secondValue : {q : Nat // q=after first} := ⟨_,rfl⟩
def second := secondValue.val
theorem second_def : second=after first := secondValue.property
private opaque thirdValue : {q : Nat // q=after second} := ⟨_,rfl⟩
def third := thirdValue.val
theorem third_def : third=after second := thirdValue.property

private opaque scoreValue : {q : Nat // q=
  22215+duration base+cost (gap base+1)+duration (first+1)+
    duration (second+1)+duration (third+1)} := ⟨_,rfl⟩
def score := scoreValue.val

private opaque smallFirstValue : {q : Nat // q=after seed} := ⟨_,rfl⟩
def smallFirst := smallFirstValue.val
theorem smallFirst_def : smallFirst=after seed := smallFirstValue.property
private opaque smallSecondValue : {q : Nat // q=after smallFirst} := ⟨_,rfl⟩
def smallSecond := smallSecondValue.val
theorem smallSecond_def : smallSecond=after smallFirst := smallSecondValue.property

def cleanScore := 432+duration (seed+1)+duration (smallFirst+1)+duration (smallSecond+1)

theorem first_eq : 3*first+4=2*gap (base+1) := by
  have r : gap (base+1)%3=2 := gap_mod base
  rw [first_def]
  omega

theorem second_eq : 3*(second+1)+2=gap (first+1) := by
  rw [second_def]
  exact after_eq first
theorem third_eq : 3*(third+1)+2=gap (second+1) := by
  rw [third_def]
  exact after_eq second

theorem smallFirst_eq : 3*(smallFirst+1)+2=gap (seed+1) := by
  rw [smallFirst_def]
  exact after_eq seed
theorem smallSecond_eq : 3*(smallSecond+1)+2=gap (smallFirst+1) := by
  rw [smallSecond_def]
  exact after_eq smallFirst

theorem score_eq : score=
    22215+duration base+cost (gap base+1)+duration (first+1)+
      duration (second+1)+duration (third+1) := scoreValue.property

theorem cleanScore_eq : cleanScore=
    432+duration (seed+1)+duration (smallFirst+1)+duration (smallSecond+1) := rfl

theorem index_first : row (gap base+1)+1=3*first+1 := by
  have h := first_eq
  have w : row (gap base+1)+4=2*gap (base+1) := width_succ (gap base)
  omega

theorem index_second (i : Nat) : row (gap i)+1=3*after i+2 := by
  rw [index_two]

end BusyBeaver.Blanking.Eight
