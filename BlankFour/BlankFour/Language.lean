import BlankFour.Path

/-!
A successful automaton certificate denotes a language of configurations
containing the potential last erasures and any unassigned queries. It is
closed under taking one-step predecessors.
The left stack is read deterministically from the outside, and the
right stack nondeterministically from the head. Both interpretations
must respect the implicit blank tail of each natural number.
-/

namespace BusyBeaver.BlankFour.Auto
open Merging

variable {m s i j x r a b : Nat}

theorem bit_eq (m i : Nat) : bit m i=m.testBit i := by
  unfold bit field
  rw [low_one]
  change Nat.beq ((m >>> i).testBit 0).toNat 1=_
  rw [Nat.testBit_shiftRight,Nat.add_zero]
  cases m.testBit i <;> rfl

theorem lanes_lt (s j : Nat) : lanes s j<2^width s := by
  apply Nat.and_lt_two_pow
  change (1:Nat) <<< width s - 1 < 2^width s
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

theorem index_bound (h : bit (row s i x) j=true) : j<width s := by
  apply Nat.lt_of_not_ge
  intro hi
  rw [bit_eq] at h
  have lo : row s i x < 2^width s := lanes_lt _ _
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo (Nat.pow_le_pow_right (by decide) hi))] at h
  contradiction

theorem subsumes (h : Nat.land a b=a) (yes : bit a i=true) : bit b i=true := by
  have eq := congrArg (fun n => bit n i) h
  change bit (a &&& b) i=bit a i at eq
  rw [bit_eq, Nat.testBit_and,←bit_eq,←bit_eq,yes] at eq
  exact (Bool.and_eq_true_iff.mp eq).2

theorem intersects (h : Nat.land a b≠0) : ∃ i, bit a i=true ∧ bit b i=true := by
  apply Classical.byContradiction
  intro no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  change (a &&& b).testBit i=_
  rw [Nat.testBit_and, Nat.zero_testBit,←bit_eq,←bit_eq]
  cases e : bit a i <;> cases f : bit b i <;> try rfl
  exact False.elim (no ⟨i,e,f⟩)

theorem push_unique {b d : Bool} (h : Merging.push b x=Merging.push d r) :
    b=d ∧ x=r := by
  have first := congrArg (fun n => n.testBit 0) h
  have rest := congrArg (fun n => n/2) h
  simpa only [push_zero,div_push] using And.intro first rest

theorem push_empty {b : Bool} (h : Merging.push b x=0) : b=false ∧ x=0 :=
  push_unique (d:=false) (r:=0) h

structure Valid (m s : Nat) : Prop where
  pos : 1≤size s
  init : delta s 0 0=0
  bound : ∀ i, i<size s → ∀ b : Bool, delta s i b.toNat<size s
  bot : bit (acc s) (bad s)=true
  allEnd : bit (acc s) (sink s)=true
  loops : ∀ b : Bool, bit (row s (sink s) b.toNat) (sink s)=true
  erase : ∀ q, q<4 → bit (slot m q 1) 0=true ∨ bit (row s (label s q 0) 1) (bad s)=true
  tail : ∀ i, i<width s →
    (bit (acc s) i=true ↔ Nat.land (row s i 0) (acc s)≠0)
  step : ∀ q, q<4 → ∀ b : Bool, test m s q b.toNat=true

theorem checked (h : check m s=true) : Valid m s := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,zero⟩,bd⟩,bot⟩,_⟩,allEnd⟩,e⟩,f⟩,ta⟩,st⟩,erase⟩ := h
  refine ⟨pos,zero,?_,bot,allEnd,?_,?_,?_,?_⟩
  · intro i hi b
    have ok := all_eq bd i hi
    simp only [Bool.and_eq_true,Nat.ble_eq] at ok
    cases b
    · exact ok.1
    · exact ok.2
  · intro b; cases b
    · exact e
    · exact f
  · intro q hq; exact Bool.or_eq_true_iff.mp (all_eq erase q hq)
  · intro i hi
    have ok := all_eq ta i hi
    simp only [beq_iff_eq] at ok
    rw [ok]
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (Iff.of_eq Nat.beq_eq)
  · intro q hq b
    have ok := Bool.and_eq_true_iff.mp (all_eq st q hq)
    cases b
    · exact ok.1
    · exact ok.2

theorem misses (h : check m s=true) : bit (acc s) 0=false := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.1.2

inductive Left (s : Nat) : Nat → Nat → Prop where
  | zero : Left s 0 0
  | push (b : Bool) {x i} : Left s x i → Left s (Merging.push b x) (delta s i b.toNat)

theorem Left.bound (h : Left s x i) (ok : Valid m s) : i<size s := by
  induction h with
  | zero => exact ok.pos
  | push b _ ih => exact ok.bound _ ih b

theorem Left.blank (l : Left s x i) (ok : Valid m s) (z : x=0) : i=0 := by
  induction l with
  | zero => rfl
  | push b _ ih =>
    obtain ⟨rfl,zz⟩ := (BlankFour.push_empty _ _).mp z
    rw [ih zz]
    exact ok.init

theorem Left.pop (h : Left s x i) (ok : Valid m s) :
    ∃ j, Left s (x/2) j ∧ delta s j (x.testBit 0).toNat=i := by
  cases h with
  | zero => exact ⟨0,.zero,ok.init⟩
  | push b h => rw [div_push,push_zero]; exact ⟨_,h,rfl⟩

inductive Right (s : Nat) : Nat → Nat → Prop where
  | done {i} : bit (acc s) i=true → Right s 0 i
  | push {b : Bool} {r i j} : bit (row s i b.toNat) j=true → Right s r j →
      Right s (Merging.push b r) i

theorem Right.blank (h : Right s r i) (ok : Valid m s) (lo : i<width s)
    (eq : r=0) : bit (acc s) i=true := by
  induction h with
  | done hit => exact hit
  | @push b r i j edge _ ih =>
    obtain ⟨rfl,rfl⟩ := push_empty eq
    apply (ok.tail i lo).mpr
    have hit := ih (index_bound edge) rfl
    intro empty
    have yes : bit (Nat.land (row s i 0) (acc s)) j=true := by
      change bit (row s i 0 &&& acc s) j=true
      rw [bit_eq,Nat.testBit_and,←bit_eq,←bit_eq]
      exact Bool.and_eq_true_iff.mpr ⟨edge,hit⟩
    rw [empty,bit_eq,Nat.zero_testBit] at yes
    contradiction

theorem Right.pop {b : Bool} (h : Right s (Merging.push b r) i)
    (ok : Valid m s) (lo : i<width s) :
    ∃ j, bit (row s i b.toNat) j=true ∧ Right s r j := by
  generalize eq : Merging.push b r=z at h
  cases h with
  | done hit =>
    obtain ⟨rfl,rfl⟩ := push_empty eq
    obtain ⟨j,next,last⟩ := intersects ((ok.tail i lo).mp hit)
    exact ⟨j,next,.done last⟩
  | push next tail =>
    obtain ⟨rfl,rfl⟩ := push_unique eq
    exact ⟨_,next,tail⟩

theorem Right.sink_all (ok : Valid m s) (r : Nat) : Right s r (sink s) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases z : r=0
    · subst r; exact .done ok.allEnd
    · rw [←push_recover r]
      exact .push (ok.loops _) (ih (r/2) (by omega))

theorem label_lt {q : State} (h : i<size s) : label s q.val i<width s := by
  change q.val*size s+i<size s*4+2
  have hq := Nat.mul_le_mul_right (size s) (show q.val≤3 by omega)
  omega

end BusyBeaver.BlankFour.Auto
