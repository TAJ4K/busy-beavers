import BlankFour.Packed

/-! The packed transition table and its interpretation. All computation
in the search is on natural numbers. These lemmas relate the arithmetic
operations to the finite machine model. -/

namespace BusyBeaver.BlankFour

open Merging

abbrev State := Fin 4
abbrev Action := State × Bool × Bool
variable {m k q r i j a v : Nat} {b x : Bool} {M : Machine 4}

theorem all_eq {p : Nat → Bool} (h : all p k=true) (i : Nat) (hi : i<k) : p i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (p k && all p k)=true at h
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i=k
    · rwa [eq]
    · exact ih more (by omega)

theorem low_one (v : Nat) : Nat.land v 1 = (v.testBit 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (v &&& 1).testBit i = _
  rw [Nat.testBit_and]
  cases i with
  | zero => cases h : v.testBit 0 <;> simp [h]
  | succ i =>
    have no : Nat.testBit 1 (i+1)=false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show 1<2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    cases h : v.testBit 0 <;> simp [no]

theorem bit_val (b : Bool) : Nat.land b.toNat 1=b.toNat := by cases b <;> decide

theorem index_eq (q : Nat) (b : Bool) : index q b.toNat = q*10+b.toNat*5 := by
  unfold index
  rw [bit_val]; rfl

theorem scan_slot (m q r : Nat) : slot m q r=slot m q (r.testBit 0).toNat := by
  unfold slot index
  rw [low_one r,bit_val]

theorem scan_put (m q r a : Nat) : put m q r a=put m q (r.testBit 0).toNat a := by
  unfold put index
  rw [low_one r,bit_val]

theorem slot_lt (m q r : Nat) : slot m q r < 32 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem slot_bit (m q r i : Nat) : (slot m q r).testBit i =
    (m.testBit (index q r+i) && Nat.testBit 31 i) := by
  change (((m >>> index q r) &&& 31)).testBit i = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight]

theorem slot_four (m q r : Nat) : (slot m q r).testBit 4 = m.testBit (index q r+4) := by
  rw [slot_bit,show Nat.testBit 31 4=true by decide,Bool.and_true]

theorem slot_some (hit : m.testBit (index q r+4)=true) : 16≤slot m q r := by
  apply Nat.le_of_not_gt
  intro low
  have h := Nat.testBit_lt_two_pow (i:=4) (x:=slot m q r) low
  rw [slot_four,hit] at h
  contradiction

theorem put_bit (m q r a j : Nat) : (put m q r a).testBit j =
    (m.testBit j || (decide (index q r≤j) && (16+a).testBit (j-index q r))) := by
  change (m ||| ((16+a) <<< index q r)).testBit j=_
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]

theorem put_self (fresh : slot m q r=0) (lt : a<16) :
    slot (put m q r a) q r=16+a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases pos : i<5
  · have ones : Nat.testBit 31 i=true := by
      have t : ∀ x : Fin 5, Nat.testBit 31 x.val=true := by decide
      exact t ⟨i,pos⟩
    have empty := slot_bit m q r i
    rw [fresh,ones] at empty
    rw [slot_bit,put_bit,ones,Nat.add_sub_cancel_left]
    simp at empty
    simp [empty]
  · have one := Nat.testBit_lt_two_pow (i:=i) (x:=slot (put m q r a) q r)
      (Nat.lt_of_lt_of_le (slot_lt _ _ _) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤i)))
    have two := Nat.testBit_lt_two_pow (i:=i) (x:=16+a)
      (Nat.lt_of_lt_of_le (show 16+a<2^5 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [one,two]

theorem put_other (lt : a<16) (neq : ¬(q=i ∧ b=x)) :
    slot (put m q b.toNat a) i x.toNat=slot m i x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [slot_bit,slot_bit,put_bit]
  by_cases low : j<5
  · have far : index i x.toNat+j < index q b.toNat ∨
        index q b.toNat+5 ≤ index i x.toNat+j := by
      rw [index_eq,index_eq]
      cases x <;> cases b <;> simp at * <;> omega
    rcases far with far|far
    · simp [Nat.not_le_of_lt far]
    · have empty := Nat.testBit_lt_two_pow
        (i:=index i x.toNat+j-index q b.toNat) (x:=16+a)
        (Nat.lt_of_lt_of_le (show 16+a<2^5 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [empty]
  · have empty : Nat.testBit 31 j=false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 31<2^5 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [empty]

def decode (code : Nat) : Action :=
  (⟨dest code % 4,by omega⟩,code.testBit 0,Nat.land code 2 == 2)

def pack (s : State) (w d : Bool) := 4*s.val + 2*d.toNat + w.toNat

theorem unpack : ∀ (s : State) (w d : Bool), pack s w d<16 ∧
    decode (16+pack s w d)=(s,w,d) ∧ dest (16+pack s w d)=s.val := by decide

theorem decode_all (lo : 16≤v) (hi : v<32) :
    (decode v).1.val=dest v ∧ (decode v).2.1.toNat=Nat.land v 1 ∧
    v=16+pack (decode v).1 (decode v).2.1 (decode v).2.2 := by
  have all : ∀ c : Fin 32, 16≤c.val →
      (decode c.val).1.val=dest c.val ∧ (decode c.val).2.1.toNat=Nat.land c.val 1 ∧
      c.val=16+pack (decode c.val).1 (decode c.val).2.1 (decode c.val).2.2 := by decide
  exact all ⟨v,hi⟩ lo

/-- Actual working instructions agree with all assigned digits. -/
def Fits (M : Machine 4) (m k : Nat) :=
  ∀ (s : State) (b : Bool), 16≤slot m s.val b.toNat →
    s.val<k ∧ (decode (slot m s.val b.toNat)).1.val<k ∧
    M s b=some (decode (slot m s.val b.toNat))

theorem Fits.set (fit : Fits M m k) {s p : State} {w d : Bool}
    (used : s.val<k) (fresh : slot m s.val b.toNat=0) (key : M s b=some (p,w,d)) :
    Fits M (put m s.val b.toNat (pack p w d)) (Nat.max k (p.val+1)) := by
  have cap : k ≤ Nat.max k (p.val+1) := Nat.le_max_left k (p.val+1)
  have c : p.val+1 ≤ Nat.max k (p.val+1) := Nat.le_max_right k (p.val+1)
  intro r x
  obtain ⟨lt,eq,_⟩ := unpack p w d
  by_cases same : s.val=r.val ∧ b=x
  · obtain ⟨rs,rfl⟩ := same
    obtain rfl := Fin.ext rs
    rw [put_self fresh lt,eq]
    intro _
    exact ⟨by omega,by simp; omega,key⟩
  · rw [put_other lt same]
    intro seen
    obtain ⟨one,two,act⟩ := fit _ _ seen
    exact ⟨by omega,by omega,act⟩

end BusyBeaver.BlankFour
