import BlankFour.Orbit
import BlankFour.Checker

/-!
Outputs of the search. A short score must be represented in the mask.
Larger scores must have the literal transition table displayed here, up to
the two standard symmetries. We also record sharp bounds when a whole row
or at least one instruction is missing.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

/-- Nick Drozd's champion in first-use order, with C and D interchanged
relative to his 2026 post. `1RB1LD_1RC1RB_1LC1LA_0RC0RD`. -/
def drozd : Machine 4 := fun q b => some (match q.val, b with
  | 0, false => (1,true,true)
  | 0, true  => (3,true,false)
  | 1, false => (2,true,true)
  | 1, true  => (1,true,true)
  | 2, false => (2,true,false)
  | 2, true  => (0,true,false)
  | _, false => (2,false,true)
  | _, true  => (3,false,true))

/-- Runner-up `1RB0LD_1LC0LA_1LA0LC_1RD1RC`. -/
def second : Machine 4 := fun q b => some (match q.val, b with
  | 0, false => (1,true,true)
  | 0, true  => (3,false,false)
  | 1, false => (2,true,false)
  | 1, true  => (0,false,false)
  | 2, false => (0,true,false)
  | 2, true  => (2,false,false)
  | _, false => (3,true,true)
  | _, true  => (2,true,true))

def Active (M : Machine 4) (q : State) := ∃ b, M q b≠none
def Three (M : Machine 4) := ∀ q r, q≠r → Active M q ∨ Active M r
def Total (M : Machine 4) := ∀ q b, M q b≠none

def Listed (M : Machine 4) (t : Nat) :=
  ∃ (m : Nat) (N : Machine 4) (k : Nat), (t,m) ∈ longer ∧ Isomorphic M N ∧ Fits N m k

inductive Outcome (M : Machine 4) (t : Nat) : Prop where
  | small (le : t≤2566) (occurs : mask.testBit t=true)
      (three : 8<t → Three M)
      (four : threeScore t≠true → ∀ q, Active M q)
      (total : 169<t → Total M) (slots : needed t≤size M)
      (listed : 47<t → Listed M t)
  | next (time : t=66345) (iso : Isomorphic M second)
  | top (time : t=32779477) (iso : Isomorphic M drozd)

/-- An exceptional code is resolved if this implication holds for every
completion, independently of any simulation used to generate its certificate. -/
def Resolved (m : Nat) :=
  ∀ {M : Machine 4} {k t : Nat}, Fits M m k → Clean M (.blank 0) t → Outcome M t

variable {m k t : Nat} {M N : Machine 4}

theorem Isomorphic.total (iso : Isomorphic M N) (h : Total N) : Total M := by
  obtain ⟨f,_,_,_,_,_,key⟩ := iso
  intro q b no
  apply h (f q) b
  rw [key,no]
  rfl

theorem Outcome.transfer (iso : Isomorphic M N) (ok : Outcome N t) : Outcome M t := by
  cases ok with
  | top eq h => exact .top eq (iso.trans h)
  | next eq h => exact .next eq (iso.trans h)
  | small le occ three four total slots listed =>
    have late (gt : 47<t) : Listed M t := by
      obtain ⟨m,P,k,h,i,f⟩ := listed gt
      exact ⟨m,P,k,h,iso.trans i,f⟩
    refine .small le occ ?_ ?_ (fun gt => iso.total (total gt))
      (by rwa [iso.size_eq]) late
    all_goals
      obtain ⟨f,g,_,_,gf,_,key⟩ := iso
      have back (q : State) : Active N (f q) → Active M q := by
        rintro ⟨b,h⟩
        exact ⟨b,fun none' => h (by rw [key,none']; rfl)⟩
    · intro gt p q ne
      have diff : f p ≠ f q := fun e => ne (by simpa only [gf] using congrArg g e)
      exact (three gt _ _ diff).imp (back p) (back q)
    · exact fun gt q => back _ (four gt _)

theorem full_slots (h : full m=true) (q : State) (b : Bool) : 16≤slot m q.val b.toNat := by
  have hit : ∀ (q : State) (b : Bool), fullMask.testBit (index q.val b.toNat+4)=true := by decide
  have w := congrArg (fun a => a.testBit (index q.val b.toNat+4)) (Nat.beq_eq.mp h)
  change (m &&& fullMask).testBit _=fullMask.testBit _ at w
  rw [Nat.testBit_and,hit,Bool.and_true] at w
  exact slot_some w

theorem Fits.total (fit : Fits M m k) (h : full m=true) : Total M := by
  intro q b
  rw [(fit q b (full_slots h q b)).2.2]
  exact nofun

theorem Fits.active (fit : Fits M m k) (q : State)
    (h : active m q.val=true) : Active M q := by
  simp only [BusyBeaver.BlankFour.active,Bool.or_eq_true,Nat.ble_eq] at h
  cases h with
  | inl h => exact ⟨false,by rw [(fit q false h).2.2]; exact nofun⟩
  | inr h => exact ⟨true,by rw [(fit q true h).2.2]; exact nofun⟩

theorem Fits.fixed (fit : Fits M m k)
    (h : ∀ (q : State) (b : Bool), 16≤slot m q.val b.toNat ∧
      N q b=some (decode (slot m q.val b.toNat))) : M=N := by
  funext q b
  exact (fit q b (h q b).1).2.2.trans (h q b).2.symm

theorem Fits.size (fit : Fits M m k) : instructions m ≤ size M := by
  have slot_size (q : State) (b : Bool) :
      Nat.shiftRight (slot m q.val b.toNat) 4 ≤ (M q b).isSome.toNat := by
    have bound := slot_lt m q.val b.toNat
    change slot m q.val b.toNat >>> 4 ≤ _
    rw [Nat.shiftRight_eq_div_pow]
    by_cases pos : 16≤slot m q.val b.toNat
    · rw [(fit q b pos).2.2]
      change slot m q.val b.toNat / 16 ≤ 1
      omega
    · change slot m q.val b.toNat / 16 ≤ _
      omega
  have row (q : State) := Nat.add_le_add (slot_size q false) (slot_size q true)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (row 0) (row 1)) (row 2)) (row 3)

theorem short_sound (fit : Fits M m k) (h : short m t=true) : Outcome M t := by
  simp only [short,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨le,occ⟩,three⟩,four⟩,total⟩,slots⟩,listed⟩ := h
  have hit : mask.testBit t=true := by
    unfold Auto.bit Auto.field at occ
    rw [low_one] at occ
    change Nat.beq ((mask >>> t).testBit 0).toNat 1=true at occ
    rw [Nat.testBit_shiftRight, Nat.add_zero] at occ
    cases e : mask.testBit t <;> rw [e] at occ <;> first | rfl | contradiction
  refine .small le hit ?_ ?_ (fun gt => fit.total (total.resolve_left (by omega)))
    (Nat.le_trans slots fit.size) ?_
  · intro gt p q ne
    have ok := three.resolve_left (by omega)
    by_cases low : p.val<3
    · exact .inl (fit.active p (all_eq ok _ low))
    · have diff : p.val≠q.val := fun e => ne (Fin.ext e)
      exact .inr (fit.active q (all_eq ok _ (by omega)))
  · intro gt q
    exact fit.active q (all_eq (four.resolve_left gt) _ q.isLt)
  · exact fun gt => ⟨m,M,k,List.contains_iff_mem.mp (listed.resolve_left (by omega)),.refl _,fit⟩

end BusyBeaver.BlankFour
