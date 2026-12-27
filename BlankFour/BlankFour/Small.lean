import BlankFour.Root

/-!
Sharp lower witnesses below four states, and padding that preserves
the absence of whole rows. The four-state result then supplies all the
corresponding upper bounds.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {n t : Nat} {M : Machine n} {v : View n}

theorem absent_rows (h : Time n t) (le : n≤4) :
    ∃ N : Machine 4, CleansAt N t ∧ ∀ q, n≤q.val → ¬Active N q := by
  obtain ⟨M,hn,lt,run⟩ := h
  let N : Machine 4 := fun q b => if h : q.val<n then
    (M ⟨q.val,h⟩ b).map (fun a => (Fin.castLE le a.1,a.2)) else none
  have emb : Embeds M N (Fin.castLE le) := by
    intro q b p w d e
    simp [N,q.isLt,e]
  refine ⟨N,⟨by decide,lt,run.embed emb⟩,?_⟩
  rintro q hi ⟨b,active⟩
  exact active (by simp only [N,dif_neg (Nat.not_lt.mpr hi)])

namespace Small

def test (M : Machine n) (v : View n) : Nat → Bool
  | 0 => false
  | i+1 =>
    match tick M v with
    | none => false
    | some z => bif z.left==0 && z.right==0 then i==0 else test M z i

theorem verified (e : test M v t=true) : Clean M v t := by
  induction t generalizing v with
  | zero => contradiction
  | succ i ih =>
    cases h : tick M v with
    | none => simp [test,h] at e
    | some z =>
      by_cases b : Clear z
      · obtain ⟨l,r⟩ := b
        simp [test,h,l,r] at e
        subst i
        exact .last h ⟨l,r⟩
      · have ne : (z.left==0 && z.right==0)=false := by simpa [Clear] using b
        exact .next h b (ih (by simpa only [test,h,ne,cond_false] using e))

def machine (n m : Nat) : Machine n := fun q b =>
  let a := decode (slot m q.val b.toNat)
  if h : a.1.val<n then some (⟨a.1.val,h⟩,a.2) else none

def codes2 : List Nat :=
  [0,0,0,0x84217,0x95617,0x9d617,0xa4237,0x8d257,0x8d657]

def codes3 : List Nat :=
  [0,0,0,0x21084217,0x21095617,0x212cd217,0x213cd217,0x257cd217,0x277cd217,
   0x351cd217,0x351cd617,0x27acd217,0x27bcd217,0x31bcd617,0x2bb96217,0x2b39e217,
   0x29bc6617,0x29b9e617,0x373c5617,0x359dc697,0x31bcc637,0x2518eab7,0x316dc6b7,
   0x31bcc697,0,0x31bc46b7,0x359dc6b7,0x31b8d737,0,0,0,0,0,0,0x31bcc6b7]

def witness2 (t : Nat) := machine 2 (codes2[t]?.getD 0)
def witness3 (t : Nat) := machine 3 (codes3[t]?.getD 0)

theorem two (lo : 3≤t) (hi : t≤8) : Time 2 t := by
  have yes : ∀ i : Fin 9, 3≤i.val →
      test (witness2 i.val) (.blank 0) i.val=true := by decide +kernel
  exact ⟨witness2 t,by decide,by omega,verified (yes ⟨t,by omega⟩ lo)⟩

theorem three_iff (t : Nat) : threeScore t=true ↔ t≤23 ∨ (25≤t ∧ t≤27) ∨ t=34 := by
  simp only [threeScore,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,or_assoc]

theorem three (lo : 3≤t) (ok : threeScore t=true) : Time 3 t := by
  have yes : ∀ i : Fin 35, 3≤i.val → threeScore i.val=true →
      test (witness3 i.val) (.blank 0) i.val=true := by decide +kernel
  have hi := (three_iff t).mp ok
  exact ⟨witness3 t,by decide,by omega,verified (yes ⟨t,by omega⟩ lo ok)⟩

end Small
end BusyBeaver.BlankFour
