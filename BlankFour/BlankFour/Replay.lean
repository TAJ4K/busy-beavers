import BlankFour.Path

/-!
Direct positive witnesses. Only the final configuration may have a
blank tape. The table used for a witness can leave other slots undefined.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

def table (m : Nat) : Machine 4 := fun q b =>
  let c := slot m q.val b.toNat
  if 16≤c then some (decode c) else none

theorem table_fits (m : Nat) : Fits (table m) m 4 := by
  intro q b hit
  exact ⟨q.isLt,(decode _).1.isLt,by simp [table,hit]⟩

def stop : EndTest := fun _ l r => emptyTape l r

def testScore (m t : Nat) : Bool :=
  Nat.beq (slot m 0 0) 23 && Nat.ble 2 t && walk m stop (Nat.sub t 1) 1 1 0

variable {M : Machine 4} {m t k i : Nat} {v : View 4}

theorem walk_nonempty (h : walk m stop (i+1) v.state.val v.left v.right=true) : ¬Clear v := by
  intro clear
  have empty := (empty_iff _).mpr clear
  simp [walk,empty] at h

theorem walk_clean (fit : Fits M m k)
    (h : walk m stop i v.state.val v.left v.right=true) (pos : 0<i) :
    Clean M v i := by
  induction i generalizing v with
  | zero => omega
  | succ i ih =>
    let c := slot m v.state.val v.right
    change (bif Nat.ble 16 c && !(emptyTape v.left v.right) then
      bif Nat.beq (Nat.land c 2) 2 then walk m stop i (dest c) (push v.left c) (Nat.shiftRight v.right 1)
      else walk m stop i (dest c) (Nat.shiftRight v.left 1) (retreat v.left v.right c)
      else false)=true at h
    cases yes : (Nat.ble 16 c && !(emptyTape v.left v.right)) with
    | false => simp [yes] at h
    | true =>
      have lo := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp yes).1
      have act : M v.state v.scan=some (action c 2) := (fit.act (.inr rfl) v lo).2
      let z := v.move (action c 2)
      have one : tick M v=some z := by rw [tick,act]; rfl
      have de := (decode_all lo (slot_lt _ _ _)).1
      have go : walk m stop i z.state.val z.left z.right=true := by
        cases d : Nat.beq (Nat.land c 2) 2 <;>
          simp only [yes,d,cond_true,cond_false,push_eq,halve,retreat_eq] at h <;>
          simpa [z,View.move,action,d,de] using h
      cases i with
      | zero => exact .last one ((empty_iff z).mp go)
      | succ i => exact .next one (walk_nonempty go) (ih go (by omega))

theorem replay (fit : Fits M m k) (h : testScore m t=true) : CleansAt M t := by
  simp only [testScore,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨first,pos⟩,w⟩ := h
  have hit : slot m (0 : State).val false.toNat=23 := first
  have key := (fit 0 false (show 16≤slot m (0 : State).val false.toNat by rw [hit]; decide)).2.2
  rw [hit] at key
  have one : tick M (.blank 0)=some ⟨1,1,0⟩ := by
    change (M 0 false).map (View.blank 0).move = _
    rw [key]
    rfl
  have tail := walk_clean (v:=⟨1,1,0⟩) (i:=t-1) fit w (by omega)
  refine ⟨by decide,pos,?_⟩
  rw [←Nat.sub_add_cancel (show 1≤t by omega)]
  exact .next one (by simp [Clear]) tail

end BusyBeaver.BlankFour
