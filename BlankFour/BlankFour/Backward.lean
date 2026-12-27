import BlankFour.Path

/-!
A positive first return after a nonblank step must erase a lone mark.
We can therefore search exact predecessors of at most four relative
configurations. A blank predecessor is possible only at the root, where
the state must be A.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {v z : View 4} {t m k i : Nat}

inductive Reached (M : Machine 4) : View 4 → Prop where
  | start : Reached M (.blank 0)
  | next {v z} (prev : Reached M v) (one : tick M v=some z) (dirty : ¬Clear z) :
      Reached M z

theorem Reached.blank (h : Reached M v) (e : Clear v) : v.state.val=0 := by
  cases h with
  | start => rfl
  | next _ _ d => exact (d e).elim

private theorem halve_twice (v : Nat) : Nat.shiftRight v 2=v/2/2 := by
  change v >>> (1+1) = _
  rw [Nat.shiftRight_add]
  exact (halve _).trans (congrArg (· / 2) (halve _))

theorem undo_actual (fit : Fits M m k) (full' : full m=true)
    (one : tick M v=some z) (p : EndTest)
    (test : all (undo m p z.state.val z.left z.right) 8=true) :
    p v.state.val v.left v.right=true := by
  have key : ∀ (q : State) (b : Bool),
      (2*q.val+b.toNat)<8 ∧ Nat.shiftRight (2*q.val+b.toNat) 1=q.val ∧
        Nat.land (2*q.val+b.toNat) 1=b.toNat := by decide
  obtain ⟨small,s,b⟩ := key v.state v.scan
  have h := all_eq test _ small
  unfold undo at h
  rw [s,b] at h
  let c := slot m v.state.val v.scan.toNat
  have lo := full_slots full' v.state v.scan
  have step : M v.state v.scan=some (decode c) := (fit _ _ lo).2.2
  have eq : v.move (decode c)=z := by simpa only [tick,step,Option.map,Option.some.injEq] using one
  subst z
  have de : (decode c).1.val=dest c := (decode_all lo (slot_lt _ _ _)).1
  have wr : (decode c).2.1.toNat=Nat.land c 1 := (decode_all lo (slot_lt _ _ _)).2.1
  have dir : (decode c).2.2=Nat.beq (Nat.land c 2) 2 := by
    have mode : action c 2=decode c := action_eq (slot_lt _ _ _) (.inr rfl)
    rw [←mode]; rfl
  have scan : v.scan.toNat.testBit 0=v.scan := by cases v.scan <;> decide
  have old : Merging.push v.scan (v.right/2)=v.right := push_recover _
  dsimp only at h
  rw [show slot m v.state.val v.scan.toNat=c from rfl] at h
  cases d : Nat.beq (Nat.land c 2) 2 <;>
    simp only [View.move,dir,d,if_true,if_false,Bool.false_eq_true,de,Nat.beq_refl,
      cond_true,cond_false,halve,halve_twice,div_push,low_one (Merging.push _ _),push_zero,wr,
      push_eq,scan,push_recover,old,Bool.not_true,Bool.false_or] at h <;> exact h

theorem back_excludes (fit : Fits M m k) (full' : full m=true) (hit : Reached M v)
    (test : back m i v.state.val v.left v.right=true) : False := by
  induction i generalizing v with
  | zero =>
    change (emptyTape v.left v.right && !(Nat.beq v.state.val 0))=true at test
    rw [hit.blank ((empty_iff _).mp (Bool.and_eq_true_iff.mp test).1)] at test
    simp at test
  | succ i ih =>
    change (bif emptyTape v.left v.right then !(Nat.beq v.state.val 0)
      else all (undo m (back m i) v.state.val v.left v.right) 8)=true at test
    cases e : emptyTape v.left v.right with
    | true => simp [e,hit.blank ((empty_iff _).mp e)] at test
    | false =>
      simp only [e,cond_false] at test
      cases hit with
      | start => contradiction
      | next prev step _ => exact ih prev (undo_actual fit full' step _ test)

private theorem no_erase (fit : Fits M m k) (ok : backward m i=true)
    (hit : Reached M v) (dirty : ¬Clear v) (run : Clean M v t) : False := by
  induction run with
  | next one mark _ ih => exact ih (.next hit one mark) mark
  | @last v z one clear =>
    obtain ⟨full',all'⟩ := Bool.and_eq_true_iff.mp ok
    let a := decode (slot m v.state.val v.scan.toNat)
    have step : M v.state v.scan=some a := (fit _ _ (full_slots full' _ _)).2.2
    have eq : v.move a=z := by simpa [tick,step] using one
    subst z
    obtain ⟨l,r,scan,write⟩ := lone dirty clear
    unfold a decode at write
    simp only [scan] at write
    have bit : Auto.bit (slot m v.state.val 1) 0=false := by
      unfold Auto.bit Auto.field
      rw [low_one]
      change Nat.beq (((slot m v.state.val 1) >>> 0).testBit 0).toNat 1=false
      rw [Nat.shiftRight_zero]
      exact (congrArg (fun b : Bool => Nat.beq b.toNat 1) write)
    have no := all_eq all' _ v.state.isLt
    apply back_excludes (i:=i) fit full' hit
    rw [l,r]
    simpa only [bit,Bool.false_or] using no

theorem backward_excludes (fit : Fits M m k) (ok : backward m i=true)
    (run : Clean M (.blank 0) t) (lt : 1<t) : False := by
  cases run with
  | last => omega
  | next one mark tail => exact no_erase fit ok (.next .start one mark) mark tail

end BusyBeaver.BlankFour
