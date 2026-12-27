import BlankFour.Path

/-!
A translated cycle need only agree on the half-line it can revisit. The
reference computation starts at the boundary with left stack `base`.
After d net moves to the right, the top d bits agree with the actual stack.
If a mark was buried in the original stack, there must also be a buried
mark in the actual one. This last condition prevents a blank in a later
period even when the left stack changes on every iteration.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {m k f t u x y i q r base d : Nat} {v : View 4}

inductive Agrees (base : Nat) : Nat → Nat → Nat → Prop where
  | start {y} (protectedMark : base≠0 → y≠0) : Agrees base 0 base y
  | more (b : Bool) {d x y} (h : Agrees base d x y) :
      Agrees base (d+1) (Merging.push b x) (Merging.push b y)

theorem Agrees.pop (h : Agrees base d x y) (hi : 1≤d) :
    Agrees base (d-1) (x/2) (y/2) ∧ x.testBit 0=y.testBit 0 := by
  cases h with
  | start => omega
  | more b h => simp only [div_push,push_zero,Nat.add_sub_cancel]; exact ⟨h,trivial⟩

theorem Agrees.zero (h : Agrees base d x y) (a : y=0) : base=0 ∧ x=0 := by
  induction h with
  | start h =>
    have z := Classical.byContradiction (fun bad => h bad a)
    exact ⟨z,z⟩
  | more b _ ih =>
    obtain ⟨z,e⟩ := (push_empty _ _).mp a
    exact ⟨(ih e).1,(push_empty _ _).mpr ⟨z,(ih e).2⟩⟩

theorem Agrees.dirty (h : Agrees base d x v.left)
    (mark : emptyTape x v.right=false) : ¬Clear v := by
  rintro ⟨l,r⟩
  rw [(h.zero l).2,r] at mark
  contradiction

theorem seek_sound (fit : Fits M m k) (ok : Dir f) (agree : Agrees base d x v.left)
    (h : seek m f q r i v.state.val x v.right d=true)
    (run : Rest (orient M f) v t) :
    ∃ z u, Clean (orient M f) z u ∧ t=i+u ∧ z.state.val=q ∧ z.right=r ∧
      (base≠0 → z.left≠0) := by
  induction i generalizing v t x d with
  | zero =>
    change (Nat.beq v.state.val q && Nat.beq v.right r && !(emptyTape x v.right))=true at h
    simp only [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true'] at h
    exact ⟨v,t,run.more (agree.dirty h.2),by omega,h.1.1,h.1.2,
      fun neq a => neq (agree.zero a).1⟩
  | succ i ih =>
    let c := slot m v.state.val v.right
    change (bif Nat.ble 16 c && !(emptyTape x v.right) then
      bif Nat.beq (Nat.land c 2) f then
        seek m f q r i (dest c) (push x c) (Nat.shiftRight v.right 1) (Nat.add d 1)
      else bif Nat.ble 1 d then
        seek m f q r i (dest c) (Nat.shiftRight x 1) (retreat x v.right c) (Nat.sub d 1)
      else false else false)=true at h
    cases yes : (Nat.ble 16 c && !(emptyTape x v.right)) with
    | false => simp [yes] at h
    | true =>
      have lo := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp yes).1
      have dirty := agree.dirty (by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp yes).2)
      have act := (fit.act ok v lo).2
      obtain ⟨u,eq,tail⟩ := advance (a:=action c f) (run.more dirty) act
      let z := v.move (action c f)
      have de := (decode_all lo (slot_lt _ _ _)).1
      have go : ∃ y e, Agrees base e y z.left ∧
          seek m f q r i z.state.val y z.right e=true := by
        cases dir : Nat.beq (Nat.land c 2) f with
        | true =>
          simp only [yes,dir,cond_true,push_eq,halve] at h
          simp only [z,View.move,action,dir,if_true,de]
          exact ⟨_,_,.more _ agree,h⟩
        | false =>
          cases pop : Nat.ble 1 d with
          | false => simp [yes,dir,pop] at h
          | true =>
            obtain ⟨popA,read⟩ := agree.pop (Nat.ble_eq.mp pop)
            simp only [yes,dir,cond_true,cond_false,pop,halve,retreat_eq,read] at h
            simp only [z,View.move,action,dir,Bool.false_eq_true,if_false,de]
            exact ⟨_,_,popA,h⟩
      obtain ⟨y,e,ag,h'⟩ := go
      obtain ⟨w,n,run',eq',endq,endr,mark⟩ := ih ag h' tail
      exact ⟨w,n,run',by omega,endq,endr,mark⟩

theorem seek_loops (fit : Fits M m k) (ok : Dir f)
    (loop : seek m f q r (i+1) q base r 0=true)
    (start : v.state.val=q) (front : v.right=r) (mark : base≠0 → v.left≠0)
    (run : Clean (orient M f) v t) : False := by
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    have yes : seek m f q r (i+1) v.state.val base v.right 0=true := by rw [start,front]; exact loop
    have dirty : ¬Clear v := by
      change (bif _ then _ else _)=true at yes
      cases c : (Nat.ble 16 (slot m v.state.val v.right) && !(emptyTape base v.right)) with
      | false => simp [c] at yes
      | true =>
        apply (Agrees.start mark).dirty
        simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp c).2
    obtain ⟨z,u,rest,eq,back,tape,next⟩ :=
      seek_sound fit ok (.start mark) yes (.inr ⟨dirty,run⟩)
    exact ih u (by omega) back tape next rest

theorem ray_loops (fit : Fits M m k) (ok : Dir f)
    (h : ray m f i v.state.val v.left v.right=true) (run : Rest M v t) : False := by
  have dirty : ¬Clear v := by
    rintro ⟨l,r⟩
    rw [l,r] at h
    rcases ok with rfl | rfl <;> simp [ray,seek,emptyTape,push] at h
  have tail := run.more dirty
  rcases ok with rfl | rfl
  · have turnback : Clean (orient M 0) (flip v) t := flip_run tail
    apply seek_loops (q:=(flip v).state.val) (r:=(flip v).right) (base:=(flip v).left) (i:=i)
      fit (.inl rfl) _ rfl rfl id turnback
    change seek m 0 v.state.val (push v.left v.right) (i+1)
      v.state.val (Nat.shiftRight v.right 1) (push v.left v.right) 0=true at h
    rw [push_eq,halve] at h
    exact h
  · exact seek_loops (v:=v) (f:=2) (i:=i) fit (.inr rfl) h rfl rfl id tail

end BusyBeaver.BlankFour
