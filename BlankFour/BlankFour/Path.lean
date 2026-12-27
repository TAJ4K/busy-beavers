import BlankFour.Claims

/-! Soundness of simulated paths in either orientation. -/

namespace BusyBeaver.BlankFour
open Merging Blanking

variable {v : View 4} {t i f m k : Nat} {M : Machine 4}

def orient (M : Machine 4) (f : Nat) := if f=2 then M else reflect M

def Dir (f : Nat) := f=0 ∨ f=2

def action (code f : Nat) : Action :=
  ((decode code).1,code.testBit 0,Nat.beq (Nat.land code 2) f)

theorem action_eq {c : Nat} (hi : c<32) (ok : Dir f) :
    action c f=if f=2 then decode c else turn (decode c) := by
  have tab : ∀ i : Fin 32, action i.val 2=decode i.val ∧
      action i.val 0=turn (decode i.val) := by decide
  rcases ok with rfl | rfl
  · exact (tab ⟨c,hi⟩).2
  · exact (tab ⟨c,hi⟩).1

theorem Fits.act (fit : Fits M m k) (ok : Dir f) (v : View 4)
    (hi : 16≤slot m v.state.val v.right) :
    let c := slot m v.state.val v.right
    (decode c).1.val<k ∧ orient M f v.state v.scan=some (action c f) := by
  dsimp only
  rw [scan_slot] at hi ⊢
  obtain ⟨_,next,h⟩ := fit v.state v.scan hi
  refine ⟨next,?_⟩
  rw [action_eq (slot_lt _ _ _) ok]
  by_cases hf : f=2
  · rw [orient,if_pos hf,if_pos hf]; exact h
  · rw [orient,if_neg hf,if_neg hf,reflect,h]; rfl

theorem halve (x : Nat) : Nat.shiftRight x 1=x/2 := by
  change x >>> 1=_
  rw [Nat.shiftRight_eq_div_pow]

theorem push_eq (l c : Nat) : push l c=Merging.push (c.testBit 0) l := by
  unfold push
  rw [low_one]
  change l*2+_ = 2*l+_
  omega

theorem retreat_eq (l r c : Nat) : retreat l r c =
    Merging.push (l.testBit 0) (Merging.push (c.testBit 0) (r/2)) := by
  unfold retreat
  rw [halve,low_one,low_one]
  change r/2*4+_*2+_ = 2*(2*(r/2)+_)+_
  omega


theorem push_empty (b : Bool) (l : Nat) :
    Merging.push b l=0 ↔ b=false ∧ l=0 := by
  cases b <;> simp [Merging.push] <;> omega

theorem clear_move (v : View 4) (a : Action) :
    Clear (v.move a) ↔ v.left=0 ∧ v.right/2=0 ∧ a.2.1=false := by
  have left : v.left=0 ↔ v.left.testBit 0=false ∧ v.left/2=0 := by
    rw [← push_empty, push_recover]
  cases d : a.2.2 <;> simp only [View.move,d,if_true,if_false,Bool.false_eq_true,Clear,push_empty]
  · rw [left]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2.2,h.2.2.1⟩,fun h => ⟨h.1.2,h.1.1,h.2.2,h.2.1⟩⟩
  · exact ⟨fun h => ⟨h.1.2,h.2,h.1.1⟩,fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩⟩

theorem lone {a : Action} (dirty : ¬Clear v) (blank : Clear (v.move a)) :
    v.left=0 ∧ v.right=1 ∧ v.scan=true ∧ a.2.1=false := by
  obtain ⟨l,r,w⟩ := (clear_move v a).mp blank
  have hi : v.right≠0 := fun h => dirty ⟨l,h⟩
  have one : v.right=1 := by omega
  exact ⟨l,one,by rw [View.scan,one]; rfl,w⟩

theorem empty_iff (v : View 4) : emptyTape v.left v.right=true ↔ Clear v := by
  rw [emptyTape,Nat.beq_eq]
  change v.left+v.right=0 ↔ _
  exact Nat.add_eq_zero_iff

def Rest (M : Machine 4) (v : View 4) (t : Nat) :=
  (Clear v ∧ t=0) ∨ (¬Clear v ∧ Clean M v t)

theorem Rest.more (r : Rest M v t) (dirty : ¬Clear v) : Clean M v t :=
  (r.resolve_left fun h => dirty h.1).2

theorem advance {a : Action} (r : Clean M v t) (h : M v.state v.scan=some a) :
    ∃ u, t=u+1 ∧ Rest M (v.move a) u := by
  cases r with
  | last one blank =>
    simp [tick,h] at one
    subst_vars
    exact ⟨0,rfl,.inl ⟨blank,rfl⟩⟩
  | next one dirty tail =>
    simp [tick,h] at one
    subst_vars
    exact ⟨_,rfl,.inr ⟨dirty,tail⟩⟩

theorem walk_sound {p : EndTest} (fit : Fits M m k)
    (w : walk m p i v.state.val v.left v.right=true)
    (run : Rest M v t) (low : v.state.val<k) :
    ∃ z u, Rest M z u ∧ t=i+u ∧ z.state.val<k ∧ p z.state.val z.left z.right=true := by
  induction i generalizing t v with
  | zero => exact ⟨v,t,run,by omega,low,w⟩
  | succ i ih =>
    let c := slot m v.state.val v.right
    change (bif Nat.ble 16 c && !(emptyTape v.left v.right) then
      bif Nat.beq (Nat.land c 2) 2 then walk m p i (dest c) (push v.left c) (Nat.shiftRight v.right 1)
      else walk m p i (dest c) (Nat.shiftRight v.left 1) (retreat v.left v.right c)
      else false)=true at w
    cases yes : (Nat.ble 16 c && !(emptyTape v.left v.right)) with
    | false => simp [yes] at w
    | true =>
      have ⟨lo,dirty⟩ : 16≤c ∧ ¬Clear v := by
        simpa only [Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,empty_iff v] using yes
      obtain ⟨next,act⟩ := fit.act (f:=2) (.inr rfl) v lo
      obtain ⟨u,eq,tail⟩ := advance (a:=action c 2) (run.more dirty) act
      let z := v.move (action c 2)
      have de := (decode_all lo (slot_lt _ _ _)).1
      have seen : z.state.val<k := by
        cases d : Nat.beq (Nat.land c 2) 2 <;> simp [z,View.move,action,d] <;> exact next
      have go : walk m p i z.state.val z.left z.right=true := by
        cases d : Nat.beq (Nat.land c 2) 2 <;>
          simp only [yes,d,cond_true,cond_false,push_eq,halve,retreat_eq] at w <;>
          simpa [z,View.move,action,d,de] using w
      obtain ⟨y,x,r,e,lt,out⟩ := ih go tail seen
      exact ⟨y,x,r,by omega,lt,out⟩

end BusyBeaver.BlankFour
