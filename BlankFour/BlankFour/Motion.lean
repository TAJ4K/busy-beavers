import BlankFour.Bounds

/-!
Physical head positions. The reflected machine negates the head position.
The verifier counts right moves, so a t-step path from cell 0 has final
head position 2r−t where r is the right-move count.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M N : Machine 4} {t m k i right : Nat} {v : View 4} {c d : Config 4}

/-- Ending in state A, ignoring the head position. Combine with `CleansAt`
to require that this is also the first positive blank. -/
def InA (M : Machine 4) (t : Nat) := ∃ d, Walk M (.blank 0) t d ∧ d.state=0

/-- The state, entire tape, and absolute head position are as at step 0. -/
def AtStart (M : Machine 4) (t : Nat) := Walk M (.blank 0) t (.blank 0)

theorem walk_unique (a : Walk M c t d) {z} (b : Walk M c t z) : d=z := by
  induction a generalizing z with
  | nil => cases b; rfl
  | snoc _ one ih =>
    cases b with
    | snoc h e =>
      rw [←ih h,one] at e
      exact Option.some.inj e

theorem walk_cons {z} (first : step M c=some z) (rest : Walk M z i d) :
    Walk M c (i+1) d := by
  induction rest with
  | nil => exact .snoc .nil first
  | snoc _ one ih => exact .snoc ih one

def sign (e : Bool) (x : Int) := if e then -x else x

def mirror (f : State → State) (e : Bool) (c : Config 4) : Config 4 :=
  ⟨f c.state,sign e c.head,fun x => c.tape (sign e x)⟩

theorem mirror_move (f : State → State) (e : Bool) (c : Config 4) (a : Action) :
    (mirror f e c).advance (transform f e a)=mirror f e (c.advance a) := by
  obtain ⟨p,w,d⟩ := a
  cases e <;> cases d <;> simp [mirror,sign,transform,Config.advance]
  all_goals
    constructor
    · omega
    · funext i
      have eq : i= -c.head ↔ -i=c.head := by omega
      simp only [eq]

theorem mirror_walk {f : State → State} {e : Bool}
    (key : ∀ q b, N (f q) b=(M q b).map (transform f e))
    (h : Walk M c t d) : Walk N (mirror f e c) t (mirror f e d) := by
  induction h with
  | nil => exact .nil
  | @snoc c d i _ step' ih =>
    cases act : M c.state (c.tape c.head) with
    | none => simp [step,act] at step'
    | some a =>
      have eq : c.advance a=d := by simpa [step,act] using step'
      subst d
      refine .snoc ih ?_
      have scan : (mirror f e c).tape (mirror f e c).head=c.tape c.head := by
        cases e <;> simp [mirror,sign]
      rw [step,scan]
      change (N (f c.state) _).map _=_
      rw [key,act]
      exact congrArg some (mirror_move f e c a)

theorem Isomorphic.starts (iso : Isomorphic M N) (run : InA M t) : InA N t := by
  obtain ⟨f,_,e,fix,_,_,key⟩ := iso
  obtain ⟨d,h,eq⟩ := run
  have lift := mirror_walk key h
  have zero : mirror f e (.blank 0)=.blank 0 := by simp [mirror,Config.blank,fix,sign]
  rw [zero] at lift
  exact ⟨_,lift,by simp [mirror,eq,fix]⟩

theorem Isomorphic.exact_start (iso : Isomorphic M N) (run : AtStart M t) : AtStart N t := by
  obtain ⟨f,_,e,fix,_,_,key⟩ := iso
  have lift := mirror_walk key run
  have zero : mirror f e (.blank 0)=.blank 0 := by simp [mirror,Config.blank,fix,sign]
  rw [zero] at lift
  exact lift

namespace Motion

abbrev Test := Nat → Nat → Bool

def follow (m : Nat) (done : Test) (steps : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Nat → Bool) (fun q _ _ r => done q r)
    (fun _ next q l r x =>
      let code := slot m q r
      Nat.ble 16 code &&
        bif Nat.beq (Nat.land code 2) 2
        then next (dest code) (push l code) (Nat.shiftRight r 1) (Nat.add x 1)
        else next (dest code) (Nat.shiftRight l 1) (retreat l r code) x) steps

theorem follow_sound {done : Test} (fit : Fits M m k) (rep : Represents v c)
    (ok : follow m done i v.state.val v.left v.right right=true) :
    ∃ d r, Walk M c i d ∧ done d.state.val r=true ∧
      d.head + (i : Int) + 2*(right : Int)=c.head + 2*(r : Int) := by
  induction i generalizing c v right with
  | zero => exact ⟨c,right,.nil,by rw [rep.state]; exact ok,by simp⟩
  | succ i ih =>
    let b := slot m v.state.val v.right
    change (Nat.ble 16 b &&
      bif Nat.beq (Nat.land b 2) 2 then
        follow m done i (dest b) (push v.left b) (Nat.shiftRight v.right 1) (Nat.add right 1)
      else follow m done i (dest b) (Nat.shiftRight v.left 1) (retreat v.left v.right b) right)=true at ok
    obtain ⟨lo,more⟩ := Bool.and_eq_true_iff.mp ok
    have h : 16≤b := Nat.ble_eq.mp lo
    have act : M v.state v.scan=some (action b 2) := (fit.act (.inr rfl) v h).2
    let z := v.move (action b 2)
    let x := if Nat.beq (Nat.land b 2) 2 then right+1 else right
    have de := (decode_all h (slot_lt _ _ _)).1
    have go : follow m done i z.state.val z.left z.right x=true := by
      cases d : Nat.beq (Nat.land b 2) 2 <;>
        simp only [d,cond_true,cond_false,push_eq,halve,retreat_eq] at more <;>
        simpa [z,x,View.move,action,d,de] using more
    have step' : step M c=some (c.advance (action b 2)) := by simp [step,rep.state,rep.scan,act]
    obtain ⟨d,r,walk,passed,dist⟩ := ih (rep.move _) go
    refine ⟨d,r,walk_cons step' walk,passed,?_⟩
    cases dir : Nat.beq (Nat.land b 2) 2 <;> simp [Config.advance,action,x,dir] at dist <;> omega

end Motion
end BusyBeaver.BlankFour
