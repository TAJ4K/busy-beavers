import BlankFour.Grammar
import BlankFour.Path

/-! Forward closure of the graph certificates. -/
namespace BusyBeaver.BlankFour.Gram
open Merging Blanking

variable {g : Graph} {i j n m k t : Nat} {v : View 4} {M : Machine 4} {c : Cert}

inductive Stack (g : Graph) : Nat → Nat → Prop where
  | empty : Stack g 0 0
  | push {x i j d} {b : Bool} : validPush g i b.toNat j d=true →
      Stack g j x → Stack g i (Merging.push b x)

theorem Stack.pop (h : Stack g i n) (zero : start g=true) :
    top g i=(n.testBit 0).toNat ∧ ∃ d, d<degree g i ∧ Stack g (tail g i d) (n/2) := by
  cases h with
  | empty =>
    simp only [start,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at zero
    exact ⟨zero.1.1.1,0,zero.1.2,by rw [zero.2]; exact .empty⟩
  | @push x i j d b ok h =>
    simp only [validPush,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at ok
    rw [push_zero,div_push]
    exact ⟨ok.1.1.1,d,ok.1.2,by rwa [ok.2]⟩

theorem Stack.unmarked (h : Stack g i n) (zero : start g=true) (eq : n=0) :
    marked g i=false := by
  induction h with
  | empty =>
    simp only [start,Bool.and_eq_true,Bool.not_eq_true'] at zero
    exact zero.1.1.2
  | @push x i j d b ok _ ih =>
    obtain ⟨rfl,z⟩ := (push_empty _ _).mp eq
    simp only [validPush,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1.1.2,ih z]
    rfl

def Holds (c : Cert) (v : View 4) : Prop :=
  ∃ i l r, Stack c.left l v.left ∧ Stack c.right r (v.right/2) ∧
    link c i v.state.val v.scan.toNat l r=true

theorem closed (fit : Fits M m k) (ok : check m c=true) (inv : Holds c v) :
    ∃ z, tick M v=some z ∧ ¬Clear z ∧ Holds c z := by
  obtain ⟨i,l,r,left,right,row⟩ := inv
  simp only [link,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at row
  obtain ⟨⟨⟨⟨lt,q⟩,b⟩,x⟩,y⟩ := row
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨lz,rz⟩,_⟩,good⟩ := ok
  have test := all_eq good i lt
  simp only [checkRow,q,b,x,y,Bool.and_eq_true,Nat.ble_eq] at test
  obtain ⟨⟨hi,dirty⟩,test⟩ := test
  let a := slot m v.state.val v.scan.toNat
  have act : M v.state v.scan=some (decode a) := (fit _ _ hi).2.2
  refine ⟨v.move (decode a),by rw [tick,act]; rfl,?_,?_⟩
  · intro clear
    obtain ⟨xl,yr,w⟩ := (clear_move _ _).mp clear
    have e : a.testBit 0=false := w
    change (Nat.beq (Nat.land a 1) 1 || marked c.left l || marked c.right r)=true at dirty
    rw [low_one,e,left.unmarked lz xl,right.unmarked rz yr] at dirty
    contradiction
  have state' : (decode a).1.val=dest a := (decode_all hi (slot_lt _ _ _)).1
  have mode : action a 2=decode a := action_eq (slot_lt _ _ _) (.inr rfl)
  let p := add (entry c i)
  cases move : Nat.beq (Nat.land a 2) 2 with
  | false =>
    have dir : (decode a).2.2=false := by rw [←mode]; exact move
    simp only [←show slot m v.state.val v.scan.toNat=a from rfl] at move
    simp only [move,cond_false,Bool.and_eq_true] at test
    obtain ⟨push,next⟩ := test
    obtain ⟨sym,j,ltj,rest⟩ := left.pop lz
    have pushed : Stack c.right p (Merging.push (a.testBit 0) (v.right/2)) := by
      apply Stack.push (d:=which (entry c i)) _ right
      rw [←low_one]; exact push
    have link' := all_eq next j ltj
    rw [sym] at link'
    unfold Holds
    simp only [View.move,dir,Bool.false_eq_true,if_false,div_push,View.scan,push_zero,state']
    exact ⟨_,_,p,rest,pushed,link'⟩
  | true =>
    have dir : (decode a).2.2=true := by rw [←mode]; exact move
    simp only [←show slot m v.state.val v.scan.toNat=a from rfl] at move
    simp only [move,cond_true,Bool.and_eq_true] at test
    obtain ⟨push,next⟩ := test
    obtain ⟨sym,j,ltj,rest⟩ := right.pop rz
    have pushed : Stack c.left p (Merging.push (a.testBit 0) v.left) := by
      apply Stack.push (d:=which (entry c i)) _ left
      rw [←low_one]; exact push
    have link' := all_eq next j ltj
    rw [sym] at link'
    unfold Holds
    simp only [View.move,dir,if_true,View.scan,state']
    exact ⟨_,p,_,pushed,rest,link'⟩

theorem excludes (fit : Fits M m k) (ok : check m c=true)
    (h : Clean M v t) (inv : Holds c v) : False := by
  induction h with
  | last one clear =>
    obtain ⟨z,go,dirty,_⟩ := closed fit ok inv
    rw [one] at go
    cases go
    exact dirty clear
  | next one _ _ ih =>
    obtain ⟨z,go,_,yes⟩ := closed fit ok inv
    rw [one] at go
    cases go
    exact ih yes

theorem resolve (ok : check m c=true) : Resolved m := by
  intro M k t fit h
  apply False.elim
  apply excludes fit ok h
  have link' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact ⟨0,0,0,.empty,.empty,link'⟩

end BusyBeaver.BlankFour.Gram
