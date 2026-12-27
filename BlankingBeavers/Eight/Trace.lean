/-
The short-run proof utilities were adapted from earlier blanker work
influenced by the Cryptids proof for a different (Kropitz) machine.
Upstream copyright (c) 2026 Google LLC. All rights reserved.
Apache License, Version 2.0. See ../LICENSE.
https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Halt/M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE.lean
The table, step tactics and run here are specific to these eight-state blankers.
-/
import BlankingBeavers.Tape
import BlankingBeavers.Eight.Table

/-!
The two eight-state variants differ at D1, G1 and H0.
The flag h selects the variant with a final halting option.
-/
namespace BusyBeaver.Blanking.Eight

abbrev V := View 8
abbrev cfg := @View.mk 8
abbrev O := push false
abbrev I := push true

def zeros : Nat → Nat → Nat
  | 0,l => l
  | n+1,l => O (zeros n l)
def ones : Nat → Nat → Nat
  | 0,l => l
  | n+1,l => I (ones n l)

theorem zeros_add (x y l : Nat) : zeros (x+y) l = zeros x (zeros y l) := by
  induction x <;> simp_all [Nat.succ_add,zeros]

theorem ones_add (x y l : Nat) : ones (x+y) l = ones x (ones y l) := by
  induction x <;> simp_all [Nat.succ_add,ones]

theorem push_true (l : Nat) : push true l = 0 ↔ False := by simp [push]
theorem push_false (l : Nat) : push false l = 0 ↔ l = 0 := by simp [push]; omega
theorem zeros_empty (n l : Nat) : zeros n l = 0 ↔ l = 0 := by
  induction n <;> simp_all [zeros,O,push_false]
theorem ones_empty (n l : Nat) : ones n l = 0 ↔ l = 0 ∧ n=0 := by
  cases n <;> simp [ones,I,push_true]

def moving (h : Bool) := if h then short else strong
def machine (h : Bool) := if h then haltTable else strong
def turn (h : Bool) := if h then C else G

variable {h : Bool}

inductive Segment (h : Bool) : V → Nat → V → Prop
  | nil (v) : Segment h v 0 v
  | next {v z e t} (one : tick (machine h) v=some z) (ink : ¬Clear z)
      (rest : Segment h z t e) : Segment h v (t+1) e

variable {v z e : V} {t u k p : Nat}

theorem Segment.append (a : Segment h v t z) (b : Segment h z u e) : Segment h v (t+u) e := by
  induction a with
  | nil => simpa using b
  | next h i _ ih => simpa only [Nat.succ_add] using Segment.next h i (ih b)

theorem agrees {h : Bool} (one : tick (machine h) v=some z) :
    tick (moving h) v=some z := by
  have agree : ∀ (q : Fin 8) (b : Bool), machine h q b=none ∨
      moving h q b=machine h q b := by cases h <;> decide
  rcases agree v.state v.scan with a | a
  · simp [tick,a] at one
  simpa only [tick,a] using one

theorem Segment.clean {s : Fin 8} (a : Segment h v t z) (b : Clean (moving h) s z u) :
    Clean (moving h) s v (t+u) := by
  induction a with
  | nil => simpa using b
  | next step i _ ih =>
    rw [Nat.succ_add]
    exact Clean.next (agrees step) i (ih b)

def Trip (h : Bool) (v : V) (p : Nat) (e : V) (t : Nat) :=
  ∃ k, Segment h v k e ∧ p+k=t

theorem Trip.start (a : Trip h v 0 z t) : Segment h v t z := by
  obtain ⟨k,w,h⟩ := a
  rw [Nat.zero_add] at h
  exact h ▸ w

theorem Trip.prefix (s : Segment h v k z) (a : Trip h z (p+k) e t) : Trip h v p e t := by
  obtain ⟨j,w,h⟩ := a
  exact ⟨_,s.append w,by omega⟩

theorem Trip.step (step : tick (machine h) v=some z) (ink : ¬Clear z) (a : Trip h z (p+1) e t) :
    Trip h v p e t := by
  obtain ⟨j,w,len⟩ := a
  exact ⟨_,.next step ink w,by omega⟩

theorem Trip.finish (eq : p=t) : Trip h v p v t := ⟨0,.nil _,eq⟩

theorem A0 : machine h A false = some (D,true,false) := by cases h <;> decide
theorem A1 : machine h A true = some (E,false,true) := by cases h <;> decide
theorem B0 : machine h B false = some (A,true,true) := by cases h <;> decide
theorem B1 : machine h B true = some (F,false,true) := by cases h <;> decide
theorem C0 : machine h C false = some (C,true,false) := by cases h <;> decide
theorem C1 : machine h C true = some (B,true,false) := by cases h <;> decide
theorem D0 : machine h D false = some (H,true,true) := by cases h <;> decide
theorem D1 : machine h D true = some (turn h,false,false) := by cases h <;> decide
theorem E0 : machine h E false = some (F,false,true) := by cases h <;> decide
theorem E1 : machine h E true = some (E,true,true) := by cases h <;> decide
theorem F0 : machine h F false = some (G,false,true) := by cases h <;> decide
theorem F1 : machine h F true = some (B,false,true) := by cases h <;> decide
theorem G0 : machine h G false = some (C,true,false) := by cases h <;> decide
theorem H1 : machine h H true = some (D,true,true) := by cases h <;> decide
theorem T0 : machine h (turn h) false = some (C,true,false) := by cases h <;> decide

variable {q q' : Fin 8} {b a c : Bool} {l r : Nat}

theorem right (act : machine h q b = some (q',a,true))
    (ink : ¬Clear (cfg q' (push a l) r))
    (tail : Trip h (cfg q' (push a l) r) (p+1) e t) :
    Trip h (cfg q l (push b r)) p e t :=
  .step (by simp [tick,View.scan,View.move,push_zero,act]) ink tail

theorem left (act : machine h q b = some (q',a,false))
    (ink : ¬Clear (cfg q' l (push c (push a r))))
    (tail : Trip h (cfg q' l (push c (push a r))) (p+1) e t) :
    Trip h (cfg q (push c l) (push b r)) p e t :=
  .step (by simp [tick,View.scan,View.move,push_zero,act]) ink tail

theorem rightEnd (act : machine h q false = some (q',a,true))
    (ink : ¬Clear (cfg q' (push a l) 0))
    (tail : Trip h (cfg q' (push a l) 0) (p+1) e t) :
    Trip h (cfg q l 0) p e t := right act ink tail

theorem leftEnd (act : machine h q false = some (q',a,false))
    (ink : ¬Clear (cfg q' l (push c (push a 0))))
    (tail : Trip h (cfg q' l (push c (push a 0))) (p+1) e t) :
    Trip h (cfg q (push c l) 0) p e t := left act ink tail

theorem leftStart (act : machine h q b = some (q',a,false))
    (ink : ¬Clear (cfg q' 0 (O (push a r))))
    (tail : Trip h (cfg q' 0 (O (push a r))) (p+1) e t) :
    Trip h (cfg q 0 (push b r)) p e t := left act ink tail

macro "e_ink" : tactic => `(tactic|
  (simp [Clear,cfg,I,O,push_true,push_false,zeros_empty,ones_empty] <;> first | assumption | omega))

macro "e_step" : tactic => `(tactic| (
  first
  | refine left A0 ?_ ?_
  | refine leftEnd A0 ?_ ?_
  | refine leftStart A0 ?_ ?_
  | refine right A1 ?_ ?_
  | refine right B0 ?_ ?_
  | refine rightEnd B0 ?_ ?_
  | refine right B1 ?_ ?_
  | refine left C0 ?_ ?_
  | refine leftEnd C0 ?_ ?_
  | refine leftStart C0 ?_ ?_
  | refine left C1 ?_ ?_
  | refine leftStart C1 ?_ ?_
  | refine right D0 ?_ ?_
  | refine rightEnd D0 ?_ ?_
  | refine left D1 ?_ ?_
  | refine leftStart D1 ?_ ?_
  | refine right E0 ?_ ?_
  | refine rightEnd E0 ?_ ?_
  | refine right E1 ?_ ?_
  | refine right F0 ?_ ?_
  | refine rightEnd F0 ?_ ?_
  | refine right F1 ?_ ?_
  | refine left G0 ?_ ?_
  | refine leftEnd G0 ?_ ?_
  | refine leftStart G0 ?_ ?_
  | refine right H1 ?_ ?_
  | refine left T0 ?_ ?_
  | refine leftEnd T0 ?_ ?_
  | refine leftStart T0 ?_ ?_
  · e_ink))

macro "e_run" n:num : tactic => `(tactic| (
  iterate $n e_step
  exact Trip.finish (by omega)))

def P (l n : Nat) := cfg C l (I (ones n 0))

end BusyBeaver.Blanking.Eight
