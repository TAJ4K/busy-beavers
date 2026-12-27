/-
The short-run proof utilities were adapted from earlier blanker work
influenced by the Cryptids proof for a different (Kropitz) machine.
Upstream copyright (c) 2026 Google LLC. All rights reserved.
Apache License, Version 2.0. See ../LICENSE.
https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Halt/M_1RB0LD_1RC0RF_1LC1LA_0LEHHH_1LF0RB_0RC0RE.lean
The table, step tactics and run here are specific to this six-state blanker.
-/
import BlankingBeavers.Tape
import BlankingBeavers.Six.Table

/-!
The six-state binary machine 1LD0RE_1RA0RF_1LC1LB_1RF0LC_0RF1RE_0RC0RB.
Its 252 initial counter marks permit 84 successive exponentiations.
Every step in a Segment leaves a mark on the tape, so a Segment
followed by a Clean proof gives a strict first return time.
-/

namespace BusyBeaver.Blanking.Six.Ladder

abbrev V := View 6
abbrev cfg := @View.mk 6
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

macro "bs_ink" : tactic => `(tactic|
  (simp [Clear,cfg,I,O,push_true,push_false,zeros_empty,ones_empty] <;> first | assumption | omega))

inductive Segment : V → Nat → V → Prop
  | nil (v) : Segment v 0 v
  | next {v z e t} (one : tick machine v=some z) (ink : ¬Clear z)
      (rest : Segment z t e) : Segment v (t+1) e

variable {v z e : V} {t u k p : Nat}

theorem Segment.append (a : Segment v t z) (b : Segment z u e) : Segment v (t+u) e := by
  induction a with
  | nil => simpa using b
  | next h i _ ih => simpa only [Nat.succ_add] using Segment.next h i (ih b)

theorem Segment.clean (a : Segment v t z) (b : Clean machine B z u) :
    Clean machine B v (t+u) := by
  induction a with
  | nil => simpa using b
  | next h i _ ih =>
    rw [Nat.succ_add]
    exact Clean.next h i (ih b)

def Trip (v : V) (p : Nat) (e : V) (t : Nat) :=
  ∃ k, Segment v k e ∧ p+k=t

theorem Trip.start (a : Trip v 0 z t) : Segment v t z := by
  obtain ⟨k,w,h⟩ := a
  rw [Nat.zero_add] at h
  exact h ▸ w

theorem Trip.prefix (s : Segment v k z) (a : Trip z (p+k) e t) : Trip v p e t := by
  obtain ⟨j,w,h⟩ := a
  exact ⟨_,s.append w,by omega⟩

theorem Trip.step (h : tick machine v=some z) (ink : ¬Clear z) (a : Trip z (p+1) e t) :
    Trip v p e t := by
  obtain ⟨j,w,len⟩ := a
  exact ⟨_,.next h ink w,by omega⟩

theorem Trip.finish (h : p=t) : Trip v p v t := ⟨0,.nil _,h⟩

theorem A0 : machine A false = some (D,true,false) := by decide
theorem A1 : machine A true = some (E,false,true) := by decide
theorem B0 : machine B false = some (A,true,true) := by decide
theorem B1 : machine B true = some (F,false,true) := by decide
theorem C0 : machine C false = some (C,true,false) := by decide
theorem C1 : machine C true = some (B,true,false) := by decide
theorem D0 : machine D false = some (F,true,true) := by decide
theorem D1 : machine D true = some (C,false,false) := by decide
theorem E0 : machine E false = some (F,false,true) := by decide
theorem E1 : machine E true = some (E,true,true) := by decide
theorem F0 : machine F false = some (C,false,true) := by decide
theorem F1 : machine F true = some (B,false,true) := by decide

variable {q q' : Fin 6} {b a c : Bool} {l r : Nat}

theorem right (h : machine q b = some (q',a,true))
    (ink : ¬Clear (cfg q' (push a l) r))
    (tail : Trip (cfg q' (push a l) r) (p+1) e t) :
    Trip (cfg q l (push b r)) p e t :=
  .step (by simp [tick,View.scan,View.move,push_zero,h]) ink tail

theorem left (h : machine q b = some (q',a,false))
    (ink : ¬Clear (cfg q' l (push c (push a r))))
    (tail : Trip (cfg q' l (push c (push a r))) (p+1) e t) :
    Trip (cfg q (push c l) (push b r)) p e t :=
  .step (by simp [tick,View.scan,View.move,push_zero,h]) ink tail

theorem rightEnd (h : machine q false = some (q',a,true))
    (ink : ¬Clear (cfg q' (push a l) 0))
    (tail : Trip (cfg q' (push a l) 0) (p+1) e t) :
    Trip (cfg q l 0) p e t := right h ink tail

theorem leftEnd (h : machine q false = some (q',a,false))
    (ink : ¬Clear (cfg q' l (push c (push a 0))))
    (tail : Trip (cfg q' l (push c (push a 0))) (p+1) e t) :
    Trip (cfg q (push c l) 0) p e t := left h ink tail

theorem leftStart (h : machine q b = some (q',a,false))
    (ink : ¬Clear (cfg q' 0 (O (push a r))))
    (tail : Trip (cfg q' 0 (O (push a r))) (p+1) e t) :
    Trip (cfg q 0 (push b r)) p e t := left h ink tail

macro "ls_step" : tactic => `(tactic| (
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
  · bs_ink))

macro "ls_run" n:num : tactic => `(tactic| (
  iterate $n ls_step
  exact Trip.finish (by omega)))

/-- Left word L, head in C on a 1, then n further ones. -/
def P (l n : Nat) := cfg C l (I (ones n 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem enter : Segment (.blank A) 43 (P (zeros 5 (I (I 0))) 4) := by
  apply Trip.start
  unfold View.blank P
  refine leftStart (r:=0) A0 ?_ ?_
  · bs_ink
  ls_run 42

end BusyBeaver.Blanking.Six.Ladder
