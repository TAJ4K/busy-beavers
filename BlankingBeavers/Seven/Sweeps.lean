import BlankingBeavers.Seven.Trace

/-!
Elementary moves for the seven-state blanker. The erasing sweep can
preserve a mark on either side of the swept region.
-/
namespace BusyBeaver.Blanking.Seven
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem extend (n l : Nat) : ones n (I l)=I (ones n l) := by
  induction n <;> simp_all [ones]

private theorem fill (n l r : Nat) :
    Segment (cfg C (zeros n l) (O r)) n (cfg C l (O (ones n r))) := by
  induction n generalizing r with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [zeros,ones,←extend]
    sv_step
    exact ⟨_,ih _,by omega⟩

private theorem skip (n l r : Nat) :
    Segment (cfg E l (ones n r)) n (cfg E (ones n l) r) := by
  induction n generalizing l with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [ones,ones,←extend n l]
    sv_step
    exact ⟨_,ih _,by omega⟩

private theorem erase (n l r : Nat) (keep : l≠0 ∨ r≠0) :
    Segment (cfg B l (ones (2*n) r)) (2*n) (cfg B (zeros (2*n) l) r) := by
  induction n generalizing l with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [Nat.mul_succ,zeros_add,show 2*n+2=2+2*n by omega,ones_add]
    change Trip (cfg B l (I (I (ones (2*n) r)))) _ _ _
    iterate 2 sv_step
    exact ⟨_,ih (O (O l)) (by simp [O,push_false,keep]),by omega⟩

/-- On the right we sometimes retain a final 01 after the run of ones. -/
def U (l n r : Nat) := cfg C l (I (ones n r))

private theorem evenTurn (l m r : Nat) (keep : l≠0 ∨ r≠0) :
    Segment (U (I l) (2*m) r) (2*m+3) (cfg B (zeros (2*m+2) l) r) := by
  apply Trip.start
  unfold U
  iterate 3 sv_step
  rw [zeros_add]
  exact ⟨_,erase m (O (O l)) r (by simp [O,push_false,keep]),by omega⟩

private theorem oddTurn (l m : Nat) (keep : l≠0) :
    Segment (P (I l) (2*m+1)) (2*m+4) (cfg F (zeros (2*m+3) l) 0) := by
  apply Trip.start
  unfold P
  rw [ones_add (2*m) 1]
  refine Trip.prefix (evenTurn l m (I 0) (.inl keep)) ?_
  rw [show 2*m+3=1+(2*m+2) by omega,zeros_add 1]
  sv_run 1

/-- G may substitute for C when the first symbol read is zero. -/
private theorem viaG {l r n : Nat} {v : V}
    (a : Segment (cfg C l (O r)) (n+1) v) : Segment (cfg G l (O r)) (n+1) v := by
  cases a with
  | next h i rest =>
    have eq : tick machine (cfg G l (O r))=tick machine (cfg C l (O r)) := by
      simp [tick,cfg,O,View.scan,View.move,push_zero,C0,G0]
    exact .next (eq.trans h) i rest

private theorem paint (l n : Nat) :
    Segment (cfg F (zeros n (I l)) 0) (n+3) (P l (n+2)) := by
  apply Trip.start
  sv_step
  change Trip (cfg G (zeros (n+1) (I l)) 0) _ _ _
  refine Trip.prefix (viaG (fill (n+1) (I l) 0)) ?_
  unfold P
  sv_run 1

private theorem pair (l m : Nat) :
    Segment (P (I (I l)) (2*m+1)) (4*m+10) (P l (2*m+5)) := by
  have h := (oddTurn (I l) m (by sv_ink)).append (paint l (2*m+3))
  rw [show 2*m+4+(2*m+3+3)=4*m+10 by omega] at h
  exact h

private theorem pairLast (l m : Nat) :
    Segment (P (I (O (I l))) (2*m+1)) (4*m+11) (P l (2*m+6)) := by
  have h := oddTurn (O (I l)) m (by sv_ink)
  have e : zeros (2*m+3) (O (I l)) = zeros (2*m+4) (I l) := by
    rw [show 2*m+4=2*m+3+1 by omega,zeros_add (2*m+3) 1]
    rfl
  rw [e] at h
  rw [show 4*m+11=2*m+4+(2*m+4+3) by omega]
  exact h.append (paint l (2*m+4))

private theorem pairs (l n m : Nat) :
    Segment (P (ones (2*n+1) (O (I l))) (2*m+1))
      ((4*m+10)*(n+1)+4*n*(n+1)+1) (P l (2*m+4*n+6)) := by
  induction n generalizing m with
  | zero => simpa using pairLast l m
  | succ n ih =>
    rw [show 2*(n+1)+1=2+(2*n+1) by omega,ones_add 2]
    have h := pair (ones (2*n+1) (O (I l))) m
    rw [show 2*m+5=2*(m+2)+1 by omega] at h
    have hh := h.append (ih (m+2))
    rw [show 2*(m+2)+4*n+6=2*m+4*(n+1)+6 by omega] at hh
    rw [show (4*m+10)*(n.succ+1)+4*n.succ*(n.succ+1)+1=
        4*m+10+((4*(m+2)+10)*(n+1)+4*n*(n+1)+1) by
      simp only [Nat.mul_succ,Nat.succ_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.zero_mul,Nat.one_mul]
      omega]
    exact hh

theorem double (l m : Nat) (pos : 0<m) :
    Segment (P (O l) (2*m)) ((2*m+3)^2) (P l (4*m+4)) := by
  cases m with
  | zero => omega
  | succ n =>
    apply Trip.start
    unfold P
    iterate 3 sv_step
    refine Trip.prefix (skip (2*(n+1)) (O (I l)) 0) ?_
    rw [show 2*(n+1)=2*n+1+1 by omega,ones]
    iterate 5 sv_step
    have hh := pairs l n 1
    rw [show 2*1+4*n+6=4*(n+1)+4 by omega] at hh
    refine ⟨_,hh,?_⟩
    simp only [Nat.pow_two,Nat.mul_succ,Nat.succ_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.zero_mul,Nat.one_mul]
    omega

/-- Erase to the right, create a guard mark, rewind the run of blanks. -/
private theorem rewind (l m : Nat) :
    Segment (P (I (I l)) (2*m)) (4*m+8) (U l (2*m+2) (O (I 0))) := by
  apply Trip.start
  refine Trip.prefix (evenTurn (I l) m 0 (.inl (by sv_ink))) ?_
  rw [show 2*m+2=2*m+1+1 by omega,zeros]
  iterate 3 sv_step
  refine Trip.prefix (viaG (fill (2*m+1) (I l) (O (I 0)))) ?_
  unfold U
  sv_run 1

/-- Consume the third counter mark. The right-hand guard ensures no early blank. -/
private theorem third (l m : Nat) :
    Segment (U (I l) (2*m+2) (O (I 0))) (2*m+13) (P (zeros (2*m+4) l) 4) := by
  apply Trip.start
  rw [show 2*m+2=2*(m+1) by omega]
  refine Trip.prefix (evenTurn l (m+1) (O (I 0)) (.inr (by sv_ink))) ?_
  rw [show 2*(m+1)+2=2*m+4 by omega]
  unfold P
  sv_run 8

theorem triple (l m : Nat) :
    Segment (P (I (I (I l))) (2*m)) (6*m+21) (P (zeros (2*m+4) l) 4) := by
  rw [show 6*m+21=4*m+8+(2*m+13) by omega]
  exact (rewind (I l) m).append (third l m)

/-- With only one counter mark, rewind also crosses the separator. -/
private theorem rewindOne (l m : Nat) :
    Segment (P (I (O (I l))) (2*m)) (4*m+9) (U l (2*m+3) (O (I 0))) := by
  apply Trip.start
  refine Trip.prefix (evenTurn (O (I l)) m 0 (.inl (by sv_ink))) ?_
  have h : zeros (2*m+2) (O (I l))=zeros (2*m+3) (I l) := by
    rw [show 2*m+3=2*m+2+1 by omega,zeros_add (2*m+2) 1]
    rfl
  rw [h,show 2*m+3=2*m+2+1 by omega,zeros]
  iterate 3 sv_step
  refine Trip.prefix (viaG (fill (2*m+2) (I l) (O (I 0)))) ?_
  unfold U
  sv_run 1

/-- Reuse the right guard to build a fresh counter, adding a sentinel. -/
private theorem launch (l m : Nat) :
    Segment (U (O l) (m+2) (O (I 0))) (m+25)
      (P (zeros 4 (ones m (O (I l)))) 4) := by
  apply Trip.start
  unfold U
  iterate 3 sv_step
  refine Trip.prefix (skip (m+2) (O (I l)) (O (I 0))) ?_
  rw [show m+2=2+m by omega,ones_add 2]
  iterate 7 sv_step
  exact ⟨_,third (ones m (O (I l))) 0,by omega⟩

theorem setup (l m : Nat) :
    Segment (P (I (I (O l))) (2*m)) (6*m+33)
      (P (zeros 4 (ones (2*m) (O (I l)))) 4) := by
  rw [show 6*m+33=4*m+8+(2*m+25) by omega]
  exact (rewind (O l) m).append (launch l (2*m))

theorem one (m : Nat) :
    Segment (P (I (O (I 0))) (2*m)) (6*m+35)
      (P (zeros 4 (ones (2*m+1) (O (I 0)))) 4) := by
  rw [show 6*m+35=4*m+9+(2*m+1+25) by omega]
  exact (rewindOne 0 m).append (launch 0 (2*m+1))

private theorem singleton (m : Nat) :
    Segment (U (I 0) (2*m+3) (O (I 0))) (2*m+7) (cfg G 0 (I 0)) := by
  apply Trip.start
  unfold U
  rw [show 2*m+3=2*(m+1)+1 by omega,ones_add (2*(m+1)) 1]
  refine Trip.prefix (evenTurn 0 (m+1) (I (O (I 0))) (.inr (by sv_ink))) ?_
  rw [(zeros_empty _ 0).mpr rfl]
  sv_run 2

private theorem eraseLast : Segment (cfg G 0 (I 0)) 19 (cfg F 0 (I 0)) := by
  apply Trip.start
  sv_run 19

/-- End one transition short of the first positive blank. -/
theorem terminal (m : Nat) :
    Segment (P (I (O (I (I 0)))) (2*m)) (6*m+35) (cfg F 0 (I 0)) := by
  rw [show 6*m+35=4*m+9+(2*m+7)+19 by omega]
  exact ((rewindOne (I 0) m).append (singleton m)).append eraseLast

theorem last : tick machine (cfg F 0 (I 0))=some (.blank B) := by rfl

end BusyBeaver.Blanking.Seven
