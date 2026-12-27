import BlankingBeavers.Six.Trace

/-!
Elementary moves for the six-state blanker. The erasing sweep can
preserve a mark on either side of the swept region.
-/
namespace BusyBeaver.Blanking.Six.Ladder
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
    ls_step
    exact ⟨_,ih _,by omega⟩

private theorem skip (n l r : Nat) :
    Segment (cfg E l (ones n r)) n (cfg E (ones n l) r) := by
  induction n generalizing l with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [ones,ones,←extend n l]
    ls_step
    exact ⟨_,ih _,by omega⟩

private theorem erase (n l r : Nat) (keep : l≠0 ∨ r≠0) :
    Segment (cfg B l (ones (2*n) r)) (2*n) (cfg B (zeros (2*n) l) r) := by
  induction n generalizing l with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [Nat.mul_succ,zeros_add,show 2*n+2=2+2*n by omega,ones_add]
    change Trip (cfg B l (I (I (ones (2*n) r)))) _ _ _
    iterate 2 ls_step
    exact ⟨_,ih (O (O l)) (by simp [O,push_false,keep]),by omega⟩

/-- On the right we sometimes retain a final 01 after the run of ones. -/
def U (l n r : Nat) := cfg C l (I (ones n r))

private theorem evenTurn (l m r : Nat) (keep : l≠0 ∨ r≠0) :
    Segment (U (I l) (2*m) r) (2*m+3) (cfg B (zeros (2*m+2) l) r) := by
  apply Trip.start
  unfold U
  iterate 3 ls_step
  rw [zeros_add]
  exact ⟨_,erase m (O (O l)) r (by simp [O,push_false,keep]),by omega⟩

private theorem oddTurn (l m : Nat) (keep : l≠0) :
    Segment (P (I l) (2*m+1)) (2*m+4) (cfg F (zeros (2*m+3) l) 0) := by
  apply Trip.start
  unfold P
  rw [ones_add (2*m) 1]
  refine Trip.prefix (evenTurn l m (I 0) (.inl keep)) ?_
  rw [show 2*m+3=1+(2*m+2) by omega,zeros_add 1]
  ls_run 1

private theorem paint (l n : Nat) :
    Segment (cfg F (zeros n (I l)) 0) (n+3) (P l (n+2)) := by
  apply Trip.start
  ls_step
  change Trip (cfg C (zeros (n+1) (I l)) 0) _ _ _
  refine Trip.prefix (fill (n+1) (I l) 0) ?_
  unfold P
  ls_run 1

private theorem pair (l m : Nat) :
    Segment (P (I (I l)) (2*m+1)) (4*m+10) (P l (2*m+5)) := by
  have h := (oddTurn (I l) m (by bs_ink)).append (paint l (2*m+3))
  rw [show 2*m+4+(2*m+3+3)=4*m+10 by omega] at h
  exact h

private theorem pairLast (l m : Nat) :
    Segment (P (I (O (I l))) (2*m+1)) (4*m+11) (P l (2*m+6)) := by
  have h := oddTurn (O (I l)) m (by bs_ink)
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
    iterate 3 ls_step
    refine Trip.prefix (skip (2*(n+1)) (O (I l)) 0) ?_
    rw [show 2*(n+1)=2*n+1+1 by omega,ones]
    iterate 5 ls_step
    have hh := pairs l n 1
    rw [show 2*1+4*n+6=4*(n+1)+4 by omega] at hh
    refine ⟨_,hh,?_⟩
    simp only [Nat.pow_two,Nat.mul_succ,Nat.succ_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.zero_mul,Nat.one_mul]
    omega

/-- Erase to the right, create a guard mark, rewind the run of blanks. -/
private theorem rewind (l m : Nat) :
    Segment (P (I (I l)) (2*m)) (4*m+8) (U l (2*m+2) (O (I 0))) := by
  apply Trip.start
  refine Trip.prefix (evenTurn (I l) m 0 (.inl (by bs_ink))) ?_
  rw [show 2*m+2=2*m+1+1 by omega,zeros]
  iterate 3 ls_step
  refine Trip.prefix (fill (2*m+1) (I l) (O (I 0))) ?_
  unfold U
  ls_run 1

/-- Consume the third counter mark. The right-hand guard ensures no early blank. -/
private theorem third (l m : Nat) :
    Segment (U (I l) (2*m+2) (O (I 0))) (2*m+13) (P (zeros (2*m+4) l) 4) := by
  apply Trip.start
  rw [show 2*m+2=2*(m+1) by omega]
  refine Trip.prefix (evenTurn l (m+1) (O (I 0)) (.inr (by bs_ink))) ?_
  rw [show 2*(m+1)+2=2*m+4 by omega]
  unfold P
  ls_run 8

theorem triple (l m : Nat) :
    Segment (P (I (I (I l))) (2*m)) (6*m+21) (P (zeros (2*m+4) l) 4) := by
  rw [show 6*m+21=4*m+8+(2*m+13) by omega]
  exact (rewind (I l) m).append (third l m)

private theorem launch (m : Nat) :
    Segment (U 0 (2*m+2) (O (I 0))) (2*m+25) (P (zeros 4 (ones (2*m) (O (I 0)))) 4) := by
  apply Trip.start
  unfold U
  iterate 3 ls_step
  refine Trip.prefix (skip (2*m+2) (O (I 0)) (O (I 0))) ?_
  rw [show 2*m+2=2+(2*m) by omega,ones_add 2]
  iterate 7 ls_step
  exact ⟨_,third (ones (2*m) (O (I 0))) 0,by omega⟩

theorem setup (m : Nat) :
    Segment (P (I (I 0)) (2*m)) (6*m+33) (P (zeros 4 (ones (2*m) (O (I 0)))) 4) := by
  rw [show 6*m+33=4*m+8+(2*m+25) by omega]
  exact (rewind 0 m).append (launch m)

private theorem clearOnes (m : Nat) :
    Clean machine B (cfg F 0 (ones (2*m+1) 0)) (2*m+1) := by
  induction m with
  | zero =>
    change Clean machine B (cfg F 0 (I 0)) 1
    exact .last (z:=cfg B 0 0) (by simp [tick,View.scan,View.move,I,push_zero,F1,cfg] <;> rfl)
      ⟨rfl,rfl⟩ rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=2+(2*m+1) by omega,ones_add 2,Nat.add_comm 2]
    let r := ones (2*m+1) 0
    change Clean machine B (cfg F 0 (I (I r))) _
    apply Clean.next (z:=cfg B 0 (I r))
    · simp [tick,View.scan,View.move,I,push_zero,F1,cfg] <;> rfl
    · bs_ink
    apply Clean.next (z:=cfg F 0 r)
    · simp [tick,View.scan,View.move,I,push_zero,B1,cfg] <;> rfl
    · unfold r
      bs_ink
    exact ih

theorem wipe (m : Nat) :
    Clean machine B (P (I 0) (2*m)) (2*m+3) := by
  let r := ones (2*m) 0
  change Clean machine B (cfg C (I 0) (I r)) _
  apply Clean.next (z:=cfg B 0 (I (I r)))
  · simp [tick,View.scan,View.move,I,push_zero,C1,cfg] <;> rfl
  · bs_ink
  apply Clean.next (z:=cfg F 0 (I r))
  · simp [tick,View.scan,View.move,I,push_zero,B1,cfg] <;> rfl
  · bs_ink
  exact clearOnes m

end BusyBeaver.Blanking.Six.Ladder
