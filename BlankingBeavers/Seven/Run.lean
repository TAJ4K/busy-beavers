import BlankingBeavers.Seven.Table
import BlankingBeavers.Maximum
import BlankingBeavers.Seven.Sweeps
import BlankingBeavers.Seven.Clock

/-!
End-to-end physical trace of the seven-state blanker. A stage has p
sentinels and x counter marks separated by one zero. The k-zero gap
between the counter and the head implements a single exponentiation.
-/
namespace BusyBeaver.Blanking.Seven

def stage (p x k : Nat) := P (zeros k (ones x (O (ones p 0)))) 4

theorem consume (k l : Nat) :
    Segment (P (zeros k l) 4) (walk k) (P l (row k)) := by
  induction k generalizing l with
  | zero => exact .nil _
  | succ k ih =>
    have h : zeros (k+1) l=zeros k (O l) := by rw [zeros_add]; rfl
    obtain ⟨m,pos,e⟩ := row_even k
    rw [h,walk,row,e,show 2*(2*m)+4=4*m+4 by omega]
    have a := ih (O l)
    rw [e] at a
    exact a.append (double l m pos)

theorem round (p x k : Nat) :
    Segment (stage p (x+3) k) (cost k) (stage p x (width k)) := by
  let l := ones x (O (ones p 0))
  have a := consume k (I (I (I l)))
  obtain ⟨m,_,e⟩ := row_even k
  rw [e] at a
  unfold stage cost width
  rw [e,show 3*(2*m)+21=6*m+21 by omega]
  exact a.append (triple l m)

theorem countdown (p i r : Nat) :
    Segment (stage p (3*i+r) 4) (duration i) (stage p r (gap i)) := by
  induction i generalizing r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; exact .nil _
  | succ i ih =>
    rw [show 3*(i+1)+r=3*i+(r+3) by omega,duration,gap]
    exact (ih (r+3)).append (round p r (gap i))

private theorem oneLeft (k : Nat) :
    Segment (stage 1 1 k) (cost k+14) (stage 1 (row k+1) 4) := by
  have a := consume k (I (O (I 0)))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [cost,h,show walk k+(3*(2*m)+21)+14=walk k+(6*m+35) by omega]
  exact a.append (one m)

private theorem twoLeft (k : Nat) :
    Segment (stage 1 2 k) (cost k+12) (stage 2 (row k) 4) := by
  have a := consume k (I (I (O (I 0))))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [cost,h,show walk k+(3*(2*m)+21)+12=walk k+(6*m+33) by omega]
  exact a.append (setup (I 0) m)

private theorem finish (k : Nat) :
    Segment (stage 2 1 k) (cost k+14) (cfg F 0 (I 0)) := by
  have a := consume k (I (O (I (I 0))))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [cost,h,show walk k+(3*(2*m)+21)+14=walk k+(6*m+35) by omega]
  exact a.append (terminal m)

theorem start : Segment (.blank A) 60 (stage 1 4 4) :=
  enter.append (setup 0 2)

theorem seed : Segment (.blank A) (5671+cost 128) (stage 1 (3*first+2) 4) := by
  have a : Segment (.blank A) 5657 (stage 1 1 128) :=
    start.append (round 1 1 4)
  have b := a.append (oneLeft 128)
  rw [index_one,show 5657+(cost 128+14)=5671+cost 128 by omega] at b
  exact b

theorem firstPhase (i : Nat) :
    Segment (stage 1 (3*i+2) 4) (duration (i+1)+12) (stage 2 (3*after i+1) 4) := by
  have a := (countdown 1 i 2).append (twoLeft (gap i))
  rw [index_two,←Nat.add_assoc,←duration] at a
  exact a

theorem secondPhase (j : Nat) :
    Segment (stage 2 (3*j+1) 4) (duration (j+1)+14) (cfg F 0 (I 0)) := by
  have a := (countdown 2 j 1).append (finish (gap j))
  rw [←Nat.add_assoc,←duration] at a
  exact a

theorem before :
    Segment (.blank A) (5697+cost 128+duration (first+1)+duration (second+1))
      (cfg F 0 (I 0)) := by
  have a := (seed.append (firstPhase first)).append (secondPhase second)
  rw [show 5697+cost 128+duration (first+1)+duration (second+1)=
    5671+cost 128+(duration (first+1)+12)+(duration (second+1)+14) by omega]
  exact a

theorem full_run : Clean machine B (.blank A) score := by
  have endRun : Clean machine B (cfg F 0 (I 0)) 1 := .last last ⟨rfl,rfl⟩ rfl
  rw [score_eq,show 5698+cost 128+duration (first+1)+duration (second+1)=
    5697+cost 128+duration (first+1)+duration (second+1)+1 by omega]
  exact before.clean endRun

theorem first_B : FirstIn machine B score :=
  full_run.first (by rw [score_eq]; omega)

theorem cleans : CleansAt machine score := ⟨B,first_B⟩

end BusyBeaver.Blanking.Seven
