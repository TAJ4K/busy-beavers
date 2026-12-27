import BlankingBeavers.Eight.Normal

/-!
After its first blank the larger eight-state machine runs the six-state
clock again, saving exactly one startup step. This gives a second
positive blank and a permanent sweep.
-/
namespace BusyBeaver.Blanking.Eight
variable {v z e : V} {t u : Nat}

theorem endpoint : prefixView strong (.blank A) score=some (.blank D) :=
  full_run.endpoint

private theorem eraseTail (n : Nat) :
    Segment false (cfg F 0 (ones (2*n+1) 0)) (2*n) (cfg F 0 (I 0)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    apply Trip.start
    rw [show 2*n.succ+1=2+(2*n+1) by omega,ones_add 2]
    iterate 2 e_step
    exact ⟨_,ih,by omega⟩

private theorem wipe (n : Nat) :
    Segment false (P (I 0) (2*n)) (2*n+2) (cfg F 0 (I 0)) := by
  apply Trip.start
  unfold P
  iterate 2 e_step
  exact ⟨_,eraseTail n,by omega⟩

private theorem startAgain :
    Segment false (.blank D) 22164 (stage (I 0) 252 4) := by
  have a := enterAgain.append (consume 5 (I (I 0)))
  exact a.append (setup 0 126)

private theorem finishAgain (k : Nat) :
    Segment false (stage (I 0) 0 k) (walk (k+1)+(row (k+1)+2)) (cfg F 0 (I 0)) := by
  have a := consume (flag:=false) (k+1) (I 0)
  rw [zeros_add k 1] at a
  obtain ⟨m,_,h⟩ := row_even (k+1)
  rw [h] at a
  rw [h]
  exact a.append (wipe m)

def elapsed (i : Nat) := 22164+duration i+(walk (gap i+1)+(row (gap i+1)+2))

/-- The six-state countdown formula. Here base equals 84. -/
def sixClock (i : Nat) := 22165+duration i+(walk (gap i+1)+(row (gap i+1)+3))

private theorem delayIdentity (i : Nat) : elapsed i+2=sixClock i := by
  unfold elapsed sixClock
  omega

theorem delay_eq : elapsed base+2=sixClock base := delayIdentity base

private theorem lower_interval (i : Nat) : tenTower (i+1) < elapsed i+1 := by
  unfold elapsed
  have h := gap_lower (i+1)
  rw [gap,width] at h
  have e := width_succ (gap i)
  unfold width at e
  omega

private theorem upper_interval (i : Nat) : elapsed i+1 < tenTower (i+2) := by
  unfold elapsed
  have h := (budget_bound i).2
  have b := cost_eq (gap i)
  unfold budget at h
  rw [duration.eq_2 i] at h
  unfold cost at h b
  unfold width at b
  rw [walk,row]
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at *
  omega

theorem delay_lower : tenTower (base+1) < (elapsed base)+1 := lower_interval base

theorem delay_upper : (elapsed base)+1 < tenTower (base+2) := upper_interval base

theorem again : Segment false (.blank D) (elapsed base) (cfg F 0 (I 0)) := by
  have a := countdown (flag:=false) (I 0) base 0
  rw [show 3*base+0=252 by rw [base_eq]] at a
  exact (startAgain.append a).append (finishAgain _)

theorem againLast : tick strong (cfg F 0 (I 0))=some (.blank B) := by rfl

theorem againClean : Clean strong B (.blank D) ((elapsed base)+1) :=
  again.clean (.last againLast ⟨rfl,rfl⟩ rfl)

theorem againEnd : prefixView strong (.blank D) ((elapsed base)+1)=some (.blank B) := by
  rw [prefix_snoc,show prefixView strong (.blank D) (elapsed base)=some (cfg F 0 (I 0))
    from again.endpoint]
  exact againLast

end BusyBeaver.Blanking.Eight
