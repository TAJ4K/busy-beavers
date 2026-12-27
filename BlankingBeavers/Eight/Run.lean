import BlankingBeavers.Eight.Table
import BlankingBeavers.Maximum
import BlankingBeavers.Eight.Stages

/-!
Both machines reach a final isolated mark under G. The second machine
has never consulted G1 up to this point.
-/
namespace BusyBeaver.Blanking.Eight

theorem start : Segment false (.blank A) 22179
    (stage (I (O (I 0))) 252 4) := by
  have a := enter.append (consume 5 (I (I (O (O (I 0))))))
  exact a.append (setup (O (I 0)) 126)

theorem startSmall : Segment true (.blank A) 410 (stage (I 0) 28 4) := by
  have a := enterSmall.append (consume 2 (I (I 0)))
  exact a.append (setup 0 14)

/-- Consuming the separator exposes another counter of size one. -/
private theorem extra (i : Nat) (c : 3*i=252) :
    Segment false (.blank A) (22179+duration i+(cost (gap i+1)+14))
      (stage (I 0) (row (gap i+1)+1) 4) := by
  have a := countdown (flag:=false) (I (O (I 0))) i 0
  rw [c] at a
  have e : stage (I (O (I 0))) 0 (gap i)=stage (I 0) 1 (gap i+1) := by
    unfold stage
    rw [zeros_add (gap i) 1]
    rfl
  rw [e] at a
  exact (start.append a).append (oneLeft _)

theorem before :
    Segment false (.blank A) (score-1) (cfg G 0 (I 0)) ∧ 1<score := by
  have a := extra base (by rw [base_eq])
  rw [index_first] at a
  have b := a.append (onePhase first)
  rw [←second_def] at b
  have c := b.append (twoPhase second)
  rw [←third_def] at c
  have d := c.append (finalPhase third)
  have e := pre_eq third
  have s := score_eq
  exact ⟨by
    rw [show score-1=
      22179+duration base+(cost (gap base+1)+14)+(duration (first+1)+14)+
        (duration (second+1)+12)+pre third by omega]
    exact d,by omega⟩

theorem beforeSmall :
    Segment true (.blank A) (cleanScore-1) (cfg G 0 (I 0)) ∧ 1<cleanScore := by
  have a := onePhase (flag:=true) seed
  rw [show 3*seed+1=28 by rw [seed_eq],←smallFirst_def] at a
  have b := (startSmall.append a).append (twoPhase smallFirst)
  rw [←smallSecond_def] at b
  have c := b.append (finalPhase smallSecond)
  have e := pre_eq smallSecond
  have s := cleanScore_eq
  exact ⟨by
    rw [show cleanScore-1=410+(duration (seed+1)+14)+(duration (smallFirst+1)+12)+
      pre smallSecond by omega]
    exact c,by omega⟩

theorem strongLast : tick (moving false) (cfg G 0 (I 0))=some (.blank D) := by rfl
theorem smallLast : tick (moving true) (cfg G 0 (I 0))=some (.blank B) := by rfl

private theorem complete {flag : Bool} {s : Fin 8} {t : Nat}
    (a : Segment flag (.blank A) (t-1) (cfg G 0 (I 0)) ∧ 1<t)
    (last : tick (moving flag) (cfg G 0 (I 0))=some (.blank s)) :
    Clean (moving flag) s (.blank A) t := by
  obtain ⟨h,b⟩ := a
  have full := h.clean (Clean.last last ⟨rfl,rfl⟩ rfl)
  rw [show t-1+1=t by omega] at full
  exact full

theorem full_run : Clean strong D (.blank A) score :=
  complete before strongLast

theorem small_run : Clean short B (.blank A) cleanScore :=
  complete beforeSmall smallLast

theorem cleans : CleansAt strong score := ⟨D,full_run.first before.2⟩

theorem small_cleans : CleansAt short cleanScore := ⟨B,small_run.first beforeSmall.2⟩

end BusyBeaver.Blanking.Eight
