import BlankingBeavers.Eight.Table
import BlankingBeavers.Eight.Run
import BlankingBeavers.Eight.Bounds
import BlankingBeavers.Prefix

/-!
The normalized eight-state blanker and its shorter cousin. The partial
version of the latter has exactly one undefined instruction, H1.
-/
namespace BusyBeaver.Blanking.Eight

def relabel (h : Bool) (q : Fin 8) : Fin 8 :=
  if h then #[A,D,E,B,G,F,H,C][q.val]?.getD A else #[A,D,F,B,H,G,E,C][q.val]?.getD A

def mirror (h : Bool) (v : V) := cfg (relabel h v.state) (v.right/2) (push v.scan v.left)

def Reflects (h : Bool) (M N : Machine 8) :=
  ∀ (q : Fin 8) (b : Bool), N (relabel h q) b =
    (M q b).map fun a => (relabel h a.1,a.2.1,!a.2.2)

theorem strongActions : Reflects false strong normalized := by unfold Reflects; decide
theorem shortActions : Reflects true short normalizedShort := by unfold Reflects; decide
theorem haltActions : Reflects true haltTable normalizedHalt := by unfold Reflects; decide

private theorem join (n : Nat) : push (n.testBit 0) (n/2)=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => exact push_zero _ _
  | succ i => rw [push_succ,Nat.testBit_succ]

theorem mirror_clear (h : Bool) (v : V) : Clear (mirror h v) ↔ Clear v := by
  constructor
  · rintro ⟨l,r⟩
    change v.right/2=0 at l
    change push (v.right.testBit 0) v.left=0 at r
    have a : v.left=0 := by unfold push at r; omega
    refine ⟨a,?_⟩
    rw [a] at r
    have j := join v.right
    rw [l] at j
    exact j.symm.trans r
  · rintro ⟨l,r⟩
    simp [mirror,Clear,View.scan,cfg,l,r,push]

variable {h : Bool} {M N : Machine 8} {v z : V} {t : Nat}

theorem Reflects.step (a : Reflects h M N) (one : tick M v=some z) :
    tick N (mirror h v)=some (mirror h z) := by
  cases e : M v.state v.scan with
  | none => simp [tick,e] at one
  | some r =>
    obtain ⟨p,w,d⟩ := r
    have hz : v.move (p,w,d)=z := by simpa [tick,e] using one
    subst z
    have b : (mirror h v).scan=v.scan := by exact push_zero _ _
    unfold tick
    rw [b,show (mirror h v).state=relabel h v.state from rfl,a,e]
    cases d <;> simp [mirror,cfg,View.move,View.scan,push_zero]
    simpa using (join v.left).symm

theorem Reflects.clean {s : Fin 8} (a : Reflects h M N) (run : Clean M s v t) :
    Clean N (relabel h s) (mirror h v) t := by
  induction run with
  | last step clear state =>
    exact .last (a.step step) ((mirror_clear _ _).mpr clear) (congrArg (relabel h) state)
  | next step dirty _ ih =>
    exact .next (a.step step) (fun q => dirty ((mirror_clear _ _).mp q)) ih

theorem Reflects.path (a : Reflects h M N) (run : prefixView M v t=some z) :
    prefixView N (mirror h v) t=some (mirror h z) := by
  induction t generalizing v with
  | zero =>
    have e : v=z := by simpa [prefixView] using run
    rw [e]; rfl
  | succ t ih =>
    cases b : tick M v with
    | none => simp [prefixView,b] at run
    | some u =>
      have p : prefixView M u t=some z := by simpa [prefixView,b] using run
      simpa [prefixView,a.step b] using ih p

theorem Reflects.start (a : Reflects h M N) (run : prefixView M (.blank A) t=some z) :
    prefixView N (.blank A) t=some (mirror h z) := by
  have e := a.path run
  rwa [show mirror h (.blank A)=.blank A by cases h <;> rfl] at e

theorem Segment.endpoint (r : Segment h v t z) : prefixView (machine h) v t=some z := by
  induction r with
  | nil => rfl
  | next step _ _ ih => simpa [prefixView,step] using ih

theorem normalized_run : Clean normalized B (.blank A) score :=
  strongActions.clean full_run

theorem normalized_short_run : Clean normalizedShort D (.blank A) cleanScore :=
  shortActions.clean small_run

theorem first_B : FirstIn normalized B score :=
  normalized_run.first before.2

theorem short_first_D : FirstIn normalizedShort D cleanScore :=
  normalized_short_run.first beforeSmall.2

theorem normalized_cleans : CleansAt normalized score := ⟨B,first_B⟩

theorem normalized_small : CleansAt normalizedShort cleanScore := ⟨D,short_first_D⟩

theorem normalized_result :
    CleansAt normalized score ∧ tenTower (third+1)<score ∧ score<tenTower (third+2) :=
  ⟨normalized_cleans,lower,upper⟩

theorem small_result :
    CleansAt normalizedShort cleanScore ∧ tenTower (smallSecond+1)<cleanScore ∧
      cleanScore<tenTower (smallSecond+2) := ⟨normalized_small,small_lower,small_upper⟩

theorem result :
    CleansAt normalized score ∧ tenTower (tenTower (tenTower (tenTower 85)))<score ∧
      score<tenTower (tenTower (tenTower (tenTower 86))) :=
  ⟨normalized_cleans,lower_nested,upper_nested⟩

theorem bound : tenTower (tenTower (tenTower (tenTower 85))) < BLB 8 (by decide) :=
  Nat.lt_of_lt_of_le lower_nested ((BLB_spec _).2 _ ⟨normalized,normalized_cleans⟩)

/-- Consecutive thresholds pick out a unique height. -/
private theorem bracket {f : Nat → Nat} (mono : ∀ {i j}, i≤j → f i≤f j)
    {s a : Nat} (lo : f a < s) (hi : s < f (a+1)) (h : Nat) :
    f h < s ∧ s < f (h+1) ↔ h=a := by
  constructor
  · rintro ⟨lowerH,upperH⟩
    by_cases lt : h < a
    · have u := mono (show h+1 ≤ a by omega)
      omega
    by_cases gt : a < h
    · have u := mono (show a+1 ≤ h by omega)
      omega
    omega
  · rintro rfl
    exact ⟨lo,hi⟩

theorem exact_height (i : Nat) :
    tenTower i < score ∧ score < tenTower (i+1) ↔ i=third+1 :=
  bracket tower_mono lower upper i

theorem exact_clean_height (i : Nat) :
    tenTower i < cleanScore ∧ cleanScore < tenTower (i+1) ↔ i=smallSecond+1 :=
  bracket tower_mono small_lower small_upper i

def tripleTower (i : Nat) := tenTower (tenTower (tenTower i))
def fourTower (i : Nat) := tenTower (tripleTower i)

theorem nested_height (i : Nat) : fourTower i < score ∧ score < fourTower (i+1) ↔ i=85 :=
  bracket (f:=fourTower)
    (fun p => tower_mono (tower_mono (tower_mono (tower_mono p))))
    lower_nested upper_nested i

theorem nested_clean_height (i : Nat) :
    tripleTower i < cleanScore ∧ cleanScore < tripleTower (i+1) ↔ i=10 :=
  bracket (f:=tripleTower) (fun p => tower_mono (tower_mono (tower_mono p)))
    small_lower_nested small_upper_nested i

theorem clean_lt_main : cleanScore < score :=
  Nat.lt_trans small_upper_nested
    (Nat.lt_of_le_of_lt (tower_mono (tower_mono (tower_mono
      (Nat.le_trans (show 11≤85 by decide) (Nat.le_trans (Nat.le_succ _) (towers 85)))))) lower_nested)

end BusyBeaver.Blanking.Eight
