import BlankingBeavers.Eight.Normal
import BlankingBeavers.Eight.Halting

/-!
The small blanker can erase the last mark in its first visit to H1.
The action 0RZ writes zero, moves right and halts in the same step.
-/

namespace BusyBeaver.Blanking.Eight

def cleaner : Program 8 := withHalt normalizedHalt true

def renderProgram (P : Program 8) : String :=
  let label (p : Option (Fin 8)) := match p with
    | none => 'Z'
    | some q => Char.ofNat ('A'.toNat + q.val)
  let action := fun q b =>
    let (p,w,d) := P q b
    String.mk [if w then '1' else '0',if d then 'R' else 'L',label p]
  String.intercalate "_" ([A,B,C,D,E,F,G,H].map fun q => action q false ++ action q true)

theorem cleaner_string :
    renderProgram cleaner = "1RB0LG_1LC0RE_1LD1LB_1LA0LF_1RE1RD_0LH0LD_0LF1LG_1RE0RZ" := by decide

theorem working_cleaner : working cleaner=normalizedHalt :=
  working_withHalt normalizedHalt true

theorem haltEndpoint :
    prefixView normalizedHalt (.blank A) (cleanScore-1)=some (cfg H 0 (I 0)) :=
  haltActions.start beforeSmall.1.endpoint

theorem haltRule : ∀ (q : Fin 8) (b : Bool),
    normalizedHalt q b = if q=H ∧ b then none else normalizedShort q b := by decide

private theorem agreement {v z : V} {t : Nat}
    (e : prefixView normalizedHalt v t=some z) :
    prefixView normalizedShort v t=some z := by
  induction t generalizing v with
  | zero => exact e
  | succ t ih =>
    cases a : tick normalizedHalt v with
    | none => simp [prefixView,a] at e
    | some w =>
      have c : tick normalizedShort v=some w := by
        rw [tick,haltRule] at a
        split at a
        · contradiction
        exact a
      have tail : prefixView normalizedHalt w t=some z := by simpa [prefixView,a] using e
      simpa [prefixView,c] using ih tail

theorem unblanked (i : Nat) (p : 0<i) (lt : i<cleanScore) :
    ¬ Returns normalizedHalt (.blank A) i := by
  rw [returns_iff (.blank A)]
  rintro ⟨z,e,b⟩
  exact short_first_D.choose_spec.2.2 i p lt
    ((returns_iff (.blank A)).mpr ⟨_,agreement e,b⟩)

/-- The final entry reads one in H. It erases, moves right, and enters Z. -/
theorem lastWrite :
    ∃ c, execute (working cleaner) (.blank A) (cleanScore-1)=some c ∧
      c.state=H ∧ c.tape c.head=true ∧ cleaner c.state (c.tape c.head)=(none,false,true) ∧
      (finishStep c false true).head=c.head+1 ∧
      ∀ x, (finishStep c false true).tape x=false := by
  obtain ⟨c,w,r⟩ := prefix_sound haltEndpoint (Represents.blank A)
  have b : c.tape c.head=true := r.scan
  have s : c.state=H := r.state
  refine ⟨c,by rw [working_cleaner]; exact w,s,b,by rw [s,b]; rfl,rfl,?_⟩
  have clear : Clear ((cfg H 0 (I 0)).move (D,false,true)) := ⟨rfl,rfl⟩
  exact (repr_clear (r.move (D,false,true))).mp clear

theorem halts : HaltsBlankAt cleaner cleanScore := by
  obtain ⟨c,run,_,_,action,_,blank⟩ := lastWrite
  have h := beforeSmall.2
  exact ⟨by decide,cleanScore-1,c,false,true,by omega,run,action,blank⟩

theorem strict_halt : StrictHalt cleaner cleanScore := by
  refine ⟨halts,beforeSmall.2,by decide,?_⟩
  rw [working_cleaner]
  exact unblanked

theorem cleaner_result :
    StrictHalt cleaner cleanScore ∧ tripleTower 10<cleanScore ∧ cleanScore<tripleTower 11 :=
  ⟨strict_halt,small_lower_nested,small_upper_nested⟩

theorem cleaner_maximum (strict : Bool) : cleanScore ≤ BBclean 8 strict :=
  (BBclean_spec _ _).2 _ ⟨cleaner,halts,fun _ => strict_halt⟩

theorem cleaner_bound (strict : Bool) :
    tenTower (tenTower (tenTower 10)) < BBclean 8 strict :=
  Nat.lt_of_lt_of_le small_lower_nested (cleaner_maximum strict)

end BusyBeaver.Blanking.Eight
