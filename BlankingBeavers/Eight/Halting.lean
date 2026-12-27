import BlankingBeavers.Maximum

/-!
Busy Cleaner semantics. A total table includes a final-state option with a
write and a move, exactly as in 0RZ. The time to halt includes this step.
The working actions alone suffice to bound all possible times, since two
programs with the same working actions take their first halt at the same time.
-/

namespace BusyBeaver.Blanking

/-- Each action gives (next state, write bit, move right). The next
state none denotes Z. The write and move still take effect. -/
abbrev Program (n : Nat) := Fin n → Bool → Option (Fin n) × Bool × Bool

/-- The working part has a missing action exactly where the program halts. -/
def working (P : Program n) : Machine n := fun q b =>
  let a := P q b
  a.1.map fun p => (p, a.2)

/-- Fill every missing action with an erase-and-halt instruction. -/
def withHalt (M : Machine n) (right : Bool) : Program n := fun q b =>
  match M q b with
  | none => (none,false,right)
  | some (p,w,d) => (some p,w,d)

@[simp] theorem working_withHalt (M : Machine n) (right : Bool) :
    working (withHalt M right) = M := by
  funext q b
  cases h : M q b with
  | none => simp [working,withHalt,h]
  | some a => obtain ⟨p,w,d⟩ := a; simp [working,withHalt,h]

structure Halted where
  head : Int
  tape : Int → Bool

def finishStep (c : Config n) (write right : Bool) : Halted :=
  { head := if right then c.head+1 else c.head-1
    tape := fun x => if x=c.head then write else c.tape x }

/-- Execute exactly k working actions followed by one halting action.
The tape immediately after the halting action must be blank. -/
def HaltsBlankAt (P : Program n) (t : Nat) : Prop :=
  ∃ h : 0<n, ∃ k c w d, t=k+1 ∧ execute (working P) (.blank ⟨0,h⟩) k=some c ∧
    P c.state (c.tape c.head)=(none,w,d) ∧ ∀ x, (finishStep c w d).tape x=false

/-- This stronger score also requires a mark after every positive proper prefix. -/
def StrictHalt (P : Program n) (t : Nat) : Prop :=
  HaltsBlankAt P t ∧ 1<t ∧ ∃ h : 0<n, ∀ i, 0<i → i<t →
    ¬ Returns (working P) (.blank ⟨0,h⟩) i

private theorem halt_last {P : Program n} {t m : Nat} {h : 0<n} {e : Config n}
    (halt : HaltsBlankAt P t)
    (run : execute (working P) (.blank ⟨0,h⟩) m=some e) : m<t := by
  obtain ⟨_,k,c,w,d,rfl,pre,last,_⟩ := halt
  have stop : step (working P) c=none := by simp [step,working,last]
  by_cases done : m<k+1
  · exact done
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤m by omega)
  rw [Nat.add_assoc,execute_add pre,Nat.add_comm 1,execute,stop] at run
  contradiction

private theorem halt_time_unique {P Q : Program n} {t u : Nat}
    (a : HaltsBlankAt P t) (b : HaltsBlankAt Q u) (agree : working P=working Q) : t=u := by
  have le {P Q : Program n} {t u : Nat}
      (a : HaltsBlankAt P t) (b : HaltsBlankAt Q u) (same : working P=working Q) : t≤u := by
    obtain ⟨h,k,c,_,_,rfl,run,_⟩ := a
    rw [same] at run
    exact halt_last (h:=h) b run
  exact Nat.le_antisymm (le a b agree) (le b a agree.symm)

/-- Either convention can be used for the maximum. In both cases the
machine halts with every cell blank. Setting strict to true additionally
requires the first positive blank to coincide with the halt. -/
def CleanerTime (n : Nat) (strict : Bool) (t : Nat) : Prop :=
  ∃ P : Program n, HaltsBlankAt P t ∧ (strict=true → StrictHalt P t)

private def Qualifies (strict : Bool) (M : Machine n) (t : Nat) : Prop :=
  ∃ P : Program n, working P=M ∧ HaltsBlankAt P t ∧ (strict=true → StrictHalt P t)

private theorem cleaner_max (strict : Bool) (L : List (Machine n)) :
    ∃ b, (b=0 ∨ CleanerTime n strict b) ∧ ∀ M ∈ L, ∀ t, Qualifies strict M t → t≤b := by
  classical
  induction L with
  | nil => exact ⟨0,.inl rfl,by simp⟩
  | cons M L ih =>
    obtain ⟨b,good,bound⟩ := ih
    by_cases later : ∃ t, Qualifies strict M t ∧ b<t
    · obtain ⟨t,⟨P,work,run,extra⟩,lt⟩ := later
      refine ⟨t,.inr ⟨P,run,extra⟩,?_⟩
      intro N mem u score
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨Q,workQ,q,_⟩ := score
        exact Nat.le_of_eq (halt_time_unique q run (workQ.trans work.symm))
      exact Nat.le_trans (bound N mem u score) (Nat.le_of_lt lt)
    refine ⟨b,good,?_⟩
    intro N mem u score
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_of_not_gt fun h => later ⟨u,score,h⟩
    exact bound N mem u score

/-- Maximum halting time with a final blank tape, zero if no such table exists. -/
noncomputable def BBclean (n : Nat) (strict : Bool := false) :=
  (cleaner_max strict (allMachines n)).choose

theorem BBclean_spec (n : Nat) (strict : Bool) :
    (BBclean n strict=0 ∨ CleanerTime n strict (BBclean n strict)) ∧
    ∀ t, CleanerTime n strict t → t≤BBclean n strict := by
  obtain ⟨good,upper⟩ := (cleaner_max strict (allMachines n)).choose_spec
  refine ⟨good,?_⟩
  rintro t ⟨P,run,extra⟩
  exact upper (working P) (mem_allMachines _) t ⟨P,rfl,run,extra⟩

end BusyBeaver.Blanking
