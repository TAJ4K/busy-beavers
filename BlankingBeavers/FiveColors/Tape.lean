import BlankingBeavers.FiveColors.Core

/-!
Connect the two streams to a tape indexed by all integers. This also
makes explicit that the head need not return to the origin on blanking.
-/

namespace BusyBeaver.BlankFiveColors

open Q Dir

structure Config (m : Nat) where
  state : Q
  head : Int
  tape : Int → Fin m

variable {m : Nat}

/-- One ordinary write/move/transition on the integer tape. -/
def Config.step (M : Table m) (c : Config m) : Config m :=
  let (w,d,p) := M c.state (c.tape c.head)
  ⟨p, if d=L then c.head-1 else c.head+1, fun x => if x=c.head then w else c.tape x⟩

def Config.view (c : Config m) : View m :=
  ⟨c.state, fun i => c.tape (c.head-i-1), fun i => c.tape (c.head+i)⟩

theorem view_step (M : Table m) (c : Config m) :
    (Config.step M c).view = step M c.view := by
  simp only [Config.step,step,Config.view,Int.natCast_zero,Int.add_zero,Int.sub_zero]
  obtain ⟨w,d,p,h⟩ : ∃ w d p, M c.state (c.tape c.head)=(w,d,p) :=
    ⟨_,_,_,rfl⟩
  rw [h]
  cases d with
  | L =>
    simp only [↓reduceIte, View.mk.injEq, true_and]
    constructor
    · funext i
      rw [if_neg (by omega)]
      unfold rest
      congr 1
      omega
    · funext i
      cases i with
      | zero =>
        simp only [push,Int.natCast_zero,Int.add_zero,if_neg (by omega : c.head-1 ≠ c.head)]
      | succ i =>
        cases i with
        | zero => rw [if_pos (by omega)]; rfl
        | succ i =>
          rw [if_neg (by omega)]
          simp only [push,rest]
          congr 1
          omega
  | R =>
    simp only [reduceCtorEq,↓reduceIte, View.mk.injEq, true_and]
    constructor
    · funext i
      cases i with
      | zero => rw [if_pos (by omega)]; rfl
      | succ i =>
        rw [if_neg (by omega)]
        simp only [push]
        congr 1
        omega
    · funext i
      rw [if_neg (by omega)]
      simp only [rest]
      congr 1
      omega

variable [NeZero m]

def initial : Config m := ⟨A,0,fun _ => 0⟩

def trace (M : Table m) : Nat → Config m
  | 0 => initial
  | n+1 => Config.step M (trace M n)

theorem view_trace (M : Table m) (n : Nat) :
    (trace M n).view = run M (blank A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,view_step,run,ih]

theorem view_blank (c : Config m) : IsBlank c.view ↔ ∀ x, c.tape x = 0 := by
  constructor
  · rintro ⟨q,h⟩ x
    by_cases side : x<c.head
    · have e := congrFun (congrArg View.l h) (c.head-x-1).toNat
      change c.tape (c.head-((c.head-x-1).toNat : Int)-1) = 0 at e
      rwa [show c.head-((c.head-x-1).toNat : Int)-1=x by omega] at e
    · have e := congrFun (congrArg View.r h) (x-c.head).toNat
      change c.tape (c.head+((x-c.head).toNat : Int)) = 0 at e
      rwa [show c.head+((x-c.head).toNat : Int)=x by omega] at e
  · intro h
    exact ⟨c.state,by simp [Config.view,h,blank]; rfl⟩

theorem ordinary (M : Table m) (n : Nat) :
    (∀ x, (trace M n).tape x = 0) ↔ IsBlank (run M (blank A) n) := by
  rw [← view_blank,view_trace]

/-- After a B-blank, spinout forces the next and all later tapes
to contain a mark. Here this excludes *every* other positive blank. -/
theorem sole_return {M : Table m} {x : Fin m} {t : Nat}
    (reflexive : M B 0 = (x,L,B)) (ink : x ≠ 0)
    (h : Goes M (blank A) t (blank B)) (long : 1<t) (n : Nat) :
    (∀ i, (trace M n).tape i = 0) ↔ n=0 ∨ n=t := by
  rw [ordinary]
  have a := cleans reflexive ink h long
  constructor
  · intro g
    by_cases h0 : n=0
    · exact .inl h0
    rcases Nat.lt_trichotomy n t with lt|eq|gt
    · exact (a.2.2 n (by omega) lt g).elim
    · exact .inr eq
    · exfalso
      apply spinout reflexive ink (show 0<n-t by omega)
      unfold Goes at h
      rw [← h, ← run_add, Nat.add_sub_of_le (by omega)]
      exact g
  · rintro (rfl|rfl)
    · exact ⟨A,rfl⟩
    · exact a.2.1

end BusyBeaver.BlankFiveColors
