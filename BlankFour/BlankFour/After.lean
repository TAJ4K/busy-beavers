import BlankFour.Elite
import BlankFour.Post

/-!
Once the initial score exceeds 169, it determines every future blank time.
The proof checks the finite gaps and a nonblanking tail for each canonical
table. Three kinds of short translated cycle supplement the one-instruction
drift test.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

/-- Gaps between successive blanks after the initial score. -/
def further (t : Nat) : List Nat :=
  if t=171 ∨ t=172 ∨ t=976 then []
  else if t=199 ∨ t=217 ∨ t=2510 ∨ t=2566 then [1,1]
  else if t=229 ∨ t=232 ∨ t=66345 then [4]
  else if t=319 then [7]
  else [1]

/-- Cumulative sums, including the starting instant. -/
def schedule : List Nat → List Nat
  | [] => [0]
  | k::ks => 0 :: (schedule ks).map (k+·)

def blankTimes (t : Nat) := schedule (t::further t)

namespace After
local notation "O" => Merging.push false
local notation "I" => Merging.push true

variable {M : Machine 4} {v : View 4} {i t m : Nat} {q : State}

theorem excluded (no : ∀ j, ¬Clean M v j) (i : Nat) : ¬Return M v (i+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    apply no (i+1)
    refine clean_iff.mpr ⟨by omega,h,?_⟩
    rintro (_|j) pos lt
    · omega
    exact ih j (by omega)

/-- The two scores 171 and 172 share this five-step tail from state D. -/
def five (b : Bool) := table (if b then 0xf4f9fc5777 else 0xf4f9dc57f7)

local macro "advanceA " a:term : tactic => `(tactic|
  (refine Span.go (a:=$a) ?_ ?_ ?_
   · simp only [View.scan,ones_succ,ones_zero,push_zero,Nat.zero_testBit]
     first | rfl | unfold five; split <;> rfl
   · simp only [clear_move,ones_succ,ones_zero,div_push,Nat.zero_div,push_empty,
       Bool.true_eq_false,not_false_eq_true,and_false,false_and]
   simp only [View.move,if_true,if_false,Bool.false_eq_true,ones_succ,ones_zero,
       div_push,push_zero,Nat.zero_div,Nat.zero_testBit,blank_zero]))

def config5 (n : Nat) : View 4 := ⟨3,0,O (O (O (ones n)))⟩

theorem period5 (b : Bool) (n : Nat) : Hops (five b) (config5 n) (config5 (n+1)) := by
  refine ⟨5,by decide,?_⟩
  unfold config5
  advanceA (0,true,true)
  advanceA (1,true,true)
  advanceA (1,true,false)
  advanceA (2,false,false)
  advanceA (3,false,false)
  exact .nil _

/-- After the second blank of the 319-step program, B and C alternate. -/
def config2 (n : Nat) : View 4 := ⟨1,0,O (ones n)⟩

theorem period2 (n : Nat) : Hops (table 0xb4fb5f6677) (config2 n) (config2 (n+2)) := by
  refine ⟨2,by decide,?_⟩
  unfold config2
  advanceA (2,true,false)
  advanceA (1,true,false)
  exact .nil _

/-- The 976-step program starts this three-step tail in B. -/
def config3 (n : Nat) : View 4 := ⟨1,O (ones n),0⟩

theorem period3 (n : Nat) : Hops (table 0xa5793c66d7) (config3 n) (config3 (n+1)) := by
  refine ⟨3,by decide,?_⟩
  unfold config3
  advanceA (2,true,false)
  advanceA (0,true,true)
  advanceA (1,false,true)
  exact .nil _

def quiet (m : Nat) (q : State) :=
  (table m q false == some (q,true,false)) ||
  (table m q false == some (q,true,true)) ||
  (q==3 && (m==0xf4f9fc5777 || m==0xf4f9dc57f7)) ||
  (q==1 && (m==0xb4fb5f6677 || m==0xa5793c66d7))

theorem quiet_sound (ok : quiet m q=true) (i : Nat) : ¬Return (table m) (.blank q) (i+1) := by
  simp only [quiet,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ((left|right)|⟨rfl,rfl|rfl⟩)|⟨rfl,rfl|rfl⟩
  · exact drifts left i
  · exact drifts right i
  · exact excluded (Hops.forever (f:=config5) (g:=Nat.succ) (period5 true) 0) i
  · exact excluded (Hops.forever (f:=config5) (g:=Nat.succ) (period5 false) 0) i
  · exact excluded (Hops.forever (f:=config2) (g:=fun n => n+2) period2 0) i
  · exact excluded (Hops.forever (f:=config3) (g:=Nat.succ) period3 0) i

def check (m : Nat) (q : State) : List Nat → Bool
  | [] => quiet m q
  | k::ks =>
    Small.test (table m) (.blank q) k &&
      match prefixView (table m) (.blank q) k with
      | none => false
      | some z => check m z.state ks

theorem check_sound {gaps : List Nat} (ok : check m q gaps=true) :
    Return (table m) (.blank q) i ↔ i∈schedule gaps := by
  induction gaps generalizing i q with
  | nil =>
    cases i with
    | zero => exact ⟨fun _ => by simp [schedule],fun _ => ⟨.blank q,rfl,rfl,rfl⟩⟩
    | succ i => simp [schedule,quiet_sound (show quiet m q=true from ok) i]
  | cons k ks ih =>
    rw [check] at ok
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    have run := Small.verified first
    obtain ⟨⟨p,l,r⟩,pre,clear⟩ := (clean_iff.mp run).2.1
    obtain ⟨hl,hr⟩ : l=0 ∧ r=0 := clear
    subst l r
    rw [pre] at tail
    change check m p ks=true at tail
    have path : Lands (table m) (.blank q) k p := pre
    rw [schedule,List.mem_cons,List.mem_map]
    constructor
    · intro hit
      rcases after_positive run hit with zero|ge
      · exact .inl zero
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
      exact .inr ⟨j,(ih tail).mp ((shift_return path).mp hit),rfl⟩
    · rintro (rfl|⟨j,h,rfl⟩)
      · exact ⟨.blank q,rfl,rfl,rfl⟩
      · exact (shift_return path).mpr ((ih tail).mpr h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem verified :
    highCodes.all (fun p => check p.2 0 (p.1::further p.1))=true := by decide +kernel

theorem canonical_schedule (h : (t,M)∈canonical) (i : Nat) :
    Return M (.blank 0) i ↔ i∈blankTimes t := by
  simp only [canonical,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨⟨j,m⟩,mem,rfl,rfl⟩
  · rw [record_post]
    change _ ↔ i∈[0,32779477,32779478]
    simp
  · rw [second_post]
    change _ ↔ i∈[0,66345,66349]
    simp
  · exact check_sound (gaps:=j::further j) (List.all_eq_true.mp verified _ mem)

end After

theorem Outcome.schedule {M : Machine 4} {t : Nat} (out : Outcome M t) (high : 169<t) (i : Nat) :
    Return M (.blank 0) i ↔ i∈blankTimes t := by
  obtain ⟨N,mem,iso⟩ := out.canonical high
  exact iso.returns_iff.trans (After.canonical_schedule mem i)

end BusyBeaver.BlankFour
