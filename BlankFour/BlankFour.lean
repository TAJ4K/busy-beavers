import BlankFour.After
import BlankFour.Starts
import BlankFour.Elite
import BlankFour.Renewal
import BlankFour.Post
import BlankFour.Usage
import BlankFour.Data.Tree

/-!
The four-state binary Blanking Beaver problem. All bounds below begin
from a blank, bi-infinite tape, in state 0, and count working transitions.
See `first_positive_bound` for the result purely in terms of the physical
tape model. The score spectra exclude the immediate blank-to-blank step.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M N : Machine 4} {t j : Nat}

theorem tree_checked : TreeChecked := ⟨planR,okR⟩

theorem classification (h : CleansAt M t) : Outcome M t :=
  classify tree_checked exceptions h

theorem spectrum_four : Time 4 t ↔ t∈times := by
  constructor
  · rintro ⟨M,h⟩
    exact (classification h).counts
  · exact all_scores

theorem spectrum_three : Time 3 t ↔ 3≤t ∧ (t≤23 ∨ (25≤t ∧ t≤27) ∨ t=34) := by
  rw [←Small.three_iff]
  constructor
  · intro h
    obtain ⟨N,run,missing⟩ := absent_rows h (by decide)
    have result := classification run
    exact ⟨result.bounds.1,by
      by_cases ok : threeScore t=true
      · exact ok
      · exact (missing 3 (by decide) (result.needs_four ok 3)).elim⟩
  · rintro ⟨lo,ok⟩
    exact Small.three lo ok

theorem spectrum_two : Time 2 t ↔ 3≤t ∧ t≤8 := by
  constructor
  · intro h
    obtain ⟨N,run,missing⟩ := absent_rows h (by decide)
    have result := classification run
    refine ⟨result.bounds.1,Nat.le_of_not_gt fun gt => ?_⟩
    rcases result.needs_three gt 2 3 (by decide) with a|a
    · exact missing 2 (by decide) a
    · exact missing 3 (by decide) a
  · rintro ⟨lo,hi⟩
    exact Small.two lo hi

theorem BLB_two : BLB 2 (by decide)=8 := by
  obtain ⟨attains,maximal⟩ := BLB_spec (n:=2) (by decide)
  exact Nat.le_antisymm (spectrum_two.mp attains).2
    (maximal 8 (spectrum_two.mpr ⟨by decide,by decide⟩))

theorem BLB_three : BLB 3 (by decide)=34 := by
  obtain ⟨attains,maximal⟩ := BLB_spec (n:=3) (by decide)
  have bound := spectrum_three.mp attains
  exact Nat.le_antisymm (by omega)
    (maximal 34 (spectrum_three.mpr ⟨by decide,.inr (.inr rfl)⟩))

/-- Exact four-state, two-symbol Blanking Beaver value. -/
theorem BLB_four : BLB 4 (by decide)=32779477 := by
  obtain ⟨⟨M,run⟩,maximal⟩ := BLB_spec (n:=4) (by decide)
  exact Nat.le_antisymm (classification run).bounds.2 (maximal _ ⟨drozd,record_run⟩)

/-- Blankness after t transitions on the ordinary integer-indexed tape. -/
def Wiped (M : Machine 4) (t : Nat) :=
  ∃ d, Walk M (Config.blank 0) t d ∧ ∀ x, d.tape x=false

/-- Includes immediate returns at t = 1. -/
def FirstPositive (M : Machine 4) (t : Nat) :=
  0<t ∧ Wiped M t ∧ ∀ i, 0<i → i<t → ¬Wiped M i

theorem clean_iff_physical : CleansAt M t ↔ 1<t ∧ FirstPositive M t := by
  rw [CleansAt.ordinary]
  constructor
  · rintro ⟨_,lt,end',first⟩
    exact ⟨lt,by omega,end',first⟩
  · rintro ⟨lt,_,end',first⟩
    exact ⟨by decide,lt,end',first⟩

/-- The main result without reference to a maximum operator, list,
transition encoding, or compressed tape representation. -/
theorem first_positive_bound :
    FirstPositive drozd 32779477 ∧ ∀ (M : Machine 4) t, FirstPositive M t → t≤32779477 := by
  refine ⟨(clean_iff_physical.mp record_run).2,?_⟩
  intro N i h
  by_cases lt : 1<i
  · exact (classification (clean_iff_physical.mpr ⟨lt,h⟩)).bounds.2
  · omega

theorem at_record : CleansAt M 32779477 ↔ Isomorphic M drozd :=
  ⟨fun h => (classification h).champion,fun iso => iso.symm.transfers record_run⟩

theorem at_second : CleansAt M 66345 ↔ Isomorphic M second :=
  ⟨fun h => (classification h).runner,fun iso => iso.symm.transfers second_run⟩

theorem leaders (h : CleansAt M t) (high : 2566<t) :
    (t=66345 ∧ Isomorphic M second) ∨ (t=32779477 ∧ Isomorphic M drozd) := by
  cases classification h with
  | next time iso => exact .inl ⟨time,iso⟩
  | top time iso => exact .inr ⟨time,iso⟩
  | small => omega

theorem third : Time 4 2566 := spectrum_four.mpr (by decide +kernel)

theorem champion_blanks (h : CleansAt M 32779477) (i : Nat) :
    Wiped M i ↔ i=0 ∨ i=32779477 ∨ i=32779478 :=
  (return_walk (.blank _)).symm.trans ((at_record.mp h).returns_iff.trans (record_post i))

theorem runner_blanks (h : CleansAt M 66345) (i : Nat) :
    Wiped M i ↔ i=0 ∨ i=66345 ∨ i=66349 :=
  (return_walk (.blank _)).symm.trans ((at_second.mp h).returns_iff.trans (second_post i))

/-- Stronger than totality. Each of the eight table entries is consulted
before the first blank if it takes more than 169 steps. -/
theorem queries_all (h : CleansAt M t) (gt : 169<t) : ∀ q b, Queried M t q b :=
  seen_all ((classification (restrict_run h)).complete gt)

theorem instruction_bound (h : CleansAt M t) (le : size M≤j) : t≤limit j :=
  (classification h).instruction_bound le

theorem query_bound (h : CleansAt M t) (le : size (usedPart M t)≤j) : t≤limit j :=
  instruction_bound (restrict_run h) le

theorem high_iff : (t,M)∈highTables ↔ 169<t ∧ CleansAt M t :=
  ⟨high_ok,fun h => (classification h.2).high h.1⟩

theorem distribution (gt : 169<t) (h : Time 4 t) :
    multiplicity t=if t=709 then 24 else 12 := by
  obtain ⟨M,run⟩ := h
  exact (classification run).multiplicity gt

theorem same_program (a : CleansAt M t) (b : CleansAt N t) (gt : 169<t) (ne : t≠709) :
    Isomorphic M N := (classification a).unique_orbit (classification b) gt ne

theorem tied_programs : CleansAt M 709 ↔ Isomorphic M tie1 ∨ Isomorphic M tie2 := by
  constructor
  · exact fun h => (classification h).choices709
  · rintro (i|i)
    · exact i.symm.transfers tie.1
    · exact i.symm.transfers tie.2.1

theorem as_listed (h : CleansAt M t) (gt : 47<t) (atA : InA M t) : Listed M t := by
  have out := classification h
  have le := out.no_large_restart atA
  cases out with
  | small _ _ _ _ _ _ listed => exact listed gt
  | next | top => omega

/-- Maximum first blank in the starting state, allowing a translation. -/
theorem restart (h : CleansAt M t) (atA : InA M t) :
    t≤90 ∨ (t=121 ∧ Isomorphic M translated) := by
  by_cases hi : 90<t
  · exact .inr ((as_listed h (by omega) atA).starts hi atA)
  · exact .inl (by omega)

/-- Maximum first blank returning to the exact initial configuration. -/
theorem exact_restart (h : CleansAt M t) (same : AtStart M t) :
    t≤47 ∨ (t=48 ∧ Isomorphic M stationary) := by
  by_cases hi : 47<t
  · exact .inr ((as_listed h hi ⟨_,same,rfl⟩).repeats same)
  · exact .inl (by omega)

/-- Complete timetable of blank instants for every score above 169. -/
theorem late_blanks (h : CleansAt M t) (high : 169<t) (i : Nat) :
    Wiped M i ↔ i∈blankTimes t :=
  (return_walk (.blank _)).symm.trans ((classification h).schedule high i)

theorem last_blank_bound (h : CleansAt M t) (high : 169<t) (i : Nat) (late : t+7<i) :
    ¬Wiped M i := by
  rw [late_blanks h high]
  unfold blankTimes further
  split <;> (repeat' split) <;> simp [schedule] <;> omega

/-- Two distinct starts can both score above 77 only on the record
program. Their scores must then be 84 and 32,779,477. -/
theorem two_start_bound {p q : State} {u : Nat} (diff : p≠q)
    (a : Clean M (.blank p) t) (b : Clean M (.blank q) u) (order : u≤t) :
    u≤77 ∨ (u=84 ∧ t=32779477 ∧ Isomorphic (rename M p 0) drozd) := by
  by_cases short : t≤77
  · exact .inl (Nat.le_trans order short)
  have run : CleansAt (rename M p 0) t := by
    refine ⟨by decide,by omega,?_⟩
    change Clean (rename M p 0) (.blank 0) t
    simpa only [renamed,View.blank,show swap p 0 p=0 by simp [swap]] using rename_run a p 0
  have nz : swap p 0 q≠0 := by
    intro h
    have involution := invol p 0 q
    rw [h,show swap p 0 0=p by by_cases hp : (0:State)=p <;> simp [swap,hp]] at involution
    exact diff involution
  exact (classification run).two_starts nz (rename_run b p 0) order


/-- Adding the immediate return gives the full positive spectrum. -/
theorem physical_spectrum : (∃ M, FirstPositive M t) ↔ t=1 ∨ t∈times := by
  constructor
  · rintro ⟨M,h⟩
    have pos := h.1
    by_cases gt : 1<t
    · exact .inr (spectrum_four.mp ⟨M,clean_iff_physical.mpr ⟨gt,h⟩⟩)
    · exact .inl (by omega)
  · rintro (rfl|mem)
    · let M : Machine 4 := fun _ _ => some (0,false,true)
      have blank : Return M (.blank 0) 1 := ⟨.blank 0,rfl,rfl,rfl⟩
      exact ⟨M,by decide,(return_walk (.blank _)).mp blank,fun i pos small => by omega⟩
    · obtain ⟨M,h⟩ := spectrum_four.mpr mem
      exact ⟨M,(clean_iff_physical.mp h).2⟩

theorem restricted_size (M : Machine 4) (t : Nat) : size (usedPart M t)≤size M := by
  have cell (q b) : (usedPart M t q b).isSome.toNat ≤ (M q b).isSome.toNat := by
    by_cases h : Queried M t q b <;> simp [usedPart,h]
  have row (q : State) := Nat.add_le_add (cell q false) (cell q true)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (row 0) (row 1)) (row 2)) (row 3)

theorem sharp_queries (lo : 3≤j) (hi : j≤8) :
    ∃ M : Machine 4, CleansAt M (limit j) ∧ size M=j ∧ size (usedPart M (limit j))=j := by
  obtain ⟨M,h,e⟩ := sharp lo hi
  have le := restricted_size M (limit j)
  rw [e] at le
  refine ⟨M,h,e,Nat.le_antisymm le (Nat.le_of_not_gt fun lt => ?_)⟩
  have impossible : limit j≤limit (j-1) := query_bound h (by omega)
  have : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

end BusyBeaver.BlankFour
