import BlankFour.Exceptions
import BlankFour.Scores
import BlankFour.Small

/-!
Consequences of the search classification independent of the particular
proof tree. The final module supplies its closed kernel certificate.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {t j : Nat}

theorem Total.active (h : Total M) (q : State) : Active M q := ⟨false,h q false⟩
theorem Total.three (h : Total M) : Three M := fun p _ _ => .inl (h.active p)

theorem second_total : Total second := by unfold Total; decide
theorem drozd_total : Total drozd := by unfold Total; decide

theorem Outcome.counts (h : Outcome M t) : t ∈ times := by
  rw [times,List.mem_append]
  cases h with
  | small _ occ => exact .inl ((short_iff _).mp occ)
  | next eq => exact .inr (by simp [eq])
  | top eq => exact .inr (by simp [eq])

theorem all_scores (h : t∈times) : Time 4 t := by
  rw [times,List.mem_append] at h
  rcases h with h|h
  · exact short_attained h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨second,second_run⟩
  · exact ⟨drozd,record_run⟩

theorem Outcome.bounds (h : Outcome M t) : 3≤t ∧ t≤32779477 := by
  cases h with
  | small le occ =>
    have : t≠0 ∧ t≠1 ∧ t≠2 := by
      constructor
      · rintro rfl
        contradiction
      constructor <;> rintro rfl <;> contradiction
    omega
  | next eq | top eq => omega

theorem Outcome.needs_three (h : Outcome M t) (gt : 8<t) : Three M := by
  cases h with
  | small _ _ three => exact three gt
  | next _ iso => exact (iso.total second_total).three
  | top _ iso => exact (iso.total drozd_total).three

theorem Outcome.needs_four (h : Outcome M t) (gt : threeScore t≠true) : ∀ q, Active M q := by
  cases h with
  | small _ _ _ four => exact four gt
  | next _ iso => exact (iso.total second_total).active
  | top _ iso => exact (iso.total drozd_total).active

theorem Outcome.complete (h : Outcome M t) (gt : 169<t) : Total M := by
  cases h with
  | small _ _ _ _ total => exact total gt
  | next _ iso => exact iso.total second_total
  | top _ iso => exact iso.total drozd_total

theorem Outcome.champion (h : Outcome M 32779477) : Isomorphic M drozd := by
  cases h with
  | top _ iso => exact iso
  | small | next => omega

theorem Outcome.runner (h : Outcome M 66345) : Isomorphic M second := by
  cases h with
  | next _ iso => exact iso
  | small | top => omega

/-- Sharp limits with at most j working instructions, on four binary states. -/
def limit (j : Nat) :=
  if j<3 then 0 else if j<4 then 4 else if j<5 then 12 else if j<6 then 24
  else if j<7 then 41 else if j<8 then 169 else 32779477

theorem Outcome.needed (h : Outcome M t) : BlankFour.needed t≤size M := by
  cases h with
  | small _ _ _ _ _ slots => exact slots
  | next eq iso => rw [eq,iso.size_eq]; decide
  | top eq iso => rw [eq,iso.size_eq]; decide

theorem limit_bound (lo : needed t≤j) (hi : t≤32779477) : t≤limit j := by
  simp only [needed,Bool.cond_eq_ite,Nat.ble_eq] at lo
  unfold limit
  split <;> split at lo <;> (repeat' first | split at lo | split) <;> omega

theorem Outcome.instruction_bound (h : Outcome M t) (small : size M≤j) : t≤limit j :=
  limit_bound (Nat.le_trans h.needed small) h.bounds.2

theorem sharp (lo : 3≤j) (hi : j≤8) : ∃ M : Machine 4, CleansAt M (limit j) ∧ size M=j := by
  have : j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨table 0x4657,replay (table_fits _) (by decide +kernel),by decide⟩
  · exact ⟨table 0x35906c17,replay (table_fits _) (by decide +kernel),by decide⟩
  · exact ⟨table 0xf741f06c17,replay (table_fits _) (by decide +kernel),by decide⟩
  · exact ⟨table 0xe7ebd06417,replay (table_fits _) (by decide +kernel),by decide⟩
  · exact ⟨table 0xf5bb986817,missing_witness.1,by decide⟩
  · exact ⟨drozd,record_run,by decide⟩

end BusyBeaver.BlankFour
