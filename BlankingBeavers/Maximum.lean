import BlankingBeavers.Tape

/-!
Existence of the binary blanking maximum for every n ≥ 2. Enumerating
tables proves finiteness without determining which machines ever blank.
-/

namespace BusyBeaver

private def bits : List Bool := [false, true]

private theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> decide

private def instructions (n : Nat) : List (Option (Fin n × Bool × Bool)) :=
  none :: (List.finRange n).flatMap fun q =>
    bits.flatMap fun w => bits.map fun d => some (q, w, d)

private theorem mem_instructions {n : Nat} (a : Option (Fin n × Bool × Bool)) :
    a ∈ instructions n := by
  cases a with
  | none => exact List.Mem.head _
  | some t =>
    obtain ⟨q, w, d⟩ := t
    have hq : q ∈ List.finRange n := List.mem_ofFn.mpr ⟨q, rfl⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq,
      List.mem_flatMap.mpr ⟨w, mem_bits w, List.mem_map.mpr ⟨d, mem_bits d, rfl⟩⟩⟩)

private def rows (n : Nat) : List (Bool → Option (Fin n × Bool × Bool)) :=
  (instructions n).flatMap fun f =>
    (instructions n).map fun t b => if b then t else f

private theorem mem_rows {n : Nat} (r : Bool → Option (Fin n × Bool × Bool)) :
    r ∈ rows n := by
  apply List.mem_flatMap.mpr
  refine ⟨r false, mem_instructions _, List.mem_map.mpr ⟨r true, mem_instructions _, ?_⟩⟩
  funext b
  cases b <;> rfl

private def tables {α : Type} (values : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => values.flatMap fun a => (tables values k).map fun t => Fin.cases a t

private theorem mem_tables {α : Type} (values : List α) (all : ∀ a : α, a ∈ values)
    {k : Nat} (t : Fin k → α) : t ∈ tables values k := by
  induction k with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → α) = t := funext fun i => Fin.elim0 i
    simp [tables, eq]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨t 0, all _, List.mem_map.mpr ⟨fun i => t i.succ, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- All transition tables on exactly `n` working states and two tape symbols. -/
def allMachines (n : Nat) : List (Machine n) := tables (rows n) n

theorem mem_allMachines {n : Nat} (M : Machine n) : M ∈ allMachines n :=
  mem_tables (rows n) mem_rows M

namespace Blanking

def Time (n t : Nat) := ∃ M : Machine n, CleansAt M t

/-- A three-step blanker available at every state count from two on. -/
theorem baseline (hn : 2≤n) : Time n 3 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let M : Machine n := fun q x =>
    if q.val=0 then (if x then some (a,false,true) else some (b,true,true))
    else some (a,false,false)
  have path : Clean M a (.blank a) 3 :=
    .next (z:=⟨b,1,0⟩) (by simp [tick,M,a,b,View.blank,View.scan,View.move,push])
      (by simp [Clear])
      (.next (z:=⟨a,0,1⟩) (by simp [tick,M,a,b,View.scan,View.move,push]) (by simp [Clear])
        (.last (z:=⟨a,0,0⟩)
          (by simp [tick,M,a,View.scan,View.move,push]) ⟨rfl,rfl⟩ rfl))
  exact ⟨M,a,path.first (by decide)⟩

private theorem onList (hn : 2≤n) (L : List (Machine n)) :
    ∃ b, Time n b ∧ ∀ M ∈ L, ∀ t, CleansAt M t → t≤b := by
  classical
  induction L with
  | nil => exact ⟨_,baseline hn,by simp⟩
  | cons M L ih =>
    obtain ⟨b,good,bound⟩ := ih
    by_cases later : ∃ t, CleansAt M t ∧ b<t
    · obtain ⟨t,run,lt⟩ := later
      refine ⟨t,⟨M,run⟩,?_⟩
      intro P mem u r
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_of_eq (r.unique run)
      exact Nat.le_trans (bound P mem u r) (Nat.le_of_lt lt)
    refine ⟨b,good,?_⟩
    intro P mem u r
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_of_not_gt fun h => later ⟨u,r,h⟩
    exact bound P mem u r

theorem exists_max (hn : 2≤n) : ∃ b, Time n b ∧ ∀ t, Time n t → t≤b := by
  obtain ⟨b,h,u⟩ := onList hn (allMachines n)
  exact ⟨b,h,fun t a => by obtain ⟨M,r⟩ := a; exact u M (mem_allMachines M) t r⟩

noncomputable def BLB (n : Nat) (hn : 2≤n) := (exists_max hn).choose

theorem BLB_spec (hn : 2≤n) :
    Time n (BLB n hn) ∧ ∀ t, Time n t → t≤BLB n hn :=
  (exists_max hn).choose_spec

end Blanking
end BusyBeaver
