import BlankFour.Bounds

/-!
Every run lasting more than 169 steps uses all eight instructions.
We give an exact list up to symmetry, expand it to all 276 literal tables,
and prove that there are no duplicates in this expansion. The only score
in this region with two inequivalent programs is 709.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The remaining 21 canonical machines besides the two highest scorers. -/
def highCodes := longer.filter fun p => Nat.ble 170 p.1

theorem highCodes_ok :
    highCodes.all (fun p => full p.2 && testScore p.2 p.1)=true := by decide +kernel

def canonical : List (Nat × Machine 4) :=
  (32779477,drozd) :: (66345,second) :: highCodes.map (fun p => (p.1,table p.2))

/-- The literal scored tables, with no symmetry quotient. -/
def highTables : List (Nat × Machine 4) :=
  canonical.flatMap fun p => List.ofFn fun i => (p.1,label p.2 i)

theorem canonical_count : canonical.length=23 := by decide +kernel
theorem table_count : highTables.length=276 := by decide +kernel

variable {M N : Machine 4} {t m k : Nat}

theorem Fits.full_eq (fit : Fits M m k) (ok : full m=true) : M=table m := by
  apply fit.fixed
  intro q b
  have hit := full_slots ok q b
  exact ⟨hit,by simp [table,hit]⟩

theorem Outcome.canonical (out : Outcome M t) (hi : 169<t) :
    ∃ N, (t,N)∈BlankFour.canonical ∧ Isomorphic M N := by
  cases out with
  | small _ _ _ _ _ _ listed =>
    obtain ⟨m,N,k,mem,iso,fit⟩ := listed (by omega)
    have h : (t,m) ∈ highCodes :=
      List.mem_filter.mpr ⟨mem,Nat.ble_eq.mpr hi⟩
    have fullM : full m=true := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp highCodes_ok _ h)).1
    rw [fit.full_eq fullM] at iso
    exact ⟨table m,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨(t,m),h,rfl⟩)),iso⟩
  | top eq iso => subst t; exact ⟨_,List.Mem.head _,iso⟩
  | next eq iso => subst t; exact ⟨_,List.mem_cons_of_mem _ (List.Mem.head _),iso⟩

theorem canonical_ok (h : (t,N)∈canonical) : 169<t ∧ CleansAt N t := by
  simp only [BlankFour.canonical,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨⟨j,m⟩,mem,rfl,rfl⟩
  · exact ⟨by decide,record_run⟩
  · exact ⟨by decide,second_run⟩
  · exact ⟨Nat.ble_eq.mp (List.mem_filter.mp mem).2,
      replay (table_fits m) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp highCodes_ok _ mem)).2⟩

theorem Outcome.high (out : Outcome M t) (hi : 169<t) : (t,M)∈highTables := by
  obtain ⟨N,mem,iso⟩ := out.canonical hi
  obtain ⟨r,rfl⟩ := (labels _ _).mp iso.symm
  exact List.mem_flatMap.mpr ⟨(t,N),mem,List.mem_ofFn.mpr ⟨r,rfl⟩⟩

theorem high_ok (h : (t,M)∈highTables) : 169<t ∧ CleansAt M t := by
  obtain ⟨⟨u,N⟩,mem,w⟩ := List.mem_flatMap.mp h
  obtain ⟨r,e⟩ := List.mem_ofFn.mp w
  change (u,label N r)=(t,M) at e
  cases e
  have iso := (labels N (label N r)).mpr ⟨r,rfl⟩
  exact ⟨(canonical_ok mem).1,iso.transfers (canonical_ok mem).2⟩

def digit (M : Machine 4) (q : State) (b : Bool) :=
  match M q b with
  | none => 0
  | some (p,w,d) => 16+pack p w d

def fingerprint (M : Machine 4) : Nat :=
  let row := fun q => digit M q false*32 + digit M q true
  ((row 0*1024 + row 1)*1024 + row 2)*1024 + row 3

theorem unique_of_image {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun mem => h.1 (List.mem_map.mpr ⟨a,mem,rfl⟩),ih h.2⟩

theorem different_tables : (highTables.map Prod.snd).Nodup :=
  unique_of_image fingerprint _ (by decide +kernel)



def multiplicity (t : Nat) := (highTables.map Prod.fst).count t

theorem frequencies : canonical.all
    (fun p => multiplicity p.1 == (if p.1=709 then 24 else 12))=true := by decide +kernel

theorem Outcome.multiplicity (out : Outcome M t) (gt : 169<t) :
    BlankFour.multiplicity t=if t=709 then 24 else 12 := by
  obtain ⟨N,h,_⟩ := out.canonical gt
  exact eq_of_beq (List.all_eq_true.mp frequencies _ h)

theorem distinct_scores :
    ((canonical.filter fun p => !(p.1==709)).map Prod.fst).Nodup := by decide +kernel

theorem image_injective {α β : Type} (f : α → β) (xs : List α) {a b : α}
    (h : (xs.map f).Nodup) (l : a∈xs) (r : b∈xs) (eq : f a=f b) : a=b := by
  induction xs with
  | nil => cases l
  | cons c xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp l with rfl|lt <;> rcases List.mem_cons.mp r with rfl|rt
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨b,rt,eq.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨a,lt,eq⟩)).elim
    · exact ih h.2 lt rt

theorem Outcome.unique_orbit (a : Outcome M t) (b : Outcome N t) (gt : 169<t) (ne : t≠709) :
    Isomorphic M N := by
  obtain ⟨A,inA,i⟩ := a.canonical gt
  obtain ⟨B,inB,j⟩ := b.canonical gt
  have eq : (t,A)=(t,B) := image_injective _ _ distinct_scores
    (List.mem_filter.mpr ⟨inA,by simp [ne]⟩)
    (List.mem_filter.mpr ⟨inB,by simp [ne]⟩) rfl
  cases eq
  exact i.trans j.symm

def tie1 := table 0xf5bb3cd6d7
def tie2 := table 0xf6a39d67b7

theorem tie : CleansAt tie1 709 ∧ CleansAt tie2 709 ∧ ¬Isomorphic tie1 tie2 := by
  refine ⟨replay (table_fits _) (by decide +kernel),replay (table_fits _) (by decide +kernel),?_⟩
  intro iso
  obtain ⟨i,eq⟩ := (labels _ _).mp iso
  have different : ∀ i, fingerprint tie2 ≠ fingerprint (label tie1 i) := by decide +kernel
  exact different i (congrArg fingerprint eq)

theorem Outcome.choices709 (out : Outcome M 709) : Isomorphic M tie1 ∨ Isomorphic M tie2 := by
  obtain ⟨N,h,iso⟩ := out.canonical (by decide)
  simp only [BlankFour.canonical,List.mem_cons,List.mem_map,Prod.mk.injEq] at h
  rcases h with h|h|⟨⟨t,m⟩,mem,eq,same⟩
  · omega
  · omega
  change t=709 at eq
  subst t
  have only : (highCodes.filter fun p => p.1==709) =
      [(709,0xf6a39d67b7),(709,0xf5bb3cd6d7)] := by decide +kernel
  have key : (709,m) ∈ highCodes.filter (fun p => p.1==709) := List.mem_filter.mpr ⟨mem,rfl⟩
  rw [only] at key
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,true_and] at key
  subst N
  rcases key with rfl|rfl
  · exact .inr iso
  · exact .inl iso

end BusyBeaver.BlankFour
