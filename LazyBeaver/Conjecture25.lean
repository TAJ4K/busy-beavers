import Std

/-!
# The Lazy Beaver counterexample to Aaronson's Conjecture 25

Lean 4.19.0 · `lean LazyBeaver/Conjecture25.lean`
The main statement and proof are in the last section.

1. Finite counting
2. Machines, the first gap and the one-step family
3. How often every state occurs in a target list
4. Encoding a runtime together with a state renaming
5. An explicit threshold
6. The disproof and a worked example
-/

/-!
# Finite counting with Lean's standard library

`Size α n` gives a numbering without repetitions. The main rule is
`Size.le` — an injective map from one numbered type to another
bounds their sizes.
-/

namespace LazyBeaver

def Size (α : Type) (n : Nat) :=
  ∃ f : Fin n → α, (∀ i j, f i = f j → i = j) ∧ ∀ a, ∃ i, f i = a

namespace Size
variable {α β : Type} {m n : Nat}

theorem empty (h : ∀ _a : α, False) : Size α 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun a => (h a).elim⟩

theorem singleton (a : α) (h : ∀ b, a = b) : Size α 1 :=
  ⟨fun _ => a, fun i j _ => Fin.ext (by omega), fun b => ⟨0, h b⟩⟩

theorem map (h : Size α n) (g : α → β) (inj : ∀ a b, g a = g b → a = b)
    (surj : ∀ b, ∃ a, g a = b) : Size β n := by
  obtain ⟨f, hf, onto⟩ := h
  refine ⟨fun i => g (f i), fun i j eq => hf i j (inj _ _ eq), ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := surj b
  obtain ⟨i, rfl⟩ := onto a
  exact ⟨i, rfl⟩

theorem sum (h : Size α m) (g : Size β n) : Size (α ⊕ β) (m + n) := by
  obtain ⟨f, hf, onto⟩ := h
  obtain ⟨d, hd, onto'⟩ := g
  let e := Fin.addCases (motive := fun _ : Fin (m + n) => α ⊕ β)
    (fun i => .inl (f i)) (fun i => .inr (d i))
  refine ⟨e, ?_, ?_⟩
  · intro i j eq
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [e, Fin.addCases_left, Fin.addCases_right, Sum.inl.injEq, Sum.inr.injEq] at eq
    · rw [hf _ _ eq]
    · contradiction
    · contradiction
    · rw [hd _ _ eq]
  · rintro (a | b)
    · obtain ⟨i, rfl⟩ := onto a
      exact ⟨Fin.castAdd n i, by simp [e]⟩
    · obtain ⟨i, rfl⟩ := onto' b
      exact ⟨Fin.natAdd m i, by simp [e]⟩

private theorem times (h : Size α m) (pos : 0 < n) : Size (Fin n × α) (m * n) := by
  obtain ⟨f, hf, onto⟩ := h
  let a (i : Fin (m * n)) : Fin n := ⟨i.val % n, Nat.mod_lt _ pos⟩
  let b (i : Fin (m * n)) : Fin m :=
    ⟨i.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n m]; exact i.isLt)⟩
  refine ⟨fun i => (a i, f (b i)), ?_, ?_⟩
  · intro i j eq
    obtain ⟨s, t⟩ := Prod.mk.inj eq
    have rem : i.val % n = j.val % n := congrArg Fin.val s
    have div : i.val / n = j.val / n := congrArg Fin.val (hf _ _ t)
    apply Fin.ext
    rw [←Nat.div_add_mod i.val n, div, rem, Nat.div_add_mod]
  · rintro ⟨x, y⟩
    obtain ⟨j, rfl⟩ := onto y
    have good : n * j.val + x.val < m * n := by
      have low := Nat.mul_le_mul_left n j.isLt
      rw [Nat.mul_succ, Nat.mul_comm n m] at low
      omega
    refine ⟨⟨_, good⟩, Prod.ext (Fin.ext ?_) (congrArg f (Fin.ext ?_))⟩
    · simp [a, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
    · simp [b, Nat.mul_add_div pos, Nat.div_eq_of_lt x.isLt]

private theorem grid_size (m n : Nat) : Size (Fin m × Fin n) (m * n) := by
  by_cases pos : 0 < m
  · rw [Nat.mul_comm]
    exact Size.times ⟨id, fun _ _ h => h, fun i => ⟨i, rfl⟩⟩ pos
  rw [show m = 0 by omega, Nat.zero_mul]
  exact Size.empty fun p => Fin.elim0 p.1

theorem fin (n : Nat) : Size (Fin n) n :=
  ⟨id, fun _ _ h => h, fun i => ⟨i, rfl⟩⟩

theorem prod (h : Size α n) (p : Size β m) : Size (α × β) (n * m) := by
  obtain ⟨f, fi, fs⟩ := h
  obtain ⟨g, gi, gs⟩ := p
  apply (grid_size n m).map (fun u => (f u.1, g u.2))
  · intro i j e
    exact Prod.ext (fi _ _ (congrArg Prod.fst e)) (gi _ _ (congrArg Prod.snd e))
  intro y
  obtain ⟨i, h⟩ := fs y.1
  obtain ⟨j, e⟩ := gs y.2
  exact ⟨(i, j), Prod.ext h e⟩

theorem bool : Size Bool 2 := by
  refine ⟨fun i => decide (i.val = 1), ?_, ?_⟩
  · intro i j e
    simp only [decide_eq_decide] at e
    apply Fin.ext
    omega
  · intro x
    cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem finArrow {J : Type} {m : Nat} (n : Nat) (s : Size J m) :
    Size (Fin n → J) (m ^ n) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero]
    exact Size.singleton (fun i => Fin.elim0 i) (fun _ => funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Nat.pow_succ]
    apply (prod ih s).map (fun t => Fin.cases t.2 t.1)
    · intro a b eq
      apply Prod.ext
      · funext i
        simpa using congrFun eq (Fin.succ i)
      · simpa using congrFun eq 0
    · intro f
      refine ⟨(fun i => f i.succ, f 0), ?_⟩
      funext i
      cases i using Fin.cases <;> simp

/-- Transport a choice of values on `Fin m` to any domain of size `m`. -/
theorem arrow (ha : Size α m) (hb : Size β n) : Size (α → β) (n ^ m) := by
  obtain ⟨f, inj, onto⟩ := ha
  let g (x : α) := (onto x).choose
  have fg (x : α) : f (g x) = x := (onto x).choose_spec
  have gf (i : Fin m) : g (f i) = i := inj _ _ (fg _)
  apply (finArrow m hb).map (fun u x => u (g x))
  · intro u v eq
    funext i
    simpa only [gf] using congrFun eq (f i)
  · exact fun v => ⟨fun i => v (f i), funext fun x => congrArg v (fg x)⟩

theorem option (ha : Size α m) : Size (Option α) (m + 1) := by
  apply (ha.sum (singleton () (by intro x; cases x; rfl))).map
    (fun x => Sum.elim some (fun _ => none) x)
  · intro x y h
    cases x <;> cases y <;> simp_all
  · rintro (_ | a)
    · exact ⟨.inr (), rfl⟩
    · exact ⟨.inl a, rfl⟩

/- Finite pigeonhole principle. Swap the first image with zero and
   remove zero from both the domain and the range. -/
private def swap (x i : Fin (n + 1)) : Fin (n + 1) :=
  if i = 0 then x else if i = x then 0 else i

private theorem invol (x i : Fin (n + 1)) : swap x (swap x i) = i := by
  by_cases e : i = 0
  · by_cases h : x = 0 <;> simp [swap, e, h]
  · by_cases h : i = x
    · subst i
      simp [swap, e]
    · simp [swap, e, h]

private theorem swap_cancel (x i j : Fin (n + 1)) (h : swap x i = swap x j) : i = j :=
  (invol x i).symm.trans ((congrArg (swap x) h).trans (invol x j))

private theorem fin_bound (f : Fin m → Fin n) (h : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl _
    | succ m => exact Fin.elim0 (f 0)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have miss (i : Fin m) : swap (f 0) (f i.succ) ≠ 0 := by
        intro eq
        have t : swap (f 0) (f 0) = 0 := by by_cases e : f 0 = 0 <;> simp [swap, e]
        exact Fin.succ_ne_zero i (h _ _ (swap_cancel _ _ _ (eq.trans t.symm)))
      let g (i : Fin m) : Fin n := ⟨(swap (f 0) (f i.succ)).val - 1, by
        have := miss i
        omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j eq
      have val : (swap (f 0) (f i.succ)).val - 1 = (swap (f 0) (f j.succ)).val - 1 :=
        congrArg Fin.val eq
      apply Fin.succ_inj.mp
      apply h
      apply swap_cancel (f 0)
      have hi : (swap (f 0) (f i.succ)).val ≠ 0 := fun h => miss i (Fin.ext h)
      have hj : (swap (f 0) (f j.succ)).val ≠ 0 := fun h => miss j (Fin.ext h)
      apply Fin.ext
      omega

theorem le (ha : Size α m) (hb : Size β n) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : m ≤ n := by
  obtain ⟨a, distinct, _⟩ := ha
  obtain ⟨b, _, onto⟩ := hb
  apply fin_bound (fun i => (onto (f (a i))).choose)
  intro i j eq
  exact distinct i j (inj _ _ ((onto _).choose_spec.symm.trans
    ((congrArg b eq).trans (onto _).choose_spec)))

theorem unique (ha : Size α m) (hb : Size α n) : m = n :=
  Nat.le_antisymm (ha.le hb id (fun _ _ h => h)) (hb.le ha id (fun _ _ h => h))

/-- Extend a list of distinct elements until it covers the source.
The injection into β prevents this from taking more than n steps. -/
theorem ofInjection (hb : Size β n) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : ∃ m, Size α m := by
  classical
  have extend (fuel k : Nat) (more : n < k + fuel) (a : Fin k → α)
      (distinct : ∀ i j, a i = a j → i = j) : ∃ m, Size α m := by
    induction fuel generalizing k with
    | zero =>
      have bound := (fin k).le hb (fun i => f (a i)) (fun i j e => distinct i j (inj _ _ e))
      omega
    | succ fuel ih =>
      by_cases full : ∀ x, ∃ i, a i = x
      · exact ⟨k, a, distinct, full⟩
      obtain ⟨x, missing⟩ := Classical.not_forall.mp full
      apply ih (k + 1) (by omega) (Fin.cases x a)
      intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,
        Fin.cases_succ, Fin.succ_inj] at *
      · exact (missing ⟨_, e.symm⟩).elim
      · exact (missing ⟨_, e⟩).elim
      · exact distinct _ _ e
  exact extend (n + 1) 0 (by omega) Fin.elim0 (fun i => Fin.elim0 i)

theorem subtype (ha : Size α n) (P : α → Prop) : ∃ m, Size {x // P x} m :=
  ha.ofInjection Subtype.val (fun _ _ => Subtype.ext)

/-- Split a finite set according to whether a property holds. -/
theorem partition (ha : Size α n) (P : α → Prop) :
    ∃ s t, Size {x // P x} s ∧ Size {x // ¬P x} t ∧ s + t = n := by
  classical
  obtain ⟨s, hs⟩ := ha.subtype P
  obtain ⟨t, ht⟩ := ha.subtype (fun x => ¬P x)
  refine ⟨s, t, hs, ht, Size.unique ((hs.sum ht).map (Sum.elim Subtype.val Subtype.val) ?_ ?_) ha⟩
  · rintro (⟨x, px⟩ | ⟨x, px⟩) (⟨y, py⟩ | ⟨y, py⟩) eq <;>
      change x = y at eq <;> subst y <;> first | rfl | contradiction
  · intro x
    by_cases h : P x
    · exact ⟨.inl ⟨x, h⟩, rfl⟩
    · exact ⟨.inr ⟨x, h⟩, rfl⟩

end Size
end LazyBeaver

/-!
# The two quantities compared by Conjecture 25

A machine is a complete instruction table. Time is observed only on the
blank tape. Equivalence, however, compares every entry of the table.
See Scott Aaronson, *The Busy Beaver Frontier*, §§1, 5.7 and 5.9.
-/

namespace LazyBeaver
noncomputable section
open Classical
variable {n t u : Nat}

abbrev Slot (n : Nat) := Fin n × Bool
abbrev Action (n : Nat) := Fin n × Bool × Bool  -- next state, bit to write, move right?
abbrev Machine (n : Nat) := Slot n → Option (Action n)  -- none means halt

theorem slots (n : Nat) : Size (Slot n) (2 * n) := by
  rw [Nat.mul_comm]
  exact (Size.fin n).prod Size.bool

theorem actions (n : Nat) : Size (Action n) (4 * n) := by
  rw [Nat.mul_comm]
  exact (Size.fin n).prod (Size.bool.prod Size.bool)

theorem machines (n : Nat) : Size (Machine n) ((4 * n + 1) ^ (2 * n)) :=
  (slots n).arrow (actions n).option

structure Config (n : Nat) where
  state : Fin n
  head : Int
  tape : Int → Bool

def Config.blank (q : Fin n) : Config n :=
  ⟨q, 0, fun _ => false⟩

def Config.advance (c : Config n) (a : Action n) : Config n :=
  { state := a.1
    head := if a.2.2 then c.head + 1 else c.head - 1
    tape := fun i => if i = c.head then a.2.1 else c.tape i }

def Config.slot (c : Config n) : Slot n := (c.state, c.tape c.head)

/-- The final halt counts as one step. -/
inductive Stops (M : Machine n) : Config n → Nat → Prop where
  | halt {c : Config n} (h : M c.slot = none) : Stops M c 1
  | next {c : Config n} {a t} (h : M c.slot = some a) (run : Stops M (c.advance a) t) :
      Stops M c (t + 1)

theorem Stops.unique (h₁ : Stops M c t) (h₂ : Stops M c u) : t = u := by
  induction h₁ generalizing u with
  | halt h =>
    cases h₂ with
    | halt => rfl
    | next h' _ => simp [h] at h'
  | next h _ ih =>
    cases h₂ with
    | halt h' => simp [h] at h'
    | next h' run =>
      rw [h] at h'
      cases h'
      exact congrArg (· + 1) (ih run)

def HaltsAt (M : Machine n) (t : Nat) : Prop :=
  ∃ h : 0 < n, Stops M (Config.blank ⟨0, h⟩) t

theorem HaltsAt.unique (h₁ : HaltsAt M t) (h₂ : HaltsAt M u) : t = u := by
  obtain ⟨_, r₁⟩ := h₁
  obtain ⟨_, r₂⟩ := h₂
  exact r₁.unique r₂

private theorem least {P : Nat → Prop} (yes : P n) : ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, lt, p⟩ := h
      exact ih _ lt p
    exact ⟨n, yes, fun i p => Nat.le_of_not_gt fun lt => h ⟨i, lt, p⟩⟩

/-! ## Runtimes and the first gap -/

def Realized (n t : Nat) : Prop := ∃ M : Machine n, HaltsAt M t
abbrev Runtime (n : Nat) := {t : Nat // Realized n t}

private theorem runtime_finite (n : Nat) : ∃ r, Size (Runtime n) r := by
  apply (machines n).ofInjection (fun t => t.property.choose)
  intro t u eq
  have run := t.property.choose_spec
  rw [eq] at run
  exact Subtype.ext (run.unique u.property.choose_spec)

/-- The number of distinct finite halting times, written |R(n)| in the paper. -/
def count (n : Nat) := (runtime_finite n).choose

theorem runtimes (n : Nat) : Size (Runtime n) (count n) := (runtime_finite n).choose_spec

def Missing (n t : Nat) := 0 < t ∧ ¬Realized n t

private theorem gap_exists (n : Nat) : ∃ t, Missing n t ∧ t ≤ count n + 1 := by
  apply byContradiction
  intro no
  have hit (i : Fin (count n + 1)) : Realized n (i.val + 1) :=
    byContradiction fun h => no ⟨_, ⟨Nat.succ_pos _, h⟩, i.isLt⟩
  have tooMany := (Size.fin (count n + 1)).le (runtimes n)
    (fun i => ⟨i.val + 1, hit i⟩) (fun i j e => Fin.ext (Nat.succ.inj (congrArg Subtype.val e)))
  omega

/-- The least positive number of steps that no n-state machine takes. -/
def LB (n : Nat) := (least (gap_exists n).choose_spec.1).choose

theorem LB_spec (n : Nat) :
    0 < LB n ∧ ¬Realized n (LB n) ∧ ∀ t, 0 < t → t < LB n → Realized n t := by
  obtain ⟨missing, first⟩ := (least (gap_exists n).choose_spec.1).choose_spec
  exact ⟨missing.1, missing.2, fun t ht lt => byContradiction fun no =>
    Nat.not_le_of_gt lt (first t ⟨ht, no⟩)⟩

theorem first_gap (n : Nat) : LB n ≤ count n + 1 :=
  Nat.le_trans ((least (gap_exists n).choose_spec.1).choose_spec.2 _
    (gap_exists n).choose_spec.1) (gap_exists n).choose_spec.2

/-! ## Whole-table equivalence and the counterexample family -/

structure Perm (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  gf : ∀ i, g (f i) = i
  fg : ∀ i, f (g i) = i

variable {A B T : Machine n}

def relabel (f : Fin n → Fin n) (flip : Bool) (a : Action n) : Action n :=
  (f a.1, a.2.1, Bool.xor a.2.2 flip)

/-- Rename states, keeping the start fixed, and optionally mirror the entire tape. -/
def Similar (A B : Machine n) : Prop :=
  ∃ (p : Perm n) (flip : Bool),
    (∀ h : 0 < n, p.f ⟨0, h⟩ = ⟨0, h⟩) ∧
    ∀ i b, B (p.f i, b) = (A (i, b)).map (relabel p.f flip)

theorem Similar.refl (A : Machine n) : Similar A A := by
  refine ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, false, fun _ => rfl, fun i b => ?_⟩
  change A (i, b) = (A (i, b)).map (relabel id false)
  cases A (i, b) with
  | none => rfl
  | some a => simp [relabel]

theorem Similar.symm (h : Similar A B) : Similar B A := by
  obtain ⟨p, u, z, g⟩ := h
  refine ⟨⟨p.g, p.f, p.fg, p.gf⟩, u, fun h => ?_, fun i b => ?_⟩
  · exact (congrArg p.g (z h).symm).trans (p.gf _)
  have a := g (p.g i) b
  rw [p.fg] at a
  change A (p.g i, b) = (B (i, b)).map (relabel p.g u)
  rw [a]
  cases A (p.g i, b) with
  | none => rfl
  | some a => cases u <;> simp [relabel, p.gf]

theorem Similar.trans (h : Similar A B) (k : Similar B T) : Similar A T := by
  obtain ⟨p, u, z, g⟩ := h
  obtain ⟨q, v, y, f⟩ := k
  let r : Perm n := ⟨fun i => q.f (p.f i), fun i => p.g (q.g i),
    fun i => by simp only [q.gf, p.gf], fun i => by simp only [p.fg, q.fg]⟩
  refine ⟨r, Bool.xor u v, fun h => by simp only [r, z h, y h], fun i b => ?_⟩
  change T (q.f (p.f i), b) = (A (i, b)).map (relabel r.f _)
  rw [f, g]
  cases A (i, b) with
  | none => rfl
  | some a => cases u <;> cases v <;> simp [relabel, r]

theorem equivalence (n : Nat) : Equivalence (@Similar n) :=
  ⟨Similar.refl, fun h => h.symm, fun h k => h.trans k⟩

def Covers (P : Machine n → Prop) (k : Nat) :=
  ∃ list : Fin k → Machine n, ∀ A, P A → ∃ i, Similar A (list i)

private theorem full (P : Machine n → Prop) : Covers P ((4 * n + 1) ^ (2 * n)) := by
  obtain ⟨list, _, onto⟩ := machines n
  refine ⟨list, fun A _ => ?_⟩
  obtain ⟨i, rfl⟩ := onto A
  exact ⟨i, .refl _⟩

/-- One representative suffices for each class that meets P. -/
def classes (P : Machine n → Prop) := (least (full P)).choose

theorem classes_spec (P : Machine n → Prop) :
    Covers P (classes P) ∧ ∀ k, Covers P k → classes P ≤ k :=
  (least (full P)).choose_spec

def D (n : Nat) := classes (fun _ : Machine n => True)

/-- The only halt is the very first instruction on a blank tape. -/
def Immediate (M : Machine n) : Prop :=
  HaltsAt M 1 ∧ ∀ i b, M (i, b) = none ↔ i.val = 0 ∧ b = false

def D₁ (n : Nat) := classes (@Immediate n)

theorem subset (n : Nat) : D₁ n ≤ D n := by
  obtain ⟨list, covers⟩ := (classes_spec (fun _ : Machine n => True)).1
  exact (classes_spec (@Immediate n)).2 _ ⟨list, fun A _ => covers A trivial⟩

/-- Fill all entries with working instructions, then overwrite the start on zero. -/
def stop (T : Slot n → Action n) : Machine n := fun s =>
  if s.1.val = 0 ∧ s.2 = false then none else some (T s)

theorem one_step (hn : 0 < n) (T : Slot n → Action n) : Immediate (stop T) := by
  refine ⟨⟨hn, .halt rfl⟩, ?_⟩
  intro i b
  simp [stop]

theorem has_time (hn : 0 < n) : 0 < count n := by
  obtain ⟨_, _, onto⟩ := runtimes n
  obtain ⟨i, _⟩ := onto ⟨1, fun _ => none, hn, .halt rfl⟩
  exact Nat.zero_lt_of_lt i.isLt

/-- The two tables in the worked example differ only on A reading one. -/
def exampleTable (write : Bool) : Machine 2 :=
  stop (fun s => if s.1 = 0 then (1, write, true) else (0, false, true))

theorem example_pair :
    Immediate (exampleTable false) ∧ Immediate (exampleTable true) ∧
    ¬Similar (exampleTable false) (exampleTable true) := by
  refine ⟨one_step (by decide) _, one_step (by decide) _, ?_⟩
  rintro ⟨p, flip, fix, entry⟩
  have fixed : p.f 0 = 0 := fix (by decide)
  have same := entry 0 true
  simp [fixed, exampleTable, stop, relabel] at same

end
end LazyBeaver

/-!
# How many lists of 2n targets contain every state?

Requiring one more state to occur leaves at most 15/16 of the lists.
The swap below is reversible even when a state occurs many times.
-/

namespace LazyBeaver

/-- A target list indexed by I that contains each of the first k states. -/
def Hits (I : Type) (n k : Nat) :=
  {f : I → Fin n // ∀ q : Fin n, q.val < k → ∃ i, f i = q}

namespace Hits
variable {I : Type} {n a b : Nat}

/-- Among lists that already cover the first k states, missing state k
is at least as common as among unrestricted lists. -/
private theorem swap_bound (slots : Size I (2 * n)) (q : Fin n)
    (all : Size (Hits I n q.val) a)
    (miss : Size {f : Hits I n q.val // ¬∃ i, f.val i = q} b) :
    a * (n - 1) ^ (2 * n) ≤ b * n ^ (2 * n) := by
  obtain ⟨s, t, hs, ht, sum⟩ := (Size.fin n).partition (· = q)
  have one : s = 1 := hs.unique (Size.singleton ⟨q, rfl⟩ (fun x => Subtype.ext x.property.symm))
  rw [show n - 1 = t by omega]
  let Pair := Hits I n q.val × (I → {j : Fin n // j ≠ q})
  -- Swap entries exactly where the first list contains q.
  let left (p : Pair) (i : I) := if p.1.val i = q then (p.2 i).val else p.1.val i
  let right (p : Pair) (i : I) := if p.1.val i = q then q else (p.2 i).val
  have keep (p : Pair) (j : Fin n) (lt : j.val < q.val) : ∃ i, left p i = j := by
    obtain ⟨i, hi⟩ := p.1.property j lt
    exact ⟨i, by simp [left, hi, show j ≠ q by omega]⟩
  have skips (p : Pair) : ¬∃ i, left p i = q := by
    rintro ⟨i, eq⟩
    unfold left at eq
    split at eq
    · exact (p.2 i).property eq
    · contradiction
  apply (all.prod (slots.arrow ht)).le (miss.prod (slots.arrow (Size.fin n)))
    (fun p => (⟨⟨left p, keep p⟩, skips p⟩, right p))
  intro u v eq
  obtain ⟨l, r⟩ := Prod.mk.inj eq
  have recover (i : I) : u.1.val i = v.1.val i ∧ u.2 i = v.2 i := by
    have hl : left u i = left v i := congrFun (congrArg Subtype.val (congrArg Subtype.val l)) i
    have hr : right u i = right v i := congrFun r i
    by_cases x : u.1.val i = q <;> by_cases y : v.1.val i = q <;>
      simp only [left, right, x, y, ↓reduceIte] at hl hr
    · exact ⟨x.trans y.symm, Subtype.ext hl⟩
    · exact ((v.2 i).property hr.symm).elim
    · exact ((u.2 i).property hr).elim
    · exact ⟨hl, Subtype.ext hr⟩
  exact Prod.ext (Subtype.ext (funext fun i => (recover i).1)) (funext fun i => (recover i).2)

/-- Bernoulli's inequality with denominators cleared. -/
private theorem bernoulli (x r : Nat) : x ^ r * (x + r) ≤ (x + 1) ^ r * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = x ^ r * ((x + r) * x + x) := by
        rw [Nat.add_succ, Nat.mul_assoc, Nat.mul_succ, Nat.mul_comm x (x + r)]
      _ ≤ x ^ r * ((x + r) * x + (x + r)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      _ = x ^ r * (x + r) * (x + 1) := by rw [← Nat.mul_succ, Nat.mul_assoc]
      _ ≤ _ := by rw [Nat.mul_right_comm _ (x + 1) x]; exact Nat.mul_le_mul_right _ ih

/-- (1 - 1/n)^n is at least its value 1/4 at n = 2. -/
private theorem miss_one (hn : 2 ≤ n) : n ^ n ≤ 4 * (n - 1) ^ n := by
  induction hn with
  | refl => decide
  | @step n hn ih =>
    change 2 ≤ n at hn
    let x := (n - 1) * (n + 1)
    have square : x + 1 = n * n := by
      unfold x
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_succ]
      have := Nat.mul_le_mul_right n hn
      omega
    have inc : (n + 1) ^ (n + 1) * (n - 1) ^ n ≤ n ^ (n + 1) * n ^ n := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < x from Nat.mul_pos (by omega) (by omega))
      calc
        _ = x ^ n * ((n + 1) * x) := by unfold x; rw [Nat.mul_pow, Nat.pow_succ]; ac_rfl
        _ ≤ x ^ n * ((x + n) * n) := by
          apply Nat.mul_le_mul_left
          rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm n x]
          omega
        _ = x ^ n * (x + n) * n := by rw [Nat.mul_assoc]
        _ ≤ (x + 1) ^ n * x * n := Nat.mul_le_mul_right _ (bernoulli x n)
        _ = _ := by rw [square, Nat.mul_pow, Nat.pow_succ]; ac_rfl
    change (n + 1) ^ (n + 1) ≤ 4 * n ^ (n + 1)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) (by omega : 0 < n - 1))
    exact Nat.le_trans inc (by
      rw [Nat.mul_comm 4, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ih)

private theorem step (hn : 2 ≤ n) (slots : Size I (2 * n)) (q : Fin n)
    (all : Size (Hits I n q.val) a) :
    ∃ s, Size (Hits I n (q.val + 1)) s ∧ 16 * s ≤ 15 * a := by
  obtain ⟨s, t, hs, ht, sum⟩ := all.partition (fun f => ∃ i, f.val i = q)
  have keep (u : Hits I n q.val) (hit : ∃ i, u.val i = q)
      (j : Fin n) (lt : j.val < q.val + 1) : ∃ i, u.val i = j := by
    by_cases e : j = q
    · exact e ▸ hit
    exact u.property _ (by omega)
  refine ⟨s, hs.map (fun u => ⟨u.val.val, keep u.val u.property⟩) ?_ ?_, ?_⟩
  · intro u v e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : Hits I n (q.val + 1) => f.val) e
  · exact fun f => ⟨⟨⟨f.val, fun j lt => f.property j (by omega)⟩, f.property q (by omega)⟩, rfl⟩
  have avoid : n ^ (2 * n) ≤ 16 * (n - 1) ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_mul]
    simpa only [Nat.mul_pow, show 4 ^ 2 = 16 by rfl] using Nat.pow_le_pow_left (miss_one hn) 2
  have lower : a ≤ 16 * t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2 * n) (by omega : 0 < n))
    calc
      _ ≤ a * (16 * (n - 1) ^ (2 * n)) := Nat.mul_le_mul_left _ avoid
      _ = 16 * (a * (n - 1) ^ (2 * n)) := by ac_rfl
      _ ≤ 16 * (t * n ^ (2 * n)) := Nat.mul_le_mul_left _ (swap_bound slots q all ht)
      _ = _ := by ac_rfl
  omega

/-- Bound the number of lists that hit all n states, using only integers. -/
theorem bound (hn : 2 ≤ n) (slots : Size I (2 * n)) :
    ∃ y, Size (Hits I n n) y ∧ 16 ^ n * y ≤ 15 ^ n * n ^ (2 * n) := by
  suffices ∀ k ≤ n, ∃ y, Size (Hits I n k) y ∧ 16 ^ k * y ≤ 15 ^ k * n ^ (2 * n)
    from this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    refine ⟨_, (slots.arrow (Size.fin n)).map (fun f => ⟨f, by intro j lt; omega⟩)
      (fun _ _ e => congrArg Subtype.val e) (fun u => ⟨u.val, rfl⟩), Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨a, all, prev⟩ := ih (by omega)
    obtain ⟨s, hs, next⟩ := step hn slots ⟨k, hk⟩ all
    refine ⟨s, hs, ?_⟩
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm _ 15, Nat.mul_assoc 15]
    exact Nat.le_trans (Nat.mul_le_mul_left _ next) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 15 prev)

end Hits
end LazyBeaver

/-!
# Counting pairs of a runtime and a table

The one-step table supplies a state permutation. We store that permutation
inside a description of the runtime. This avoids estimating factorials or
assuming that the symmetry classes all have the same size.
-/

namespace LazyBeaver
noncomputable section
open Classical
variable {n t : Nat} {M : Machine n} {s q u : Fin n} {b : Bool}

abbrev Table (n : Nat) := Slot n → Action n
abbrev Renaming (n : Nat) := {p : Perm n // ∀ h : 0 < n, p.f ⟨0, h⟩ = ⟨0, h⟩}

/-! ## A runtime description with every state present as a target -/

/-- A path can follow either column of a row, regardless of the actual tape. -/
private inductive Reach (M : Machine n) (s : Fin n) : Fin n → Prop where
  | start : Reach M s s
  | next {q r b w d} : Reach M s q → M (q, b) = some (r, w, d) → Reach M s r

private def act (p : Perm n) (a : Action n) : Action n := (p.f a.1, a.2)

/-- A reachable halt gets a dummy arrow to the start. Each unreachable
row points to itself on zero and to its old name on one. -/
private def fill (M : Machine n) (s : Fin n) (p : Perm n) : Table n :=
  fun (i, bit) =>
    if Reach M s (p.g i) then ((M (p.g i, bit)).map (act p)).getD (s, false, false)
    else if bit then (p.g i, false, false) else (i, false, false)

private theorem lookup (p : Perm n) (r : Reach M s q) (b : Bool) :
    fill M s p (p.f q, b) = ((M (q, b)).map (act p)).getD (s, false, false) := by
  simp only [fill, p.gf, if_pos r]

private def Covered (T : Table n) := ∀ j, ∃ i, (T i).1 = j

private theorem covered (p : Perm n) (fix : p.f s = s)
    (last : Reach M s u) (halt : M (u, b) = none) : Covered (fill M s p) := by
  have seen (q : Fin n) (r : Reach M s q) : ∃ i, (fill M s p i).1 = p.f q := by
    cases r with
    | start => exact ⟨(p.f u, b), by simp [lookup p last, halt, fix]⟩
    | @next a q c w d h e => exact ⟨(p.f a, c), by simp [lookup p h, e, act]⟩
  intro j
  by_cases hit : Reach M s (p.g j)
  · simpa only [p.fg] using seen _ hit
  · exact ⟨(j, false), by simp [fill, hit]⟩

private def replay (T : Table n) (mark : Slot n) : Machine n :=
  fun i => if i = mark then none else some (T i)

private def move (p : Perm n) (c : Config n) : Config n := {c with state := p.f c.state}

/-- Mark the slot used at the end. Induction on the run shows that every
earlier step is preserved, including the tape contents and head position. -/
private theorem replay_run (run : Stops M c t) (r : Reach M s c.state) :
    ∃ q b, Reach M s q ∧ M (q, b) = none ∧ ∀ p : Perm n,
      Stops (replay (fill M s p) (p.f q, b)) (move p c) t := by
  induction run with
  | @halt c h =>
    exact ⟨c.state, c.tape c.head, r, h, fun p => .halt (by simp [replay, Config.slot, move])⟩
  | @next c a t step _ ih =>
    obtain ⟨q, w, d⟩ := a
    obtain ⟨u, b, hit, halt, tail⟩ := ih (.next r step)
    refine ⟨u, b, hit, halt, fun p => .next (a := act p (q, w, d)) ?_ (tail p)⟩
    have diff : (p.f c.state, c.tape c.head) ≠ (p.f u, b) := by
      intro eq
      have same : c.slot = (u, b) := by
        simpa only [Config.slot, p.gf] using congrArg (fun i => (p.g i.1, i.2)) eq
      rw [same, halt] at step
      contradiction
    unfold Config.slot at step
    simp [replay, Config.slot, move, diff, lookup p r, step]

/-- For a fixed witness, the completed table determines the renaming. -/
private theorem recover (p v : Perm n) (pa : p.f s = s) (va : v.f s = s)
    (eq : fill M s p = fill M s v) : p.f = v.f := by
  -- Along any path from the start, equality propagates to the next state.
  have seen (q : Fin n) (r : Reach M s q) : p.f q = v.f q := by
    induction r with
    | start => exact pa.trans va.symm
    | @next a q b w d h e ih =>
      have same := congrFun eq (p.f a, b)
      rw [lookup p h, ih, lookup v h, e] at same
      exact congrArg Prod.fst same
  funext i
  by_cases hit : Reach M s i
  · exact seen _ hit
  -- The remaining rows carry their old name in the one column.
  · have other : ¬Reach M s (v.g (p.f i)) := by
      intro h
      have same := seen _ h
      rw [v.fg] at same
      have back := congrArg p.g same
      simp only [p.gf] at back
      exact hit (back ▸ h)
    have same := congrFun eq (p.f i, true)
    have old : i = v.g (p.f i) := by
      simpa [fill, p.gf, hit, other] using congrArg Prod.fst same
    exact (v.fg _).symm.trans (congrArg v.f old.symm)

private abbrev Code (n : Nat) := {T : Table n // Covered T} × Slot n

private theorem codes (t : Runtime n) :
    ∃ encode : Renaming n → Code n,
      (∀ p, HaltsAt (replay (encode p).1.val (encode p).2) t.val) ∧
      ∀ p v, encode p = encode v → p.val.f = v.val.f := by
  obtain ⟨M, hn, run⟩ := t.property
  let start : Fin n := ⟨0, hn⟩
  obtain ⟨q, b, hit, halt, play⟩ := replay_run run (.start (s := start))
  refine ⟨fun p => (⟨fill M start p.val, covered p.val (p.property hn) hit halt⟩,
    (p.val.f q, b)), ?_, ?_⟩
  · intro p
    have same : move p.val (.blank start) = Config.blank start := by
      simp [move, Config.blank, start, p.property hn]
    have good := play p.val
    rw [same] at good
    exact ⟨hn, good⟩
  · intro p v e
    exact recover p.val v.val (p.property hn) (v.property hn)
      (congrArg (fun a : Code n => a.1.val) e)

/-! ## Pack a pair without storing a separate permutation -/

private theorem same_action (p : Perm n) (flip : Bool) {x y : Option (Action n)}
    (h : x.map (relabel p.f flip) = y.map (relabel p.f flip)) : x = y := by
  have back (z : Option (Action n)) :
      (z.map (relabel p.f flip)).map (relabel p.g flip) = z := by
    cases z with
    | none => rfl
    | some a => cases flip <;> simp [relabel, p.gf]
  exact (back x).symm.trans ((congrArg (Option.map (relabel p.g flip)) h).trans (back y))

/-- Record the class, reflection, erased instruction and runtime description.
If two records agree, replay yields the same time. Recovery then gives
the same renaming, so every entry of the original tables agrees. -/
private theorem pack (hn : 0 < n) :
    ∃ f : Runtime n × Table n → Fin (D₁ n) × Bool × Action n × Code n,
      ∀ x y, f x = f y → x = y := by
  obtain ⟨list, covers⟩ := (classes_spec (@Immediate n)).1
  have pick (T : Table n) := covers (stop T) (one_step hn T)
  let index (T : Table n) := (pick T).choose
  have sim (T : Table n) : Similar (stop T) (list (index T)) := (pick T).choose_spec
  let p (T : Table n) : Renaming n := ⟨(sim T).choose, (sim T).choose_spec.choose_spec.1⟩
  let flip (T : Table n) := (sim T).choose_spec.choose
  have read (T : Table n) (i b) :
      list (index T) ((p T).val.f i, b) = (stop T (i, b)).map (relabel (p T).val.f (flip T)) :=
    (sim T).choose_spec.choose_spec.2 i b
  let first : Slot n := (⟨0, hn⟩, false)
  let encode (t : Runtime n) := (codes t).choose
  refine ⟨fun (t, T) => (index T, flip T, T first, encode t (p T)), ?_⟩
  rintro ⟨t, T⟩ ⟨u, U⟩ eq
  obtain ⟨sameIndex, rest⟩ := Prod.mk.inj eq
  obtain ⟨sameFlip, rest⟩ := Prod.mk.inj rest
  obtain ⟨erased, sameCode⟩ := Prod.mk.inj rest
  have sameTime : t = u := by
    have run : HaltsAt (replay (encode t (p T)).1.val (encode t (p T)).2) t.val :=
      (codes t).choose_spec.1 (p T)
    rw [sameCode] at run
    exact Subtype.ext (run.unique ((codes u).choose_spec.1 (p U)))
  subst u
  have samePerm := (codes t).choose_spec.2 (p T) (p U) sameCode
  refine Prod.ext rfl ?_
  change T = U
  funext ⟨i, b⟩
  by_cases e : i.val = 0 ∧ b = false
  · rw [show (i, b) = first from Prod.ext (Fin.ext e.1) e.2]
    exact erased
  have h := read T i b
  rw [sameIndex, samePerm, sameFlip] at h
  have equal := same_action (p U).val (flip U) (h.symm.trans (read U i b))
  simpa [stop, e] using equal

/-- Cancel the four choices of write and move at each slot.
The remaining overhead is 2 reflections × 4n erased actions × 2n marks. -/
theorem pair_bound (hn : 0 < n) (hy : Size (Hits (Slot n) n n) y) :
    count n * n ^ (2 * n) ≤ 16 * n ^ 2 * D₁ n * y := by
  obtain ⟨f, inj⟩ := pack hn
  let split (c : Code n) : Hits (Slot n) n n × (Slot n → Bool × Bool) × Slot n :=
    (⟨fun i => (c.1.val i).1, fun j _ => c.1.property j⟩, (fun i => (c.1.val i).2), c.2)
  have distinct (c d : Code n) (e : split c = split d) : c = d := by
    obtain ⟨targets, rest⟩ := Prod.mk.inj e
    obtain ⟨bits, mark⟩ := Prod.mk.inj rest
    refine Prod.ext (Subtype.ext (funext fun i => Prod.ext ?_ (congrFun bits i))) mark
    exact congrFun (congrArg (fun h : Hits (Slot n) n n => h.val) targets) i
  have labels := (slots n).arrow (Size.bool.prod Size.bool)
  have output := (Size.fin (D₁ n)).prod (Size.bool.prod
    ((actions n).prod (hy.prod (labels.prod (slots n)))))
  have bound := ((runtimes n).prod ((slots n).arrow (actions n))).le output
    (fun x => ((f x).1, (f x).2.1, (f x).2.2.1, split (f x).2.2.2)) (by
      intro x z e
      obtain ⟨i, e⟩ := Prod.mk.inj e
      obtain ⟨b, e⟩ := Prod.mk.inj e
      obtain ⟨a, c⟩ := Prod.mk.inj e
      exact inj _ _ (Prod.ext i (Prod.ext b (Prod.ext a (distinct _ _ c)))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2 * n) (by decide : 0 < 4))
  calc
    _ = count n * (4 * n) ^ (2 * n) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := bound
    _ = _ := by rw [Nat.pow_two n, show 16 = 2 * 4 * 2 by rfl, show 2 * 2 = 4 by rfl]; ac_rfl

end
end LazyBeaver

/-!
# An explicit threshold for exponential growth

Each block of eleven factors of 16/15 more than doubles the product.
We reserve d + 2 groups of blocks for the powers of n and one group
for the coefficient 32c. All inequalities use natural numbers.
-/

namespace LazyBeaver
variable {m n : Nat}

private theorem square_bound (hm : 7 ≤ m) : 2 * m ^ 2 < 2 ^ m := by
  induction hm with
  | refl => decide
  | @step m hm ih =>
    change 7 ≤ m at hm
    have lower := Nat.mul_le_mul_right m hm
    rw [Nat.pow_two] at ih
    rw [Nat.pow_two, Nat.succ_mul m, Nat.mul_succ m, Nat.pow_succ 2 m]
    omega

/-- A sufficient number of states for a proposed coefficient and degree. -/
def cutoff (c d : Nat) : Nat :=
  let L := 11 * (d + 3)
  L * max L (32 * c)

theorem cutoff_large (c d : Nat) : 2 ≤ cutoff c d := by
  unfold cutoff
  dsimp
  exact Nat.le_trans (by omega : 2 ≤ 11 * (d + 3)) (Nat.le_mul_of_pos_right _ (by omega))

theorem growth (c d : Nat) (hn : cutoff c d ≤ n) :
    32 * c * n ^ (d + 2) * 15 ^ n < 16 ^ n := by
  let L := 11 * (d + 3)
  let m := n / L
  have pos : 0 < L := by unfold L; omega
  have big : max L (32 * c) ≤ m := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact hn
  have amt : 7 ≤ m := by unfold L at big; omega
  have square := square_bound amt
  have poly : 32 * c * n ^ (d + 2) < (2 ^ m) ^ (d + 3) := by
    have coeff : 32 * c < 2 ^ m := by
      have := Nat.le_pow (a := m) (b := 2) (by decide)
      omega
    have small : n ≤ 2 ^ m := by
      have upper : n < (m + 1) * L := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
      have bound := Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega) (show L ≤ m by omega)
      rw [Nat.mul_assoc, ← Nat.pow_two] at bound
      omega
    rw [Nat.pow_succ (2 ^ m) (d + 2), Nat.mul_comm _ (2 ^ m)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _))
      (Nat.mul_lt_mul_of_pos_right coeff (Nat.pow_pos (Nat.pow_pos (by decide))))
  have blocks : (2 ^ m) ^ (d + 3) * 15 ^ (m * L) ≤ 16 ^ (m * L) := by
    have double : 2 * 15 ^ 11 ≤ 16 ^ 11 := by decide
    have h := Nat.pow_le_pow_left double (m * (d + 3))
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_mul 2,
      show 11 * (m * (d + 3)) = m * L by unfold L; ac_rfl] at h
    exact h
  have used : m * L ≤ n := Nat.div_mul_le_self _ _
  have extra := Nat.pow_le_pow_left (by decide : 15 ≤ 16) (n - m * L)
  have full := Nat.mul_le_mul blocks extra
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le used] at full
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right poly (Nat.pow_pos (by decide))) full

end LazyBeaver

/-!
# A counterexample to Scott Aaronson's Conjecture 25

*The Busy Beaver Frontier*, §5.9, https://www.scottaaronson.com/papers/bb.pdf#page=21

LB is the first missing positive runtime. D counts whole machine tables
up to state renaming and reflection. D₁ counts just the classes with a
single halt in the very first slot. Every one of them takes one step.
-/

namespace LazyBeaver
variable {n : Nat}

/-- Allow a constant factor and arbitrarily many initial exceptions. -/
def Conjecture25 : Prop :=
  ∃ c d N : Nat, ∀ n ≥ N, D n ≤ c * n ^ d * LB n

/-- Even the one-step family outnumbers all distinct runtimes by an
exponential factor, up to a factor of 16 n². -/
theorem spectrum_gap (hn : 2 ≤ n) :
    16 ^ n * count n ≤ 16 * n ^ 2 * D₁ n * 15 ^ n := by
  obtain ⟨y, size, rare⟩ := Hits.bound hn (slots n)
  have pairs := pair_bound (by omega : 0 < n) size
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2 * n) (by omega : 0 < n))
  calc
    _ = 16 ^ n * (count n * n ^ (2 * n)) := by ac_rfl
    _ ≤ 16 ^ n * (16 * n ^ 2 * D₁ n * y) := Nat.mul_le_mul_left _ pairs
    _ = 16 * n ^ 2 * D₁ n * (16 ^ n * y) := by ac_rfl
    _ ≤ 16 * n ^ 2 * D₁ n * (15 ^ n * n ^ (2 * n)) := Nat.mul_le_mul_left _ rare
    _ = _ := by ac_rfl

/-- For every proposed polynomial, all n from an explicit cutoff work. -/
theorem counterexample (c d : Nat) (hn : cutoff c d ≤ n) :
    c * n ^ d * LB n < D₁ n := by
  have two := Nat.le_trans (cutoff_large c d) hn
  have positive := has_time (by omega : 0 < n)
  have gap : LB n ≤ 2 * count n := by have := first_gap n; omega
  have enough : 0 < D₁ n := by
    have h := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) positive) (spectrum_gap two)
    exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  apply Nat.lt_of_mul_lt_mul_left (a := 16 ^ n)
  calc
    _ ≤ 16 ^ n * (c * n ^ d * (2 * count n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gap)
    _ = 2 * c * n ^ d * (16 ^ n * count n) := by ac_rfl
    _ ≤ 2 * c * n ^ d * (16 * n ^ 2 * D₁ n * 15 ^ n) :=
      Nat.mul_le_mul_left _ (spectrum_gap two)
    _ = 32 * c * n ^ (d + 2) * 15 ^ n * D₁ n := by
      rw [Nat.pow_add, show 32 = 2 * 16 by rfl]; ac_rfl
    _ < 16 ^ n * D₁ n := Nat.mul_lt_mul_of_pos_right (growth c d hn) enough

theorem not_conjecture25 : ¬Conjecture25 := by
  rintro ⟨c, d, N, proposed⟩
  let n := max N (cutoff c d)
  have opposite := Nat.lt_of_lt_of_le (counterexample c d (n := n) (Nat.le_max_right _ _)) (subset n)
  exact Nat.not_le_of_gt opposite (proposed n (Nat.le_max_left _ _))

/-- A worked instance. This is a sufficient threshold, with no claim of optimality. -/
theorem linear_example (hn : 1936 ≤ n) : n * LB n < D n := by
  have h := counterexample 1 1 (n := n) hn
  simpa using Nat.lt_of_lt_of_le h (subset n)

end LazyBeaver

#print axioms LazyBeaver.not_conjecture25
