import BlankingBeavers.Seven.Table
import BlankingBeavers.Seven.Normal
import BlankingBeavers.Prefix

/-!
The raw seven-state machine reaches its sole positive blank in B.
Three steps later G reads a zero and begins an endless sweep with C.
In the normalized table the corresponding states are D, C and G.
-/
namespace BusyBeaver.Blanking.Seven
variable {v z e : V} {t u : Nat}

private theorem continue_run (h : prefixView machine v t=some z)
    (g : prefixView machine z u=some e) : prefixView machine v (t+u)=some e := by
  induction t generalizing v with
  | zero =>
    have a : v=z := by simpa [prefixView] using h
    rw [Nat.zero_add,a]
    exact g
  | succ t ih =>
    cases a : tick machine v with
    | none => simp [prefixView,a] at h
    | some b =>
      have p : prefixView machine b t=some z := by simpa [prefixView,a] using h
      simpa [Nat.succ_add,prefixView,a] using ih p

theorem endpoint : prefixView machine (.blank A) score=some (.blank B) :=
  full_run.endpoint

/-- G reads a zero at step t+3 and C reads zeros thereafter. -/
def sweep (n : Nat) := cfg (if n=0 then G else C) 0 (O (ones n (O (I 0))))

private theorem afterBlank (n : Nat) :
    prefixView machine (.blank B) (n+3)=some (sweep n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+3=n+3+1 by omega,prefix_snoc,ih]
    cases n <;> simp [tick,sweep,View.scan,View.move,cfg,O,I,ones,push_zero,C0,G0] <;> rfl

theorem post (n : Nat) :
    prefixView machine (.blank A) (score+(n+3))=some (sweep n) :=
  continue_run endpoint (afterBlank n)

private theorem mirror_run (h : prefixView machine v t=some z) :
    prefixView normalized (mirror v) t=some (mirror z) := by
  induction t generalizing v with
  | zero =>
    have a : v=z := by simpa [prefixView] using h
    rw [a]; rfl
  | succ t ih =>
    cases a : tick machine v with
    | none => simp [prefixView,a] at h
    | some b =>
      have p : prefixView machine b t=some z := by simpa [prefixView,a] using h
      simpa [prefixView,mirror_tick a] using ih p

private theorem mirror_start (h : prefixView machine (.blank A) t=some z) :
    prefixView normalized (.blank A) t=some (mirror z) := by
  have a := mirror_run h
  rwa [show mirror (.blank A)=.blank A from rfl] at a

theorem normalized_endpoint : prefixView normalized (.blank A) score=some (.blank D) :=
  normalized_run.endpoint

theorem normalized_post (n : Nat) :
    prefixView normalized (.blank A) (score+(n+3))=
      some (cfg (if n=0 then C else G) (ones n (O (I 0))) 0) := by
  have r : mirror (sweep n)=cfg (if n=0 then C else G) (ones n (O (I 0))) 0 := by
    cases n <;> simp [mirror,sweep,View.scan,cfg,O,push_zero] <;> decide
  rw [←r]
  exact mirror_start (post n)

private theorem uniquePositive (s : Nat)
    (early : FirstIn normalized D s)
    (last : prefixView normalized (.blank A) s=some (.blank D))
    (late : ∀ n, prefixView normalized (.blank A) (s+(n+3))=
      some (cfg (if n=0 then C else G) (ones n (O (I 0))) 0))
    (p : 0<t) : Returns normalized (.blank A) t ↔ t=s := by
  constructor
  · intro x
    by_cases small : t<s
    · exact (early.choose_spec.2.2 _ p small x).elim
    by_cases large : s<t
    · exfalso
      obtain ⟨z,e,c⟩ := (returns_iff (.blank A)).mp x
      have a : prefixView normalized (.blank A) (s+1)=some (cfg A 0 (O (I 0))) := by
        rw [prefix_snoc,last]
        rfl
      have b : prefixView normalized (.blank A) (s+2)=some (cfg B (I 0) (I 0)) := by
        rw [prefix_snoc,a]
        rfl
      have split : t=s+1 ∨ t=s+2 ∨ ∃ n, t=s+(n+3) := by
        by_cases w : s+2<t
        · exact .inr (.inr ⟨t-(s+3),by omega⟩)
        omega
      rcases split with rfl | rfl | ⟨n,rfl⟩
      · rw [a] at e
        cases e
        exact (show ¬Clear (cfg A 0 (O (I 0))) by sv_ink) c
      · rw [b] at e
        cases e
        exact (show ¬Clear (cfg B (I 0) (I 0)) by sv_ink) c
      · rw [late] at e
        cases e
        exact (show ¬Clear (cfg (if n=0 then C else G) (ones n (O (I 0))) 0) by sv_ink) c
    omega
  · rintro rfl
    exact (returns_iff (.blank A)).mpr ⟨_,last,rfl,rfl⟩

/-- On the ordinary tape, the first blank is the only positive blank. -/
theorem normalized_only (t : Nat) (p : 0<t) :
    Returns normalized (.blank A) t ↔ t=score :=
  uniquePositive _ first_D normalized_endpoint normalized_post p

theorem only (t : Nat) (p : 0<t) :
    Returns machine (.blank A) t ↔ t=score := by
  rw [returns_iff (.blank A)]
  constructor
  · rintro ⟨z,e,b⟩
    apply (normalized_only t p).mp
    exact (returns_iff (.blank A)).mpr ⟨_,mirror_start e,(mirror_clear z).mpr b⟩
  · intro h
    rw [h]
    exact ⟨_,endpoint,rfl,rfl⟩

private theorem drift {h : Int} {c : Config 7}
    (q : c.state = C) (head : c.head = h + 1)
    (word : ∀ x, c.tape x = decide (x = h-1)) (k : Nat) :
    ∃ d, execute normalized c k = some d ∧ d.state = (if k=0 then C else G) ∧ d.head = h+1+(k:Int) ∧
      ∀ x, d.tape x = decide (x=h-1 ∨ h<x ∧ x<d.head) := by
  induction k with
  | zero =>
    refine ⟨c,rfl,q,by simp [head],?_⟩
    intro x
    have impossible : ¬ (h<x ∧ x<c.head) := by omega
    simp [word,impossible]
  | succ k ih =>
    obtain ⟨d,run,ctrl,pos,ink⟩ := ih
    have bit : d.tape d.head = false := by
      rw [ink,decide_eq_false_iff_not]
      omega
    let e := d.advance (G,true,true)
    have one : step normalized d = some e := by
      rw [step,ctrl,bit]
      cases k <;> rfl
    refine ⟨e,?_,rfl,?_,?_⟩
    · rw [execute_add run 1,execute,one]
      rfl
    · change d.head+1 = h+1+(↑(k+1):Int)
      omega
    · intro x
      change (if x=d.head then true else d.tape x) =
        decide (x=h-1 ∨ h<x ∧ x<d.head+1)
      by_cases here : x=d.head
      · rw [if_pos here,eq_comm,decide_eq_true_eq]
        omega
      · rw [if_neg here,ink]
        have eq : (h<x ∧ x<d.head) ↔ (h<x ∧ x<d.head+1) := by omega
        simp only [eq]

private theorem moves {s : Nat} (run : FirstIn normalized D s) :
    ∃ f, execute normalized (.blank A) s=some f ∧ f.state=D ∧ Blank f ∧
      ∀ k : Nat, ∃ d, execute normalized (.blank A) (s+3+k) = some d ∧ d.state = (if k=0 then C else G) ∧
        d.head = f.head+1+(k:Int) ∧
        ∀ x, d.tape x = decide (x=f.head-1 ∨ f.head<x ∧ x<d.head) := by
  obtain ⟨_,_,⟨f,hit,q,empty⟩,_⟩ := run
  change execute normalized (.blank A) s=some f at hit
  let a := f.advance (A,true,false)
  let b := a.advance (B,true,true)
  let c := b.advance (C,false,true)
  have first : step normalized f = some a := by rw [step,q,empty]; rfl
  have next : step normalized a = some b := by
    have zero : a.tape a.head = false := by
      simp [a,Config.advance,empty (f.head-1),show f.head-1 ≠ f.head by omega]
    rw [step,zero]
    rfl
  have last : step normalized b = some c := by
    have one : b.tape b.head = true := by simp [a,b,Config.advance]
    rw [step,one]
    rfl
  have pre : execute normalized (.blank A) (s+3)=some c := by
    rw [execute_add hit 3]
    simp [execute,first,next,last]
  have word : ∀ x, c.tape x = decide (x=f.head-1) := by
    intro x
    by_cases h : x=f.head
    · subst x
      simp [a,b,c,Config.advance,show f.head ≠ f.head-1 by omega]
    · simp [a,b,c,Config.advance,empty x,h]
  refine ⟨f,hit,q,empty,?_⟩
  intro k
  rw [execute_add pre k]
  exact drift rfl (by simp [a,b,c,Config.advance]) word k

/-- Let h be the head coordinate on the unique positive blank. Three
steps later state C has a single mark at h−1. It then writes k consecutive
ones to the right of h, leaving h itself blank. -/
theorem normalized_tape :
    ∃ f, execute normalized (.blank A) score=some f ∧ f.state=D ∧ Blank f ∧
      ∀ k : Nat, ∃ d, execute normalized (.blank A) (score+3+k) = some d ∧ d.state = (if k=0 then C else G) ∧
        d.head = f.head+1+(k:Int) ∧
        ∀ x, d.tape x = decide (x=f.head-1 ∨ f.head<x ∧ x<d.head) :=
  moves first_D

end BusyBeaver.Blanking.Seven
