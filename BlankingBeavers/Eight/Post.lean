import BlankingBeavers.Eight.Again

/-!
The normalized larger eight-state table returns first in state B and
then in D, after which the head sweeps right without bound. The delay
between the two blanks is exactly one less than the six-state time.
-/
namespace BusyBeaver.Blanking.Eight

private theorem add_prefix {M : Machine 8} {v z : V} {t : Nat}
    (h : prefixView M v t=some z) (u : Nat) :
    prefixView M v (t+u)=prefixView M z u := by
  induction t generalizing v with
  | zero =>
    have a : v=z := by simpa [prefixView] using h
    rw [Nat.zero_add,a]
  | succ t ih =>
    cases a : tick M v with
    | none => simp [prefixView,a] at h
    | some b =>
      have p : prefixView M b t=some z := by simpa [prefixView,a] using h
      simpa [Nat.succ_add,prefixView,a] using ih p

theorem normalized_endpoint :
    prefixView normalized (.blank A) score=some (.blank B) :=
  strongActions.start endpoint

theorem normalized_again :
    Clean normalized D (.blank B) ((elapsed base)+1) :=
  strongActions.clean againClean

theorem normalized_second :
    prefixView normalized (.blank B) ((elapsed base)+1)=some (.blank D) :=
  strongActions.path againEnd

def swept (n : Nat) := cfg (if n=0 then E else F) (ones n (O (I 0))) 0

private theorem afterBoth (n : Nat) :
    prefixView normalized (.blank D) (n+3)=some (swept n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+3=n+3+1 by omega,prefix_snoc,ih]
    have e : normalized E false=some (F,true,true) := by decide
    have f : normalized F false=some (F,true,true) := by decide
    cases n <;> simp [tick,swept,View.scan,View.move,cfg,O,I,ones,push_zero,e,f]

theorem delay_exact : (elapsed base)+1=sixClock base-1 := by
  have r (d s : Nat) (h : d+2=s) : d+1=s-1 := by omega
  exact r _ _ delay_eq

theorem normalized_second_endpoint :
    prefixView normalized (.blank A) (score+(sixClock base-1))=some (.blank D) := by
  rw [add_prefix normalized_endpoint,←delay_exact]
  exact normalized_second

theorem normalized_post (n : Nat) :
    prefixView normalized (.blank A) (score+(sixClock base-1)+(n+3))=some (swept n) := by
  rw [add_prefix normalized_second_endpoint]
  exact afterBoth n

private def Return (M : Machine 8) (v : V) (k : Nat) : Prop :=
  ∃ z, prefixView M v k=some z ∧ Clear z

private theorem no_earlier {a b : Fin 8} {t : Nat}
    (h : Clean normalized b (.blank a) t) (i : Nat) (p : 0<i) (lt : i<t) :
    ¬ Return normalized (.blank a) i := by
  intro hit
  exact (h.sound (.blank a)).2 i p lt ((returns_iff (.blank a)).mpr hit)

private theorem uniquePositive (s t : Nat)
    (early : Clean normalized D (.blank B) s)
    (last : prefixView normalized (.blank B) s=some (.blank D))
    (late : ∀ n, prefixView normalized (.blank B) (s+(n+3))=
      some (cfg (if n=0 then E else F) (ones n (O (I 0))) 0))
    (p : 0<t) : Return normalized (.blank B) t ↔ t=s := by
  have ok : Return normalized (.blank B) s := ⟨_,last,rfl,rfl⟩
  have no := no_earlier early
  constructor
  · intro x
    by_cases small : t<s
    · exact (no _ p small x).elim
    by_cases large : s<t
    · exfalso
      obtain ⟨z,e,c⟩ := x
      have a : prefixView normalized (.blank B) (s+1)=some (cfg A 0 (O (I 0))) := by
        rw [prefix_snoc,last]
        rfl
      have b : prefixView normalized (.blank B) (s+2)=some (cfg B (I 0) (I 0)) := by
        rw [prefix_snoc,a]
        rfl
      have split : t=s+1 ∨ t=s+2 ∨ ∃ n, t=s+(n+3) := by
        by_cases w : s+2<t
        · exact .inr (.inr ⟨t-(s+3),by omega⟩)
        omega
      rcases split with rfl | rfl | ⟨n,rfl⟩
      · rw [a] at e
        cases e
        exact (show ¬Clear (cfg A 0 (O (I 0))) by e_ink) c
      · rw [b] at e
        cases e
        exact (show ¬Clear (cfg B (I 0) (I 0)) by e_ink) c
      · rw [late] at e
        cases e
        exact (show ¬Clear (cfg (if n=0 then E else F) (ones n (O (I 0))) 0) by e_ink) c
    omega
  · rintro rfl
    exact ok

private theorem tailOnly (i : Nat) (p : 0<i) :
    Return normalized (.blank B) i ↔ i=(elapsed base)+1 := by
  apply uniquePositive _ _ normalized_again normalized_second _ p
  intro n
  rw [add_prefix normalized_second]
  exact afterBoth n

private theorem twoBlanks (s r t : Nat)
    (head : Clean normalized B (.blank A) s)
    (atEnd : prefixView normalized (.blank A) s=some (.blank B))
    (rest : ∀ i, 0<i → (Return normalized (.blank B) i ↔ i=r)) (p : 0<t) :
    Return normalized (.blank A) t ↔ t=s ∨ t=s+r := by
  have hit : Return normalized (.blank A) s := ⟨_,atEnd,rfl,rfl⟩
  have shorter := no_earlier head
  by_cases less : t<s
  · exact iff_of_false (shorter t p less) (by omega)
  by_cases equal : t=s
  · exact iff_of_true (equal.symm ▸ hit) (.inl equal)
  obtain ⟨i,he⟩ := Nat.exists_eq_add_of_le (by omega : s≤t)
  subst t
  have e := rest i (by omega)
  unfold Return at *
  rw [add_prefix atEnd,e]
  omega

theorem normalized_only (t : Nat) (p : 0<t) :
    Returns normalized (.blank A) t ↔ t=score ∨ t=score+(sixClock base-1) := by
  rw [returns_iff (.blank A),←delay_exact]
  exact twoBlanks _ _ _ normalized_run normalized_endpoint tailOnly p

private theorem interval {b x y : Nat} (hb : b=84)
    (lo : tenTower (b+1)<x) (hi : x<tenTower (b+2)) (eq : x=y) :
    tenTower 85<y ∧ y<tenTower 86 := by
  subst b
  subst y
  exact ⟨lo,hi⟩

theorem delay_size :
    tenTower 85<sixClock base-1 ∧ sixClock base-1<tenTower 86 :=
  interval base_eq delay_lower delay_upper delay_exact

private theorem drift {h : Int} {c : Config 8}
    (q : c.state = E) (head : c.head = h + 1)
    (word : ∀ x, c.tape x = decide (x = h-1)) (k : Nat) :
    ∃ d, execute normalized c k = some d ∧ d.state = (if k=0 then E else F) ∧ d.head = h+1+(k:Int) ∧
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
    let e := d.advance (F,true,true)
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

private theorem moves {s : Nat} (run : prefixView normalized (.blank A) s = some (.blank D)) :
    ∃ f, execute normalized (.blank A) s=some f ∧ f.state=D ∧ Blank f ∧
      ∀ k : Nat, ∃ d, execute normalized (.blank A) (s+3+k) = some d ∧ d.state = (if k=0 then E else F) ∧
        d.head = f.head+1+(k:Int) ∧
        ∀ x, d.tape x = decide (x=f.head-1 ∨ f.head<x ∧ x<d.head) := by
  obtain ⟨f,hit,repr⟩ := prefix_sound run (Represents.blank A)
  have q : f.state=D := repr.state
  have empty : Blank f := (repr_clear repr).mp ⟨rfl,rfl⟩
  let a := f.advance (A,true,false)
  let b := a.advance (B,true,true)
  let c := b.advance (E,false,true)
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

/-- Let h be the head coordinate at the second positive blank. Three
steps later state E has a single mark at h−1. It then writes k consecutive
ones to the right of h, leaving h itself blank. -/
theorem normalized_tape :
    ∃ f, execute normalized (.blank A) (score+(sixClock base-1))=some f ∧ f.state=D ∧ Blank f ∧
      ∀ k : Nat, ∃ d, execute normalized (.blank A) ((score+(sixClock base-1))+3+k) = some d ∧ d.state = (if k=0 then E else F) ∧
        d.head = f.head+1+(k:Int) ∧
        ∀ x, d.tape x = decide (x=f.head-1 ∨ f.head<x ∧ x<d.head) :=
  moves normalized_second_endpoint

end BusyBeaver.Blanking.Eight
