import BlankingBeavers.Tape

/-!
Prefix execution on bit stacks is sound for the two-way infinite tape.
The endpoint maps back to absolute coordinates by `prefix_sound`.
-/
namespace BusyBeaver.Blanking

def prefixView (M : Machine n) (v : View n) : Nat → Option (View n)
  | 0 => some v
  | t+1 => (tick M v).bind fun z => prefixView M z t

variable {M : Machine n} {v z : View n} {c : Config n} {q : Fin n} {t : Nat}

theorem prefix_snoc (M : Machine n) (v : View n) (t : Nat) :
    prefixView M v (t+1) = (prefixView M v t).bind (tick M) := by
  induction t generalizing v with
  | zero => cases e : tick M v <;> simp [prefixView,e]
  | succ t ih =>
    cases e : tick M v with
    | none => simp [prefixView,e]
    | some z => simpa [prefixView,e] using ih z

theorem Clean.endpoint (run : Clean M q v t) : prefixView M v t = some (.blank q) := by
  induction run with
  | @last v z step blank state =>
    have h : z = .blank q := by
      obtain ⟨l,r⟩ := blank
      cases z
      simp_all [View.blank]
    simp [prefixView,step,h]
  | next step _ _ ih => simpa [prefixView,step] using ih

theorem prefix_sound (run : prefixView M v t = some z) (r : Represents v c) :
    ∃ d, execute M c t = some d ∧ Represents z d := by
  induction t generalizing v c with
  | zero =>
    have h : v=z := Option.some.inj run
    exact ⟨c,rfl,h ▸ r⟩
  | succ t ih =>
    cases e : tick M v with
    | none => simp [prefixView,e] at run
    | some b =>
      obtain ⟨d,step,rep⟩ := real_step e r
      obtain ⟨f,hit,there⟩ := ih (v:=b) (by simpa [prefixView,e] using run) rep
      exact ⟨f,by simpa [execute,step] using hit,there⟩

theorem returns_iff (r : Represents v c) :
    Returns M c t ↔ ∃ z, prefixView M v t = some z ∧ Clear z := by
  constructor
  · rintro ⟨d,run,empty⟩
    induction t generalizing v c with
    | zero =>
      have h : c=d := Option.some.inj run
      exact ⟨v,rfl,(repr_clear r).mpr (h.symm ▸ empty)⟩
    | succ t ih =>
      cases a : M v.state v.scan with
      | none => simp [execute,step,r.state,r.scan,a] at run
      | some b =>
        have tail : execute M (c.advance b) t = some d := by
          simpa [execute,step,r.state,r.scan,a] using run
        obtain ⟨z,h,blank⟩ := ih (r.move b) tail
        exact ⟨z,by simpa [prefixView,tick,a] using h,blank⟩
  · rintro ⟨z,run,empty⟩
    obtain ⟨d,hit,rep⟩ := prefix_sound run r
    exact ⟨d,hit,(repr_clear rep).mp empty⟩

end BusyBeaver.Blanking
