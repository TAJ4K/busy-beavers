import BlankFour.Elite
import BlankFour.Post

/-!
The same transition table can be started in two different states. We
bound the smaller of those two first-return times. If both exceed 77,
they must be 84 and 32,779,477 on the record program.

The argument is asymmetric. Name the longer-running initial state A.
For a score from 78 to 2,566 the canonical prefix fixes all but at most
one instruction. Check each completion only up to that first score,
which bounds the shorter run by assumption. The two remaining large
tables are handled separately.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M N : Machine 4} {v : View 4} {q : State} {t u i j m k : Nat}

theorem Isomorphic.other (iso : Isomorphic M N) (nz : q≠0) (h : Clean M (.blank q) u) :
    ∃ p : State, p≠0 ∧ Clean N (.blank p) u := by
  obtain ⟨f,g,e,fix,gf,_,key⟩ := iso
  have diff : f q≠0 := by
    intro eq
    have same := congrArg g (eq.trans fix.symm)
    exact nz (by simpa only [gf] using same)
  refine ⟨f q,diff,?_⟩
  change Clean N (mapView f (.blank q)) u
  cases e with
  | false =>
    apply h.embed
    intro s b p w d hit
    rw [key,hit]
    rfl
  | true =>
    have reflected : Clean (reflect M) (.blank q) u := by
      simpa [flip,View.blank,View.scan,Merging.push] using flip_run h
    apply reflected.embed
    intro s b p w d hit
    rw [key]
    cases a : M s b with
    | none => simp [reflect,a] at hit
    | some y =>
      have e : turn y=(p,w,d) := by simpa [reflect,a] using hit
      change some (f (turn y).1,(turn y).2)=_
      rw [e]

namespace Starts

def bounded (M : Machine 4) (v : View 4) (passed : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    match tick M v with
    | none => true
    | some z =>
      bif z.left==0 && z.right==0 then Nat.ble (passed+1) 77
      else bounded M z (passed+1) n

theorem bounded_sound (run : Clean M v u) (le : u≤i) (ok : bounded M v j i=true) :
    j+u≤77 := by
  induction run generalizing i j with
  | last step blank =>
    cases i with
    | zero => omega
    | succ i => simpa [bounded,step,blank.1,blank.2,Nat.ble_eq] using ok
  | @next v z t step dirty _ ih =>
    cases i with
    | zero => omega
    | succ i =>
      have ne : (z.left==0 && z.right==0)=false := by simpa [Clear] using dirty
      simp only [bounded,step,ne,cond_false] at ok
      have bound := ih (by omega) ok
      omega

def others (M : Machine 4) (t : Nat) :=
  bounded M (.blank 1) 0 t && bounded M (.blank 2) 0 t && bounded M (.blank 3) 0 t

theorem cases3 (nz : q≠0) : q=1 ∨ q=2 ∨ q=3 :=
  (show ∀ q : State, q≠0 → q=1 ∨ q=2 ∨ q=3 by decide) q nz

theorem others_ok (ok : others M t=true) (nz : q≠0) (run : Clean M (.blank q) u)
    (le : u≤t) : u≤77 := by
  simp only [others,Bool.and_eq_true] at ok
  have yes : bounded M (.blank q) 0 t=true := by
    rcases cases3 nz with rfl|rfl|rfl
    · exact ok.1.1
    · exact ok.1.2
    · exact ok.2
  simpa using bounded_sound run le yes

def extend (m : Nat) (a : Action) : Machine 4 := fun q b =>
  let c := slot m q.val b.toNat
  some (if 16≤c then decode c else a)

def oneHole (m : Nat) := decide (∀ (p q : State) (b c : Bool),
  slot m p.val b.toNat<16 → slot m q.val c.toNat<16 → p=q ∧ b=c)

theorem completion (fit : Fits M m k) (ok : oneHole m=true) :
    ∃ a : Action, Embeds M (extend m a) id := by
  unfold oneHole at ok
  have unique := of_decide_eq_true ok
  by_cases used : ∃ (q : State) (b : Bool) (a : Action), slot m q.val b.toNat<16 ∧ M q b=some a
  · obtain ⟨q,b,a,lo,hit⟩ := used
    refine ⟨a,?_⟩
    intro s c p w d act
    by_cases hi : 16≤slot m s.val c.toNat
    · have eq := Option.some.inj ((fit s c hi).2.2.symm.trans act)
      simp only [extend,id,if_pos hi,eq]
    · obtain ⟨rfl,rfl⟩ := unique q s b c lo (by omega)
      have eq := Option.some.inj (hit.symm.trans act)
      simp only [extend,id,if_neg hi,eq]
  · refine ⟨(0,false,false),?_⟩
    intro s c p w d act
    have hi : 16≤slot m s.val c.toNat :=
      Nat.le_of_not_gt fun lo => used ⟨s,c,(p,w,d),lo,act⟩
    have eq := Option.some.inj ((fit s c hi).2.2.symm.trans act)
    simp only [extend,id,if_pos hi,eq]

def check (m t : Nat) :=
  bif full m then others (table m) t
  else oneHole m && decide (∀ (p : State) (w d : Bool), others (extend m (p,w,d)) t=true)

theorem check_ok (fit : Fits M m k) (ok : check m t=true)
    (nz : q≠0) (run : Clean M (.blank q) u) (le : u≤t) : u≤77 := by
  cases f : full m with
  | true =>
    have eq := fit.full_eq f
    subst M
    exact others_ok (by simpa [check,f] using ok) nz run le
  | false =>
    simp only [check,f,cond_false,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨p,w,d⟩,emb⟩ := completion fit ok.1
    exact others_ok (ok.2 p w d) nz (run.embed emb) le

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem certified :
    longer.all (fun p => Nat.ble p.1 77 || check p.2 p.1)=true := by decide +kernel

theorem listed (h : Listed M t) (nz : q≠0) (run : Clean M (.blank q) u) (le : u≤t) :
    u≤77 := by
  obtain ⟨m,N,k,mem,iso,fit⟩ := h
  obtain ⟨p,nz',run'⟩ := iso.other nz run
  have test : (Nat.ble t 77 || check m t)=true := List.all_eq_true.mp certified _ mem
  cases Bool.or_eq_true_iff.mp test with
  | inl small => exact Nat.le_trans le (Nat.ble_eq.mp small)
  | inr ok => exact check_ok fit ok nz' run' le

theorem no_spin {r : Bool} (act : M q false=some (q,true,r)) (run : Clean M (.blank q) u) :
    False := by
  have pos := run.pos
  cases u with
  | zero => omega
  | succ i => exact drifts act i (clean_iff.mp run).2.1

theorem at_record_B : Clean drozd (.blank 1) 84 := Small.verified (by decide +kernel)

theorem first_others (nz : q≠0) (run : Clean drozd (.blank q) u) : u≤77 ∨ u=84 := by
  rcases cases3 nz with rfl|rfl|rfl
  · exact .inr (run.unique at_record_B)
  · exact (no_spin (r:=false) rfl run).elim
  · have same := run.unique (show Clean drozd (.blank 3) 1 from Small.verified (by decide))
    exact .inl (by omega)

theorem second_others (nz : q≠0) (run : Clean second (.blank q) u) : u≤77 := by
  rcases cases3 nz with rfl|rfl|rfl
  · have same := run.unique (show Clean second (.blank 1) 48 from Small.verified (by decide +kernel))
    omega
  · have same := run.unique (show Clean second (.blank 2) 4 from Small.verified (by decide))
    omega
  · exact (no_spin (r:=true) rfl run).elim

/-- The bound away from the record orbit is attained by
`1RB1RC_0LC0LB_1LD1LB_1RA0RD`, starting in states A and D. -/
theorem example77 : CleansAt (table 0xf4ebda6377) 102 ∧ Clean (table 0xf4ebda6377) (.blank 3) 77 :=
  ⟨replay (table_fits _) (by decide +kernel),Small.verified (by decide +kernel)⟩

end Starts

theorem Outcome.two_starts (out : Outcome M t) (nz : q≠0) (run : Clean M (.blank q) u)
    (le : u≤t) : u≤77 ∨ (u=84 ∧ t=32779477 ∧ Isomorphic M drozd) := by
  cases out with
  | small _ _ _ _ _ _ listed =>
    by_cases gt : 47<t
    · exact .inl (Starts.listed (listed gt) nz run le)
    · exact .inl (by omega)
  | next _ iso =>
    obtain ⟨p,nz',run'⟩ := iso.other nz run
    exact .inl (Starts.second_others nz' run')
  | top time iso =>
    obtain ⟨p,nz',run'⟩ := iso.other nz run
    exact (Starts.first_others nz' run').imp_right fun eq => ⟨eq,time,iso⟩

end BusyBeaver.BlankFour
