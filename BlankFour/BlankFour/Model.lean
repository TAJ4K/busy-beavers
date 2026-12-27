import BlankFour.View

/-!
The binary blanking beaver function. The tape must be nonblank after
every positive number of steps strictly smaller than the score. The
last action is a working transition that restores the blank tape. Its
target state and the new head position do not affect the score.

See https://nickdrozd.github.io/2026/10/20/blanking-beavers-results-and-open-problems.html
including notes 1, 6 and 7. The theorem `CleansAt.ordinary` below states
the definition on the usual bi-infinite tape.
-/

namespace BusyBeaver.Blanking
open Merging

variable {n k t u i j : Nat} {M : Machine n} {v z : View n} {c d : Config n}

def Clear (v : View n) := v.left = 0 ∧ v.right = 0

/-- A first positive return, measured from a possibly nonblank tape. -/
inductive Clean (M : Machine n) : View n → Nat → Prop where
  | last {v z} (step : tick M v = some z) (blank : Clear z) : Clean M v 1
  | next {v z t} (step : tick M v = some z) (dirty : ¬Clear z) (tail : Clean M z t) :
      Clean M v (t+1)

theorem Clean.pos (h : Clean M v t) : 0<t := by cases h <;> omega

theorem Clean.unique (h : Clean M v t) (g : Clean M v u) : t=u := by
  induction h generalizing u with
  | last h a =>
    cases g with
    | last => rfl
    | next e b => rw [h] at e; cases e; exact (b a).elim
  | next h a _ ih =>
    cases g with
    | last e b => rw [h] at e; cases e; exact (a b).elim
    | next e _ l => rw [h] at e; cases e; exact congrArg Nat.succ (ih l)

def Return (M : Machine n) (v : View n) (i : Nat) :=
  ∃ z, prefixView M v i = some z ∧ Clear z

theorem return_succ (h : tick M v=some z) : Return M v (i+1) ↔ Return M z i := by
  simp [Return,prefixView,h]

theorem clean_iff : Clean M v t ↔
    0<t ∧ Return M v t ∧ ∀ i, 0<i → i<t → ¬Return M v i := by
  induction t generalizing v with
  | zero =>
    exact ⟨fun h => (Nat.lt_irrefl _ h.pos).elim,
      fun h => (Nat.lt_irrefl _ h.1).elim⟩
  | succ t ih =>
    constructor
    · intro run
      cases run with
      | last step blank =>
        exact ⟨by omega,⟨_,(by simpa [prefixView] using step),blank⟩,fun i hi lt => by omega⟩
      | next step dirty tail =>
        obtain ⟨_,end',short⟩ := ih.mp tail
        refine ⟨by omega,(return_succ step).mpr end',?_⟩
        rintro (_|i) hi small
        · omega
        rw [return_succ step]
        cases i with
        | zero => simpa [Return,prefixView] using dirty
        | succ i => exact short _ (by omega) (by omega)
    · rintro ⟨_,last,short⟩
      cases step : tick M v with
      | none => simp [Return,prefixView,step] at last
      | some z =>
        rw [return_succ step] at last
        cases t with
        | zero => exact .last step (by simpa [Return,prefixView] using last)
        | succ t =>
          have no := short 1 (by omega) (by omega)
          rw [return_succ step] at no
          exact .next step (by simpa [Return,prefixView] using no)
            (ih.mpr ⟨by omega,last,fun i _ hi r =>
              short (i+1) (by omega) (by omega) ((return_succ step).mpr r)⟩)

def CleansAt (M : Machine n) (t : Nat) : Prop :=
  ∃ hn : 0<n, 1<t ∧ Clean M (.blank ⟨0,hn⟩) t

theorem CleansAt.unique (h : CleansAt M t) (g : CleansAt M u) : t=u :=
  h.choose_spec.2.unique g.choose_spec.2

theorem repr_clear (r : Represents v c) : Clear v ↔ ∀ x, c.tape x = false := by
  constructor
  · rintro ⟨l,r'⟩ x
    by_cases side : x<c.head
    · have h := r.left (c.head-x-1).toNat
      rwa [show c.head - ((c.head-x-1).toNat : Int) - 1 = x by omega,l,Nat.zero_testBit] at h
    · have h := r.right (x-c.head).toNat
      rwa [show c.head + ((x-c.head).toNat : Int) = x by omega,r',Nat.zero_testBit] at h
  · intro e
    exact ⟨Nat.eq_of_testBit_eq (fun i => by rw [←r.left i,e,Nat.zero_testBit]),
      Nat.eq_of_testBit_eq (fun i => by rw [←r.right i,e,Nat.zero_testBit])⟩

theorem prefix_snoc (M : Machine n) (v : View n) (i : Nat) :
    prefixView M v (i+1) = (prefixView M v i).bind (tick M) := by
  induction i generalizing v with
  | zero => simp [prefixView]
  | succ i ih =>
    simp only [prefixView,Option.bind_assoc]
    cases tick M v with
    | none => rfl
    | some z => simpa [prefixView] using ih z

theorem prefix_walk (r : Represents v c) (pre : prefixView M v i=some z) :
    ∃ d, Walk M c i d ∧ Represents z d := by
  induction i generalizing z with
  | zero => simp [prefixView] at pre; subst z; exact ⟨_,.nil,r⟩
  | succ i ih =>
    rw [prefix_snoc] at pre
    cases e : prefixView M v i with
    | none => simp [e] at pre
    | some y =>
      obtain ⟨d,w,p⟩ := ih e
      cases act : M y.state y.scan with
      | none => simp [e,tick,act] at pre
      | some a =>
        have eq : y.move a=z := by simpa [e,tick,act] using pre
        subst z
        exact ⟨_,.snoc w (by simp [step,p.state,p.scan,act]),p.move _⟩

theorem walk_prefix (r : Represents v c) (w : Walk M c i d) :
    ∃ z, prefixView M v i=some z ∧ Represents z d := by
  induction w with
  | nil => exact ⟨_,rfl,r⟩
  | @snoc d u i _ h ih =>
    obtain ⟨z,e,p⟩ := ih
    cases a : M z.state z.scan with
    | none => simp [step,p.state,p.scan,a] at h
    | some y =>
      have eq : d.advance y=u := by simpa [step,p.state,p.scan,a] using h
      subst u
      exact ⟨_,by simp [prefix_snoc,e,tick,a],p.move y⟩

theorem return_walk (r : Represents v c) : Return M v i ↔
    ∃ d, Walk M c i d ∧ ∀ x, d.tape x=false := by
  constructor
  · rintro ⟨z,pre,blank⟩
    obtain ⟨d,w,p⟩ := prefix_walk r pre
    exact ⟨d,w,(repr_clear p).mp blank⟩
  · rintro ⟨d,w,blank⟩
    obtain ⟨z,pre,p⟩ := walk_prefix r w
    exact ⟨z,pre,(repr_clear p).mpr blank⟩

theorem CleansAt.ordinary : CleansAt M t ↔
    ∃ hn : 0<n, 1<t ∧
      (∃ d, Walk M (Config.blank ⟨0,hn⟩) t d ∧ ∀ x, d.tape x=false) ∧
      ∀ i, 0<i → i<t → ¬∃ d, Walk M (Config.blank ⟨0,hn⟩) i d ∧ ∀ x, d.tape x=false := by
  simp only [CleansAt,clean_iff,return_walk (.blank _)]
  exact exists_congr fun _ => by
    constructor
    · rintro ⟨a,_,h⟩; exact ⟨a,h⟩
    · rintro ⟨a,h⟩; exact ⟨a,by omega,h⟩

/-- Relabelling, extension to a larger state set and total completion
are all instances of the same preservation principle. -/
def mapView (f : Fin n → Fin k) (v : View n) : View k :=
  ⟨f v.state,v.left,v.right⟩

def Embeds (M : Machine n) (N : Machine k) (f : Fin n → Fin k) :=
  ∀ q b p w d, M q b=some (p,w,d) → N (f q) b=some (f p,w,d)

variable {N : Machine k} {f : Fin n → Fin k}

theorem Embeds.one (h : Embeds M N f) (e : tick M v=some z) :
    tick N (mapView f v) = some (mapView f z) := by
  cases b : M v.state v.scan with
  | none => simp [tick,b] at e
  | some a =>
    obtain ⟨p,w,d⟩ := a
    have eq : v.move (p,w,d)=z := by simpa [tick,b] using e
    subst z
    change (N (f v.state) v.scan).map _ = _
    rw [h _ _ _ _ _ b]
    cases d <;> rfl

theorem Clean.embed (r : Clean M v t) (h : Embeds M N f) : Clean N (mapView f v) t := by
  induction r with
  | last step blank => exact .last (h.one step) blank
  | next step dirty _ ih => exact .next (h.one step) dirty ih

theorem CleansAt.complete (r : CleansAt M t) :
    ∃ P : Machine n, CleansAt P t ∧ ∀ q b, ∃ p w d, P q b=some (p,w,d) := by
  let P : Machine n := fun q b => some ((M q b).getD (q,b,false))
  have h : Embeds M P id := fun q b p w d e => by simp [P,e]
  exact ⟨P,⟨r.choose,r.choose_spec.1,r.choose_spec.2.embed h⟩,fun _ _ => ⟨_,_,_,rfl⟩⟩

def Time (n t : Nat) := ∃ M : Machine n, CleansAt M t

theorem Time.pad (h : Time n t) (le : n≤k) : Time k t := by
  obtain ⟨M,hn,lt,run⟩ := h
  let N : Machine k := fun q b => if h : q.val<n then
    (M ⟨q.val,h⟩ b).map (fun a => (Fin.castLE le a.1,a.2)) else none
  have emb : Embeds M N (Fin.castLE le) := by
    intro q b p w d e
    simp [N,q.isLt,e]
  exact ⟨N,by omega,lt,run.embed emb⟩

theorem normalize {s : Fin n} (run : Clean M (.blank s) t) (lt : 1<t) : Time n t := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt s.isLt⟩
  let f (i : Fin n) := if i=s then z else if i=z then s else i
  have inv (i) : f (f i)=i := by
    by_cases h : i=s
    · by_cases e : s=z <;> simp [f,h,e] <;> first | rfl | simp_all
    by_cases e : i=z
    · simp [f,e]
    simp [f,h,e]
  let N : Machine n := fun i b => (M (f i) b).map fun a => (f a.1,a.2)
  have emb : Embeds M N f := fun q b p w d e => by simp [N,inv,e]
  have ok := run.embed emb
  change Clean N (.blank (f s)) t at ok
  rw [show f s=z by simp [f]] at ok
  exact ⟨N,z.isLt,lt,ok⟩

theorem baseline (hn : 2≤n) : Time n 3 := by
  let M : Machine 2 := fun q b =>
    if q=0 then if b then some (0,false,true) else some (1,true,true)
    else some (0,false,false)
  apply Time.pad (n:=2) _ hn
  refine ⟨M,by decide,by decide,?_⟩
  exact .next (z:=⟨1,1,0⟩) rfl (by simp [Clear])
    (.next (z:=⟨0,0,1⟩) rfl (by simp [Clear])
      (.last (z:=⟨0,0,0⟩) rfl ⟨rfl,rfl⟩))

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

theorem monotone (hn : 2≤n) (h : n≤k) : BLB n hn ≤ BLB k (by omega) :=
  (BLB_spec _).2 _ ((BLB_spec hn).1.pad h)

end BusyBeaver.Blanking
