import BlankFour.Motion

/-!
Each of the two leaders blanks a second time before moving forever
onto fresh cells and writing 1s. We characterize the set of *all*
blank times, including time zero, for both programs and all their
labelled variants.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M N : Machine 4} {v z : View 4} {q p : State} {i j k t : Nat}

def Lands (M : Machine 4) (v : View 4) (t : Nat) (q : State) :=
  prefixView M v t=some (.blank q)

theorem Lands.before (last : Lands M z t q) (path : Span M v i z) : Lands M v (i+t) q := by
  induction path with
  | nil => simpa using last
  | cons one _ _ ih => simpa [Lands,Nat.succ_add,prefixView,one] using ih last

theorem Lands.noA (last : Lands M (.blank 0) t q) (nz : q≠0) : ¬InA M t := by
  rintro ⟨d,w,h⟩
  obtain ⟨y,pre,rep⟩ := walk_prefix (.blank _) w
  rw [show prefixView M (.blank 0) t=some (.blank q) from last] at pre
  cases pre
  exact nz (rep.state.symm.trans h)

theorem Lands.returned (last : Lands M v t q) : Return M v t :=
  ⟨_,last,rfl,rfl⟩

theorem shift_return (path : prefixView M v t=some z) :
    Return M v (t+j) ↔ Return M z j := by
  induction t generalizing v with
  | zero => simp [prefixView] at path; subst v; simp
  | succ t ih =>
    cases h : tick M v with
    | none => simp [prefixView,h] at path
    | some u =>
      rw [Nat.succ_add,return_succ h]
      exact ih (by simpa [prefixView,h] using path)

theorem drifts {r : Bool} (key : M q false=some (q,true,r)) (j : Nat) :
    ¬Return M (.blank q) (j+1) := by
  suffices general : ∀ n (v : View 4), v.state=q → v.scan=false →
      (if r then v.right=0 else v.left=0) → ¬Return M v (n+1) from
    general j _ rfl (by simp [View.blank,View.scan]) (by cases r <;> rfl)
  intro n
  induction n with
  | zero =>
    intro v st read _
    have act : tick M v=some (v.move (q,true,r)) := by rw [tick,st,read,key]; rfl
    rw [return_succ act]
    simp [Return,prefixView,clear_move]
  | succ n ih =>
    intro v st read side
    have act : tick M v=some (v.move (q,true,r)) := by rw [tick,st,read,key]; rfl
    rw [return_succ act]
    cases r <;> simp only [if_true,Bool.false_eq_true,if_false] at side <;>
      apply ih <;> simp [View.move,View.scan,side,push_zero]

theorem after_positive (run : Clean M v t) (hit : Return M v i) : i=0 ∨ t≤i := by
  obtain ⟨_,_,first⟩ := clean_iff.mp run
  by_cases zero : i=0
  · exact .inl zero
  exact .inr (Nat.le_of_not_gt fun lt => first i (by omega) lt hit)

theorem twice {r : Bool} (a : Clean M (.blank 0) t) (endA : Lands M (.blank 0) t q)
    (b : Clean M (.blank q) k) (endB : Lands M (.blank q) k p)
    (key : M p false=some (p,true,r)) :
    Return M (.blank 0) i ↔ i=0 ∨ i=t ∨ i=t+k := by
  constructor
  · intro h
    rcases after_positive a h with zero|ge
    · exact .inl zero
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
    have tail := (shift_return endA).mp h
    rcases after_positive b tail with zero|ge
    · exact .inr (.inl (by omega))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ge
    cases n with
    | zero => exact .inr (.inr rfl)
    | succ n => exact (drifts key n ((shift_return endB).mp tail)).elim
  · rintro (rfl|rfl|rfl)
    · exact ⟨.blank 0,rfl,rfl,rfl⟩
    · exact endA.returned
    · exact (shift_return endA).mpr endB.returned

theorem Isomorphic.returns (iso : Isomorphic M N) (h : Return M (.blank 0) t) :
    Return N (.blank 0) t := by
  obtain ⟨f,g,e,fix,_,_,key⟩ := iso
  obtain ⟨d,w,empty⟩ := (return_walk (.blank _)).mp h
  have lift := mirror_walk key w
  have zero : mirror f e (.blank 0)=.blank 0 := by simp [mirror,Config.blank,fix,sign]
  rw [zero] at lift
  exact (return_walk (.blank _)).mpr ⟨_,lift,fun x => empty _⟩

theorem Isomorphic.returns_iff (iso : Isomorphic M N) :
    Return M (.blank 0) t ↔ Return N (.blank 0) t :=
  ⟨iso.returns,iso.symm.returns⟩

theorem drozd_end (run : Clean drozd v t) (nontrivial : 1<t ∨ ¬Clear v) : Lands drozd v t 3 := by
  induction run with
  | @last v z step blank =>
    have dirty := nontrivial.resolve_left (by decide)
    cases act : drozd v.state v.scan with
    | none => simp [tick,act] at step
    | some a =>
      obtain ⟨p,w,d⟩ := a
      have eq : v.move (p,w,d)=z := by simpa [tick,act] using step
      subst z
      have ⟨_,_,read,erase⟩ := lone dirty blank
      change w=false at erase
      subst w
      rw [read] at act
      have only : ∀ (q p : State) (d : Bool),
          drozd q true=some (p,false,d) → p=3 := by decide
      have eq := only _ _ _ act
      have final : v.move (p,false,d)=.blank 3 := by
        have st : (v.move (p,false,d)).state=3 := by cases d <;> exact eq
        generalize v.move (p,false,d)=z at blank st ⊢
        obtain ⟨q,l,r⟩ := z
        obtain ⟨rfl,rfl⟩ : l=0 ∧ r=0 := blank
        cases st
        rfl
      simpa [Lands,prefixView,step] using final
  | next step dirty _ ih =>
    simpa [Lands,prefixView,step] using ih (.inr dirty)

theorem record_end : Lands drozd (.blank 0) 32779477 3 :=
  drozd_end record_run.choose_spec.2 (.inl (by decide))

theorem record_post (i : Nat) :
    Return drozd (.blank 0) i ↔ i=0 ∨ i=32779477 ∨ i=32779478 :=
  twice (k:=1) (p:=2) (r:=false) record_run.choose_spec.2 record_end
    (.last (z:=.blank 2) rfl ⟨rfl,rfl⟩) rfl rfl


namespace Runner

theorem erase_end (x : Nat) : Lands second (C x 1) (x+1) 2 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have step : tick second (C (x+1) 1)=some (C x 1) := by
      have key : second 2 true=some (2,false,false) := rfl
      simp only [C,tick,View.scan,ones_succ,ones_zero,push_zero,key,Option.map,View.move,
        Bool.false_eq_true,if_false,div_push,blank_zero]
    simpa [Lands,prefixView,step] using ih

theorem pair_end (x : Nat) : Lands second (D x 2) (2*x+3) 2 := by
  rw [show 2*x+3=x+1+(x+1+1) by omega]
  exact (erase_end _).before (enter _ 1)

theorem odd_end (k : Nat) (land : Lands second (D 2 (5*k+3)) t 2) :
    Lands second (D 2 (2*k+1)) (cost 2 k + (20*k+11+t)) 2 := by
  rw [show 20*k+11=4*(2+5*k)+3 by omega]
  have passed : Lands second (D 2 (2+5*k+1)) t 2 := by
    rw [show 2+5*k+1=5*k+3 by omega]
    exact land
  exact (passed.before (single _)).before (ordinary 2 0 k)

theorem even_end (k : Nat) :
    Lands second (D 2 (2*k+2)) (cost 2 k + (10*k+7)) 2 := by
  rw [show 10*k+7=2*(2+5*k)+3 by omega]
  exact (pair_end _).before (ordinary 2 1 k)

end Runner
open Runner

section
attribute [local irreducible] Lands

theorem second_end : Lands second (.blank 0) 66345 2 := by
  have h : Lands second (D 2 208) 54700 2 := even_end 103
  have h : Lands second (D 2 83) 64182 2 := odd_end 41 h
  have h : Lands second (D 2 33) 65889 2 := odd_end 16 h
  have h : Lands second (D 2 13) 66236 2 := odd_end 6 h
  have h : Lands second (D 2 5) 66319 2 := odd_end 2 h
  exact (h.before (single 4)).before start

end

theorem second_post (i : Nat) :
    Return second (.blank 0) i ↔ i=0 ∨ i=66345 ∨ i=66349 :=
  twice (k:=4) (p:=3) (r:=true) second_run.choose_spec.2 second_end
    (Small.verified (by decide +kernel)) rfl rfl

theorem Outcome.no_large_restart (h : Outcome M t) (atA : InA M t) : t≤2566 := by
  cases h with
  | small le => exact le
  | next eq iso =>
    subst t
    exact (second_end.noA (by decide) (iso.starts atA)).elim
  | top eq iso =>
    subst t
    exact (record_end.noA (by decide) (iso.starts atA)).elim

end BusyBeaver.BlankFour
