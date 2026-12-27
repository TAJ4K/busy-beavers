import BlankFour.Search

/-!
A nontrivial positive first return forces the first instruction to write
a one. If it also kept state A, the head would move forever into fresh
zeros. Thus reflection and a single swap suffice to start the decision
tree at the configuration following A0 → 1RB.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {p : State} {t : Nat} {v : View 4}

def TreeChecked := ∃ plan, search 7 plan 23 2 1 1 0 1=true

theorem self_loop (run : Clean M v t) (state : v.state=p) (r : v.right=0)
    (act : M p false=some (p,true,true)) : False := by
  induction run with
  | @last v z one clear =>
    have read : v.scan=false := by rw [View.scan,r]; rfl
    rw [tick,state,read,act] at one
    have e : v.move (p,true,true)=z := Option.some.inj one
    subst z
    have bad := (clear_move _ _).mp clear
    exact Bool.noConfusion bad.2.2
  | @next v z t one _ _ ih =>
    have read : v.scan=false := by rw [View.scan,r]; rfl
    rw [tick,state,read,act] at one
    have e : v.move (p,true,true)=z := Option.some.inj one
    apply ih <;> rw [←e] <;> simp [View.move,r]

theorem root_fit (act : M 0 false=some (1,true,true)) : Fits M 23 2 := by
  have tab : ∀ (s : State) (b : Bool), 16≤slot 23 s.val b.toNat → s=0 ∧ b=false := by decide
  intro s b hit
  obtain ⟨rfl,rfl⟩ := tab s b hit
  exact ⟨by decide,by decide,act⟩

theorem rooted (cert : TreeChecked) (ex : Exceptions) (run : Clean M (.blank 0) t)
    (lt : 1<t) (act : M 0 false=some (1,true,true)) : Outcome M t := by
  obtain ⟨plan,yes⟩ := cert
  obtain ⟨u,e,h⟩ := advance run act
  have tail : Rest M ⟨1,1,0⟩ u := h
  exact search_sound ex 7 (root_fit act) run lt tail (by change 1+u=t; omega) (by decide) yes

theorem fix_first (cert : TreeChecked) (ex : Exceptions) (run : Clean M (.blank 0) t)
    (lt : 1<t) (act : M 0 false=some (p,true,true)) : Outcome M t := by
  have nz : p≠0 := by
    rintro rfl
    exact self_loop run rfl rfl act
  have fix : swap p 1 0=0 := by simp [swap,Ne.symm nz]
  have h : Clean (rename M p 1) (.blank 0) t := by
    simpa [renamed,View.blank,fix] using rename_run run p 1
  have key : rename M p 1 0 false=some (1,true,true) := by
    have eq := rename_key M p 1 0 false
    rw [fix,act] at eq
    rw [eq]
    simp [renameAct,swap]
  exact (rooted cert ex h lt key).transfer (.swapped _ fix)

theorem writes (run : Clean M (.blank 0) t) (lt : 1<t) :
    ∃ p d, M 0 false=some (p,true,d) := by
  cases run with
  | last => omega
  | next one mark _ =>
    cases act : M 0 false with
    | none => simp [tick,View.blank,View.scan,act] at one
    | some a =>
      obtain ⟨p,w,d⟩ := a
      have key : M (View.blank 0).state (View.blank (0 : State)).scan=some (p,w,d) := by
        simpa [View.blank,View.scan] using act
      rw [tick,key] at one
      have step := Option.some.inj one
      change (View.blank 0).move (p,w,d)=_ at step
      rw [←step] at mark
      cases w with
      | true => exact ⟨_,_,rfl⟩
      | false => exact (mark ((clear_move _ _).mpr ⟨rfl,rfl,rfl⟩)).elim

theorem classify (cert : TreeChecked) (ex : Exceptions) (h : CleansAt M t) : Outcome M t := by
  obtain ⟨_,lt,run⟩ := h
  change Clean M (.blank 0) t at run
  obtain ⟨p,d,act⟩ := writes run lt
  cases d with
  | true => exact fix_first cert ex run lt act
  | false =>
    have r : Clean (reflect M) (.blank 0) t := by
      simpa [flip,View.blank,View.scan,Merging.push] using flip_run run
    have key : reflect M 0 false=some (p,true,true) := by rw [reflect,act]; rfl
    exact (fix_first cert ex r lt key).transfer (.reflected _)

end BusyBeaver.BlankFour
