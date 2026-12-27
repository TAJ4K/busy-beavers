import BlankFour.Slot

/-! Relabeling and reflection for the four-state checker. -/

namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {v z : View 4} {t u : Nat} {s p q : State}

def turn (a : Action) : Action := (a.1,a.2.1,!a.2.2)
def reflect (M : Machine 4) : Machine 4 := fun q b => (M q b).map turn

def flip (v : View 4) : View 4 :=
  ⟨v.state,v.right/2,Merging.push v.scan v.left⟩

theorem div_push (b : Bool) (n : Nat) : Merging.push b n / 2=n := by
  cases b <;> simp [Merging.push] <;> omega

theorem push_recover (n : Nat) : Merging.push (n.testBit 0) (n/2)=n := by
  unfold Merging.push
  rw [Nat.testBit_zero]
  by_cases h : n%2=1 <;> simp [h] <;> omega

theorem flip_move (v : View 4) (a : Action) :
    flip (v.move a)=(flip v).move (turn a) := by
  obtain ⟨q,b,d⟩ := a
  cases d <;> simp [flip,turn,View.scan,View.move,div_push,push_zero,push_recover]
  simpa using push_recover v.left

theorem flip_scan (v : View 4) : (flip v).scan=v.scan := by
  simp [flip,View.scan,push_zero]


theorem flip_flip (v : View 4) : flip (flip v)=v := by
  cases v
  simp only [flip, View.scan, push_zero, div_push, push_recover]

theorem flip_blank (h : Clear v) : Clear (flip v) := by
  simp [Clear,flip,View.scan,h.1,h.2,Merging.push]

theorem flip_step (step : tick M v=some z) : tick (reflect M) (flip v)=some (flip z) := by
  rw [tick,flip_scan]
  cases act : M v.state v.scan with
  | none => simp [tick,act] at step
  | some a =>
    have e : v.move a=z := by simpa [tick,act] using step
    rw [←e,flip_move]
    simp [reflect,flip,act]

theorem flip_run (r : Clean M v t) : Clean (reflect M) (flip v) t := by
  induction r with
  | last h b => exact .last (flip_step h) (flip_blank b)
  | next h dirty _ ih =>
    exact .next (flip_step h) (fun b => dirty (by simpa [flip_flip] using flip_blank b)) ih

def swap (p q s : State) := if s=p then q else if s=q then p else s

theorem invol : ∀ p q s, swap p q (swap p q s)=s := by decide

def renameAct (p q : State) (a : Action) : Action := (swap p q a.1,a.2)
def rename (M : Machine 4) (p q : State) : Machine 4 := fun s b =>
  (M (swap p q s) b).map (renameAct p q)

theorem rename_key (M : Machine 4) (p q s : State) (b : Bool) :
    rename M p q (swap p q s) b=(M s b).map (renameAct p q) := by
  simp [rename,invol]

def renamed (p q : State) (v : View 4) : View 4 := ⟨swap p q v.state,v.left,v.right⟩


theorem rename_run (r : Clean M v t) (p q : State) :
    Clean (rename M p q) (renamed p q v) t := by
  have h : Embeds M (rename M p q) (swap p q) := by
    intro s b u w d e
    rw [rename_key,e]
    rfl
  exact r.embed h

theorem Fits.rename_high {m k : Nat} (fit : Fits M m k)
    (hp : k≤p.val) (hq : k≤q.val) : Fits (rename M p q) m k := by
  intro r b hit
  obtain ⟨a,c,act⟩ := fit r b hit
  have preserved (i : State) (low : i.val<k) : swap p q i=i := by
    have np : i≠p := Fin.ne_of_lt (Nat.lt_of_lt_of_le low hp)
    have nq : i≠q := Fin.ne_of_lt (Nat.lt_of_lt_of_le low hq)
    simp [swap,np,nq]
  exact ⟨a,c,by simp [rename,preserved _ a,act,renameAct,preserved _ c]⟩


/-- Change every state name and optionally reflect every direction. -/
def transform (f : State → State) (e : Bool) (a : Action) : Action :=
  (f a.1,a.2.1,if e then !a.2.2 else a.2.2)

/-- Literal table isomorphism by a permutation fixing the start state
and an optional global left/right reflection. Undefined slots are preserved. -/
def Isomorphic (M N : Machine 4) :=
  ∃ (f g : State → State) (e : Bool), f 0=0 ∧ (∀ q, g (f q)=q) ∧
    (∀ q, f (g q)=q) ∧ ∀ q b, N (f q) b=(M q b).map (transform f e)

namespace Isomorphic

variable {N P : Machine 4}

theorem refl (M : Machine 4) : Isomorphic M M := by
  refine ⟨id,id,false,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro q b
  change M q b=_
  cases M q b <;> rfl

theorem reflected (M : Machine 4) : Isomorphic M (reflect M) := by
  refine ⟨id,id,true,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro q b
  unfold reflect
  rfl

theorem swapped (M : Machine 4) (h : swap p q 0=0) : Isomorphic M (rename M p q) := by
  exact ⟨swap p q,swap p q,false,h,invol _ _,invol _ _,rename_key _ _ _⟩

theorem symm (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨f,g,e,h0,gf,fg,key⟩ := h
  refine ⟨g,f,e,by simpa [h0] using gf 0,fg,gf,?_⟩
  intro q b
  have h := key (g q) b
  rw [fg] at h
  rw [h]
  cases M (g q) b <;> cases e <;> simp [transform,gf]

theorem trans (a : Isomorphic M N) (b : Isomorphic N P) : Isomorphic M P := by
  obtain ⟨f,g,e,h0,gf,fg,key⟩ := a
  obtain ⟨x,y,d,u0,yx,xy,instr⟩ := b
  refine ⟨fun q => x (f q),fun q => g (y q),e ^^ d,by simp [h0,u0],
    fun q => by simp [yx,gf],fun q => by simp [fg,xy],?_⟩
  intro q b
  rw [instr,key]
  cases M q b <;> cases e <;> cases d <;> simp [transform]

theorem transfers (h : Isomorphic M N) (r : CleansAt M t) : CleansAt N t := by
  obtain ⟨f,g,e,h0,gf,fg,key⟩ := h
  obtain ⟨_,lt,r⟩ := r
  refine ⟨by decide,lt,?_⟩
  have start : mapView f (.blank 0)=.blank 0 := by simp [mapView,View.blank,h0]
  change Clean N (.blank 0) t
  rw [←start]
  cases e with
  | false =>
    apply r.embed
    intro q b p w d a
    rw [key,a]
    rfl
  | true =>
    have flipped : Clean (reflect M) (.blank 0) t := by
      simpa [flip,View.blank,View.scan,Merging.push] using flip_run r
    apply flipped.embed
    intro q b p w d a
    rw [key]
    cases k : M q b with
    | none => simp [reflect,k] at a
    | some y =>
      have e : turn y=(p,w,d) := by simpa [reflect,k] using a
      change some (f (turn y).1,(turn y).2)=_
      rw [e]

end Isomorphic
end BusyBeaver.BlankFour
