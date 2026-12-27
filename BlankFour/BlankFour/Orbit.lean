import BlankFour.Symmetry

/-!
The 12 ways to relabel the noninitial states and choose a tape orientation.
Undefined slots are preserved. We use this both to count labelled tables
and to show that a change of names preserves the number of instructions.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

def perm (i : Fin 6) : State → State :=
  match i.val with
  | 0 => id
  | 1 => swap 2 3
  | 2 => swap 1 2
  | 3 => swap 1 3
  | 4 => fun q => swap 1 2 (swap 2 3 q)
  | _ => fun q => swap 2 3 (swap 1 2 q)

def inv (i : Fin 6) := perm (if i=4 then 5 else if i=5 then 4 else i)

theorem perm_inverse : ∀ (i : Fin 6), perm i 0=0 ∧
    (∀ q, inv i (perm i q)=q) ∧ ∀ q, perm i (inv i q)=q := by decide

def identify (a b : State) : Fin 6 :=
  if a=1 then if b=2 then 0 else 1
  else if a=2 then if b=1 then 2 else 4
  else if b=2 then 3 else 5

theorem all_perms (f g : State → State) (fix : f 0=0) (gf : ∀ q, g (f q)=q) :
    ∃ i : Fin 6, perm i=f := by
  have hit : ∀ a b c : State, a≠0 → b≠0 → c≠0 → a≠b → a≠c → b≠c →
      perm (identify a b) 1=a ∧ perm (identify a b) 2=b ∧ perm (identify a b) 3=c := by decide
  have one (a b : State) (ne : a≠b) : f a≠f b :=
    fun h => ne (by simpa only [gf] using congrArg g h)
  have nz (a : State) (ne : a≠0) : f a≠0 := by simpa [fix] using one a 0 ne
  obtain ⟨h₁,h₂,h₃⟩ := hit (f 1) (f 2) (f 3) (nz _ (by decide)) (nz _ (by decide))
    (nz _ (by decide)) (one _ _ (by decide)) (one _ _ (by decide)) (one _ _ (by decide))
  refine ⟨identify (f 1) (f 2),?_⟩
  funext q
  have : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := (show ∀ q : State, q=0 ∨ q=1 ∨ q=2 ∨ q=3 by decide) q
  rcases this with rfl|rfl|rfl|rfl
  · exact (perm_inverse _).1.trans fix.symm
  · exact h₁
  · exact h₂
  · exact h₃

def variant (M : Machine 4) (i : Fin 6) (e : Bool) : Machine 4 := fun q b =>
  (M (inv i q) b).map (transform (perm i) e)

def label (M : Machine 4) (r : Fin 12) :=
  variant M ⟨r.val/2,by omega⟩ (r.val%2==1)

variable {M N : Machine 4}

theorem labels (M N : Machine 4) : Isomorphic M N ↔ ∃ r, N=label M r := by
  constructor
  · rintro ⟨f,g,e,fix,gf,fg,key⟩
    obtain ⟨i,rfl⟩ := all_perms f g fix gf
    let r : Fin 12 := ⟨2*i.val+e.toNat,by cases e <;> simp <;> omega⟩
    have eq : (⟨r.val/2,by omega⟩ : Fin 6)=i := by
      apply Fin.ext
      cases e <;> simp [r] <;> omega
    have eq' : (r.val%2==1)=e := by cases e <;> simp [r,Nat.add_mod]
    refine ⟨r,?_⟩
    unfold label
    rw [eq,eq']
    funext q b
    have h := key (inv i q) b
    rw [(perm_inverse i).2.2] at h
    exact h
  · rintro ⟨r,rfl⟩
    let i : Fin 6 := ⟨r.val/2,by omega⟩
    obtain ⟨fix,gf,fg⟩ := perm_inverse i
    refine ⟨perm i,inv i,(r.val%2==1),fix,gf,fg,?_⟩
    intro q b
    change (M (inv i (perm i q)) b).map _=_
    rw [gf]

def rowSum (f : State → Nat) := f 0 + f 1 + f 2 + f 3

def rowSize (M : Machine 4) (q : State) :=
  (M q false).isSome.toNat+(M q true).isSome.toNat

/-- Number of defined instructions. -/
def size (M : Machine 4) := rowSum (rowSize M)

theorem sum_invariant (f : State → Nat) (i : Fin 6) : rowSum (fun q => f (perm i q))=rowSum f := by
  have eq : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases eq i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rowSum,perm,swap] <;> omega

theorem Isomorphic.size_eq (iso : Isomorphic M N) : size M=size N := by
  obtain ⟨f,g,e,fix,gf,_,key⟩ := iso
  obtain ⟨i,rfl⟩ := all_perms f g fix gf
  have eq : rowSize M=fun q => rowSize N (perm i q) := by
    funext q
    simp only [rowSize,key]
    cases M q false <;> cases M q true <;> rfl
  rw [size,size,eq,sum_invariant]

end BusyBeaver.BlankFour
