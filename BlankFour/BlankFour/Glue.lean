import BlankFour.Checker

namespace BusyBeaver.BlankFour

theorem walk_mono {m i : Nat} {p f : EndTest}
    (ok : ∀ q l r, p q l r=true → f q l r=true)
    (q l r : Nat) (h : walk m p i q l r=true) : walk m f i q l r=true := by
  induction i generalizing q l r with
  | zero => exact ok _ _ _ h
  | succ i ih =>
    have unfoldWalk (p : EndTest) : walk m p (i+1) q l r =
        let code := slot m q r
        bif Nat.ble 16 code && !(emptyTape l r) then
          bif Nat.beq (Nat.land code 2) 2
          then walk m p i (dest code) (push l code) (Nat.shiftRight r 1)
          else walk m p i (dest code) (Nat.shiftRight l 1) (retreat l r code)
        else false := rfl
    rw [unfoldWalk] at h ⊢
    cases go : (Nat.ble 16 (slot m q r) && !(emptyTape l r)) <;> cases dir : Nat.beq (Nat.land (slot m q r) 2) 2 <;>
      simp only [go,dir,cond_false,cond_true] at h ⊢ <;> first | contradiction | exact ih _ _ _ h

def pick (tree : Plan) (a : Nat) :=
  child tree (Nat.land (Nat.shiftRight (Nat.shiftRight (data tree) (Nat.mul 20 a)) 15) 15)

def target (m k q l r b : Nat) : Decision := fun _ t i x y z u =>
  (m==t) && (k==i) && (q==x) && (l==y) && (r==z) && (b==u)

theorem via {tree : Plan} {m k q l r budget a : Nat} {next : Decision}
    {part : Plan} {u v s x y j : Nat}
    (same : pick tree a=part)
    (edge : branch (target u v s x y j) tree m k q l r budget a=true)
    (proof : next part u v s x y j=true) :
    branch next tree m k q l r budget a=true := by
  unfold branch at edge ⊢
  dsimp only at edge ⊢
  cases f : Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight (data tree) (Nat.mul 20 a)) 7) 255) 128 <;>
    cases g : Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight (data tree) (Nat.mul 20 a)) 7) 255) 0 <;>

    simp only [f,g,cond_true,cond_false] at edge ⊢ <;> try exact edge
  refine walk_mono ?_ _ _ _ edge
  intro s' x' y' eq
  simp only [target,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  subst part
  exact proof

theorem all_more {p : Nat → Bool} {k : Nat} (h : p k=true) (t : all p k=true) :
    all p (k+1)=true := by change (p k && all p k)=true; rw [h,t]; rfl

theorem search_more {d m k q l r budget : Nat} {tree : Plan}
    (ok : (!(emptyTape l r) && Nat.beq (slot m q r) 0)=true)
    (rest : all (branch (search d) tree m k q l r budget)
      (Nat.min (Nat.mul (Nat.add k 1) 4) 16)=true) :
    search (d+1) tree m k q l r budget=true := by
  change ((_ && _) && _)=true
  exact Bool.and_eq_true_iff.mpr ⟨ok,rest⟩

end BusyBeaver.BlankFour
