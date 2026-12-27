import BlankFour.Ray
import BlankFour.Backward
import BlankFour.AutoProof

/-!
The search tree branches only at an actual query. If k states have been
named so far, a previously unseen destination can be renamed to k. This
permutation fixes every assigned source and destination, and the current
state. The time and the two tape stacks are unaffected.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {m k t u a n i : Nat} {v : View 4} {p : State} {w d : Bool}

def Exceptions := ∀ m ∈ special, Resolved m

def Sound (next : Decision) :=
  ∀ {M : Machine 4} {tree : Plan} {m k t u n} {v : View 4},
    Fits M m k → Clean M (.blank 0) u → 1<u → Rest M v t → n+t=u → v.state.val<k →
    next tree m k v.state.val v.left v.right n=true → Outcome M u

theorem tighten (fit : Fits M m k) (root : Clean M (.blank 0) u)
    (run : Clean M v t) (low : v.state.val<k) (act : M v.state v.scan=some (p,w,d)) :
    ∃ N s, Fits N m k ∧ Clean N (.blank 0) u ∧ Clean N v t ∧
      N v.state v.scan=some (s,w,d) ∧ s.val≤k ∧ Isomorphic M N := by
  by_cases small : p.val≤k
  · exact ⟨M,p,fit,root,run,act,small,.refl _⟩
  let q : State := ⟨k,by omega⟩
  have fixed (s : State) (h : s.val<k) : swap p q s=s := by
    have np : s≠p := Fin.ne_of_lt (by omega)
    have nq : s≠q := Fin.ne_of_lt h
    simp [swap,np,nq]
  have start : swap p q 0=0 := fixed 0 (by change 0<k; omega)
  have here := fixed v.state low
  have same : renamed p q v=v := by simp [renamed,here]
  have old : renamed p q (.blank 0)=.blank 0 := by simp [renamed,View.blank,start]
  refine ⟨rename M p q,q,fit.rename_high (by omega) (Nat.le_refl k),
    old ▸ rename_run root p q,same ▸ rename_run run p q,?_,Nat.le_refl k,.swapped _ start⟩
  have eq := rename_key M p q v.state v.scan
  rw [here,act] at eq
  rw [eq]
  simp [renameAct,swap]

theorem packed (h : p.val≤k) :
    pack p w d < Nat.min (Nat.mul (Nat.add k 1) 4) 16 ∧
    Nat.shiftRight (pack p w d) 2=p.val := by
  have unpacked : ∀ (p : State) (w d : Bool),
      pack p w d < (p.val+1)*4 ∧ Nat.shiftRight (pack p w d) 2=p.val := by decide
  obtain ⟨one,two⟩ := unpacked p w d
  exact ⟨Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le one (Nat.mul_le_mul_right 4
    (Nat.succ_le_succ h)),(unpack p w d).1⟩,two⟩

theorem finish_sound (fit : Fits M m k) (run : Rest M v t) (low : v.state.val<k)
    (total : n+t=u)
    (h : walk m (finish m (Nat.add n i)) i v.state.val v.left v.right=true) : Outcome M u := by
  obtain ⟨z,r,tail,cnt,_,yes⟩ := walk_sound fit h run low
  obtain ⟨empty,hit⟩ := Bool.and_eq_true_iff.mp yes
  have blank := (empty_iff z).mp empty
  have zero := (tail.resolve_right (fun p => p.1 blank)).2
  have eq : u=Nat.add n i := by change u=n+i; omega
  exact eq.symm ▸ short_sound fit hit

theorem branch_sound {next : Decision} {tree : Plan}
    (ex : Exceptions) (nextOk : Sound next)
    (fit : Fits M (put m v.state.val v.right a) (Nat.max k (Nat.add (Nat.shiftRight a 2) 1)))
    (root : Clean M (.blank 0) u) (lt : 1<u) (run : Rest M v t)
    (total : n+t=u) (low : v.state.val<k)
    (h : branch next tree m k v.state.val v.left v.right n a=true) : Outcome M u := by
  let entry := Nat.shiftRight (data tree) (Nat.mul 20 a)
  let kind := Nat.land (Nat.shiftRight entry 7) 255
  let steps := Nat.land entry 127
  let more := child tree (Nat.land (Nat.shiftRight entry 15) 15)
  let m' := put m v.state.val v.right a
  let k' := Nat.max k (Nat.add (Nat.shiftRight a 2) 1)
  let f := bif Nat.ble 128 kind then 0 else 2
  let per := Nat.land kind 127
  change (bif Nat.beq kind 128 then backward m' steps
    else bif Nat.beq kind 0 then
      walk m' (fun s x y => next more m' k' s x y (Nat.add n steps)) steps
        v.state.val v.left v.right
    else bif Nat.beq kind 127 then walk m' (finish m' (Nat.add n steps)) steps
      v.state.val v.left v.right
    else bif Nat.beq kind 255 then verify m' (data more)
    else bif Nat.beq kind 254 then walk m' (finish m' (Nat.add n (data more))) (data more)
      v.state.val v.left v.right
    else walk m' (ray m' f (per-1)) steps v.state.val v.left v.right)=true at h
  have seen : v.state.val<k' := Nat.lt_of_lt_of_le low (Nat.le_max_left _ _)
  cases back : Nat.beq kind 128
  case true =>
    simp only [back,cond_true] at h
    exact (backward_excludes fit h root lt).elim
  simp only [back,cond_false] at h
  cases go : Nat.beq kind 0
  case true =>
    simp only [go,cond_true] at h
    obtain ⟨z,r,tail,cnt,lo,more'⟩ := walk_sound fit h run seen
    exact nextOk fit root lt tail (by change n+steps+r=u; omega) lo more'
  simp only [go,cond_false] at h
  cases stop : Nat.beq kind 127
  case true =>
    simp only [stop,cond_true] at h
    exact finish_sound fit run seen total h
  simp only [stop,cond_false] at h
  cases reg : Nat.beq kind 255
  case true =>
    simp only [reg,cond_true,verify] at h
    cases test : Nat.beq (data more) 0 with
    | true =>
      simp only [test,cond_true,List.contains_iff_mem] at h
      exact ex _ h fit root
    | false =>
      simp only [test,cond_false] at h
      exact (Auto.no_run fit h root lt).elim
  simp only [reg,cond_false] at h
  cases long : Nat.beq kind 254 with
  | true =>
    simp only [long,cond_true] at h
    exact finish_sound fit run seen total h
  | false =>
    simp only [long,cond_false] at h
    obtain ⟨z,r,tail,_,_,ray'⟩ := walk_sound fit h run seen
    have dir : Dir f := by
      unfold f
      cases Nat.ble 128 kind
      · exact .inr rfl
      · exact .inl rfl
    exact (ray_loops fit dir ray' tail).elim

theorem search_sound (ex : Exceptions) (depth : Nat) : Sound (search depth) := by
  induction depth with
  | zero =>
    intro M tree m k t u n v fit root lt run total low h
    contradiction
  | succ j ih =>
    intro M tree m k t u n v fit root lt run total low h
    change (!(emptyTape v.left v.right) && Nat.beq (slot m v.state.val v.right) 0 &&
        all (branch (search j) tree m k v.state.val v.left v.right n)
          (Nat.min (Nat.mul (Nat.add k 1) 4) 16))=true at h
    simp only [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq,empty_iff v] at h
    obtain ⟨⟨dirty,fresh⟩,every⟩ := h
    cases key : M v.state v.scan with
    | none =>
      cases run.more dirty with
      | last hit _ => simp [tick,key] at hit
      | next hit _ _ => simp [tick,key] at hit
    | some act =>
      obtain ⟨p,w,d⟩ := act
      obtain ⟨N,q,ok,global,localRun,act',allowed,iso⟩ :=
        tighten fit root (run.more dirty) low key
      obtain ⟨small,eq⟩ := packed (w:=w) (d:=d) allowed
      have item := all_eq every _ small
      have fit' : Fits N (put m v.state.val v.right (pack q w d))
          (Nat.max k (Nat.add (Nat.shiftRight (pack q w d) 2) 1)) := by
        rw [eq,scan_put]
        rw [scan_slot] at fresh
        exact ok.set low fresh act'
      exact Outcome.transfer iso
        (branch_sound ex ih fit' global lt (.inr ⟨dirty,localRun⟩) total low item)

end BusyBeaver.BlankFour
