import EvolvingBeavers.ThreeChoices

/-!
# Which advice schedules work?

A positive primitive-recursive schedule B is possible precisely when there is
a fixed M such that the product of the choices in *each* block of M
steps exceeds 2^M. See Menu.characterization and Menu.three_is_least.
-/

/-! ## Bounded evaluation of a partial program -/

/-!
Turn a possibly partial program into a uniformly bounded calculation.
A tape has positive code and zero reports insufficient fuel. Each loop
receives its own copy of the fuel. The extra argument for the outermost
loop makes it possible to decrease that loop's fuel while keeping all
inner budgets fixed.
-/

namespace BusyBeaver.Introspective.Code.JumpProcess
noncomputable section
open Merging

private def pack (x : Tape) := pair x.l x.r + 1
private def bit (c : Nat) := snd (c-1)%2
private def ink (w : Bool → Bool) (c : Nat) :=
  if bit c = 1 then (w true).toNat else (w false).toNat

private def left (w : Bool → Bool) (c : Nat) :=
  if c=0 then 0 else
  let l := fst (c-1)
  let r := snd (c-1)
  pair (l/2) (2*(2*(r/2)+ink w c)+l%2) + 1

private def right (w : Bool → Bool) (c : Nat) :=
  if c=0 then 0 else
  let l := fst (c-1)
  let r := snd (c-1)
  pair (2*l+ink w c) (r/2) + 1

private def iter (f : Nat → Nat) (c n : Nat) :=
  fold c (fun _ a => if bit a = 1 then f a else a) n

private def check (c : Nat) := if bit c = 1 then 0 else c

private def evalN : Program → Nat → Nat → Nat → Nat
  | .right w, _, _, c => right w c
  | .left w, _, _, c => left w c
  | .seq p q, k, _, c => evalN q k k (evalN p k k c)
  | .branch p q, k, _, c => if bit c = 1 then evalN p k k c else evalN q k k c
  | .loop p, k, n, c => check (iter (evalN p k k) c n)

private theorem expr_bit : Unary bit := fun c => (expr_snd c.pred).mod (Expr.const 2)

private theorem expr_ink (w : Bool → Bool) : Unary (ink w) :=
  fun c => (Test.eq (expr_bit c) (Expr.const 1)).ite
    (Expr.const (w true).toNat) (Expr.const (w false).toNat)

private theorem expr_evalN (p : Program) : Ternary (evalN p) := by
  induction p with
  | right w =>
    intro _ _ _ _ _ c
    exact c.iteZero (Expr.const 0)
      (expr_pair (((Expr.const 2).mul (expr_fst c.pred)).add (expr_ink w c))
        ((expr_snd c.pred).div (Expr.const 2))).succ
  | left w =>
    intro _ _ _ _ _ c
    have two := Expr.const 2
    have l := expr_fst c.pred
    have r := expr_snd c.pred
    exact c.iteZero (Expr.const 0)
      (expr_pair (l.div two)
        ((two.mul ((two.mul (r.div two)).add (expr_ink w c))).add (l.mod two))).succ
  | seq p q a b => exact fun k _ c => b k k (a k k c)
  | branch p q a b => exact fun k _ c =>
      (Test.eq (expr_bit c) (Expr.const 1)).ite (a k k c) (b k k c)
  | loop p ih =>
    intro k n c hk hn hc
    have h := hc.recursor hn
      (step := fun e _ a => if bit a=1 then evalN p (k e) (k e) a else a)
      ((Test.eq (expr_bit (Expr.var 1)) (Expr.const 1)).ite
        (ih hk.under hk.under (Expr.var 1)) (Expr.var 1))
    exact (Test.eq (expr_bit h) (Expr.const 1)).ite (Expr.const 0) h

private theorem bit_eq (x : Tape) : bit (pack x)=x.read.toNat := by
  simp only [bit,pack,Nat.add_sub_cancel,snd_pair,Tape.read,Nat.testBit_zero]
  by_cases h : x.r%2=1 <;> simp [h] <;> omega

private theorem ink_eq (w : Bool → Bool) (x : Tape) :
    ink w (pack x) = (w x.read).toNat := by
  rw [ink,bit_eq]
  cases x.read <;> rfl

private theorem left_eq (w : Bool → Bool) (x : Tape) :
    left w (pack x) = pack (x.left (w x.read)) := by
  have h : (x.l.testBit 0).toNat=x.l%2 := by
    simp only [Nat.testBit_zero]
    by_cases h : x.l%2=1 <;> simp [h] <;> omega
  rw [left,if_neg (show pack x ≠ 0 from Nat.succ_ne_zero _),ink_eq]
  simp only [pack,Nat.add_sub_cancel,fst_pair,snd_pair,Tape.left,push,h]

private theorem right_eq (w : Bool → Bool) (x : Tape) :
    right w (pack x) = pack (x.right (w x.read)) := by
  rw [right,if_neg (show pack x ≠ 0 from Nat.succ_ne_zero _),ink_eq]
  simp only [pack,Nat.add_sub_cancel,fst_pair,snd_pair,Tape.right,push]

private theorem iter_succ (f : Nat → Nat) (c n : Nat) :
    iter f c (n+1)=iter f (if bit c = 1 then f c else c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun a => if bit a=1 then f a else a) ih

private theorem iter_done (f : Nat → Nat) (c n : Nat) (endBit : bit c ≠ 1) :
    iter f c n = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ,if_neg endBit,ih]

private theorem evalN_zero (p : Program) (k n : Nat) : evalN p k n 0 = 0 := by
  induction p generalizing n with
  | right w => rfl
  | left w => rfl
  | seq p q a b => rw [evalN,a,b]
  | branch p q a b => rw [evalN,a,b]; simp
  | loop p _ =>
    have z : bit 0 ≠ 1 := by
      change snd (pair 0 0)%2 ≠ 1
      simp
    rw [evalN,iter_done _ _ _ z,check,if_neg z]

private theorem stable {p : Program} {x y : Tape} (r : Eval p x y) :
    ∃ h, ∀ k n, (evalN p k n (pack x)=0 ∨ evalN p k n (pack x)=pack y) ∧
      (h ≤ k → h ≤ n → evalN p k n (pack x)=pack y) := by
  induction r with
  | right => exact ⟨0,fun _ _ => ⟨.inr (right_eq _ _),fun _ _ => right_eq _ _⟩⟩
  | left => exact ⟨0,fun _ _ => ⟨.inr (left_eq _ _),fun _ _ => left_eq _ _⟩⟩
  | @seq p x y q z _ _ a b =>
    obtain ⟨i,A⟩ := a
    obtain ⟨j,B⟩ := b
    refine ⟨i+j,?_⟩
    intro k n
    rw [evalN]
    constructor
    · rcases (A k k).1 with fail|hit
      · exact .inl (by rw [fail,evalN_zero])
      · rw [hit]
        exact (B k k).1
    · intro hk _
      rw [(A k k).2 (by omega) (by omega)]
      exact (B k k).2 (by omega) (by omega)
  | yes read _ a =>
    obtain ⟨i,A⟩ := a
    refine ⟨i,?_⟩
    intro k n
    rw [evalN,bit_eq,read,if_pos (show true.toNat = 1 from rfl)]
    exact ⟨(A k k).1,fun h _ => (A k k).2 h h⟩
  | no read _ a =>
    obtain ⟨i,A⟩ := a
    refine ⟨i,?_⟩
    intro k n
    rw [evalN,bit_eq,read,if_neg (by decide)]
    exact ⟨(A k k).1,fun h _ => (A k k).2 h h⟩
  | @done p x read =>
    have hb : bit (pack x) ≠ 1 := by rw [bit_eq,read]; decide
    refine ⟨0,?_⟩
    intro k n
    rw [evalN,iter_done _ _ _ hb,check,if_neg hb]
    exact ⟨.inr rfl,fun _ _ => rfl⟩
  | @more p x y z read _ _ a b =>
    have hb : bit (pack x) = 1 := by rw [bit_eq,read]; rfl
    obtain ⟨i,A⟩ := a
    obtain ⟨j,B⟩ := b
    refine ⟨i+j+1,?_⟩
    intro k n
    cases n with
    | zero =>
      have zero : evalN (.loop p) k 0 (pack x) = 0 := by
        change check (pack x) = 0
        rw [check,if_pos hb]
      exact ⟨.inl zero,fun _ h => by omega⟩
    | succ n =>
      have unfoldLoop : evalN (.loop p) k (n+1) (pack x) =
          evalN (.loop p) k n (evalN p k k (pack x)) := by
        rw [evalN,iter_succ,if_pos hb,evalN]
      rw [unfoldLoop]
      constructor
      · rcases (A k k).1 with fail|hit
        · exact .inl (by rw [fail,evalN_zero])
        · rw [hit]
          exact (B k n).1
      · intro hk hn
        rw [(A k k).2 (by omega) (by omega)]
        exact (B k n).2 (by omega) (by omega)

private theorem expr_field : Binary field := by
  intro a r ha hr
  apply ((Expr.const 2).mul hr).recursor ha
    (step := fun _ _ u => 2*u+1)
    (((Expr.const 2).mul (Expr.var 1)).succ) |>.congr
  intro e
  induction a e with
  | zero => rfl
  | succ n ih => rw [fold,ih]; rfl

private theorem field_bound (x y : Nat) : x+y ≤ field x y := by
  induction x with
  | zero => change 0+y ≤ 2*y+0; omega
  | succ n ih => change n+1+y ≤ 2*field n y+1; omega

private theorem head_field (x : Nat) :
    lastHit (fun a => ∃ i < x+1, field a i = x) x = peek 0 x := by
  obtain ⟨a,r,e⟩ : ∃ a r, x = field a r :=
    ⟨_,_,(field_peel x).symm⟩
  rw [e,peek_zero]
  have := field_bound a r
  apply lastHit_eq (by omega) ⟨r,by omega,rfl⟩
  rintro j gt _ ⟨i,_,same⟩
  have eq := congrArg (peek 0) same
  rw [peek_zero,peek_zero] at eq
  omega

private theorem expr_head : Unary (peek 0) := by
  intro x hx
  exact (hx.last (p:=fun e a => ∃ i < x e+1, field a i = x e)
    (Test.exists_lt hx.under.succ (p:=fun e i => field (e 0+1) i = x (base e))
      (Test.eq (expr_field (Expr.var 0).under.succ (Expr.var 0)) hx.under.under))).congr
      fun e => head_field (x e)

private def answer (c : Nat) := if c=0 then 0 else peek 0 (snd (c-1))+1

private theorem expr_answer : Unary answer :=
  fun c => c.iteZero (Expr.const 0) (expr_head (expr_snd c.pred)).succ

private theorem answer_field (y r : Nat) : answer (pack ⟨0,field y r⟩) = y+1 := by
  simp only [answer,pack,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,snd_pair,peek_zero]

/-- A bounded approximation to a partial computation. Failure is zero.
On the required inputs every nonzero reply is exact and sufficiently
large budgets give a nonzero reply. -/
def Tracks (f : Nat → Nat → Nat) (R : Nat → Nat → Prop) :=
  ∀ x y, R x y → ∃ b, ∀ k, (f x k = 0 ∨ f x k = y+1) ∧ (b ≤ k → f x k = y+1)

theorem approximate {R : Nat → Nat → Prop} (h : Processes R) :
    ∃ f, Binary f ∧ Tracks f R := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun x k => answer (evalN p k k (pack ⟨0,field x 0⟩)),?_,?_⟩
  · intro x k hx hk
    exact expr_answer (expr_evalN p hk hk
      (expr_pair (Expr.const 0) (expr_field hx (Expr.const 0))).succ)
  · intro x y xy
    obtain ⟨r,run⟩ := hp x y xy
    obtain ⟨b,ok⟩ := stable run
    refine ⟨b,?_⟩
    intro k
    dsimp only
    constructor
    · rcases (ok k k).1 with fail|success
      · exact .inl (by rw [fail]; rfl)
      · exact .inr (by rw [success,answer_field])
    · intro le
      rw [(ok k k).2 le le,answer_field]

end
end BusyBeaver.Introspective.Code.JumpProcess

namespace BusyBeaver.Introspective.Code.JumpProcess
noncomputable section

variable {R S : Nat → Nat → Prop}

/-- A bounded search with a sound output whenever the original
relation is defined gives one fixed, possibly partial program. -/
theorem realize {f : Nat → Nat → Nat} (hf : Binary f)
    (enough : ∀ x y, R x y → ∃ k, f x k=y+1)
    (sound : ∀ x y, R x y → ∀ k, f x k ≠ 0 → f x k=y+1) : Processes R := by
  let P := fun x b => f x (snd b)=fst b+1
  have test : Testable P := fun x b => Test.eq (hf x (expr_snd b)) (expr_fst b).succ
  obtain ⟨prog,h⟩ := (computes_of_expr expr_fst).after_least test
  refine ⟨prog,?_⟩
  intro x y xy
  obtain ⟨k,hk⟩ := enough x y xy
  have yes : P x (pair y k) := by simp [P,hk]
  obtain ⟨j,ok,minimal⟩ := firstWitness yes
  change f x (snd j) = fst j+1 at ok
  have same := sound x y xy (snd j) (by omega)
  exact h x y ⟨j,ok,minimal,by omega⟩

theorem Tracks.processes {f : Nat → Nat → Nat} (track : Tracks f R) (hf : Binary f) :
    Processes R := by
  apply realize hf
  · intro x y xy
    obtain ⟨k,h⟩ := track x y xy
    exact ⟨k,(h k).2 (Nat.le_refl _)⟩
  intro x y xy k nz
  obtain ⟨_,h⟩ := track x y xy
  exact (h k).1.resolve_left nz

/-- A normal form for the partial computations used in the project. -/
theorem processes_iff :
    Processes R ↔ ∃ f, Binary f ∧ Tracks f R :=
  ⟨approximate,fun ⟨_,hf,h⟩ => h.processes hf⟩

/-- Preprocess an input and combine it with a possibly partial result. -/
theorem map (h : Processes R) {I : Nat → Nat} {O : Nat → Nat → Nat}
    (inp : Unary I) (out : Binary O) :
    Processes (fun x z => ∃ y, R (I x) y ∧ O x y=z) := by
  obtain ⟨f,hf,track⟩ := approximate h
  let g := fun x k => if f (I x) k = 0 then 0 else O x (f (I x) k-1)+1
  have hg : Binary g := fun x k => (hf (inp x) k).iteZero (Expr.const 0)
    (out x (hf (inp x) k).pred).succ
  refine processes_iff.mpr ⟨g,hg,?_⟩
  rintro x _ ⟨y,xy,rfl⟩
  obtain ⟨b,ok⟩ := track (I x) y xy
  refine ⟨b,?_⟩
  intro k
  constructor
  · rcases (ok k).1 with fail|hit
    · exact .inl (by simp [g,fail])
    · exact .inr (by simp [g,hit])
  · intro hk
    simp [g,(ok k).2 hk]

end
end BusyBeaver.Introspective.Code.JumpProcess

/-! ## Packing a whole sequence of choices into one prefix-free word -/

/-!
Allow guesses to be upper bounds, with the budget index supplied. One word in mixed radix carries the choices for many successive steps.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {R S : Nat→Nat→Prop} {F : Nat→Nat→Nat} {U : Conditional}

def Offers (R : Nat→Nat→Prop) (C : Clock) (B : Nat→Nat) (n d : Nat) :=
  ∀ i, n≤i → i<n+d → ∃ w, w<B i ∧ ∃ y,
    R (pair (pair i (record C i)) w) y ∧ record C (i+1)≤y

def Estimates (C : Clock) (B : Nat→Nat) :=
  ∃ R, Processes R ∧ ∀ n d, Offers R C B n d

theorem Offers.part (h : Offers R C B n d) (le : n≤i) (hi : i+j≤n+d) :
    Offers R C B i j := fun a ha lt => h a (by omega) (by omega)

theorem Predicts.estimates (h : Predicts C B) : Estimates C B := by
  obtain ⟨R,p,h⟩ := h
  have fast := JumpProcess.map p (I:=fun x => pair (snd (fst x)) (snd x))
    (O:=fun _ y => y) (fun x => expr_pair (expr_snd (expr_fst x)) (expr_snd x))
    (fun _ y => y)
  refine ⟨_,fast,?_⟩
  intro n d i _ _
  obtain ⟨w,small,run⟩ := h i
  exact ⟨w,small,_,⟨_,by simp only [snd_pair,fst_pair]; exact run,rfl⟩,Nat.le_refl _⟩

def move (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (i z t : Nat) :=
  let code := fst z
  let status := snd z
  let result := F (pair (pair i (status-1)) (code%B i)) t
  pair (code/B i) (if status=0 then 0 else
    if result=0 then 0 else through C (i+1) (result-1)+1)

def trip (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (n d z t : Nat) :=
  fold z (fun i a => move C B F (n+i) a t) d

theorem move_expr (C : Clock) (eb : Unary B) (ef : Binary F) : Ternary (move C B F) := by
  intro i z t hi hz ht
  have code := expr_fst hz
  have stat := expr_snd hz
  have res := ef (expr_pair (expr_pair hi (stat.sub (Expr.const 1))) (code.mod (eb hi))) ht
  exact expr_pair (code.div (eb hi)) (stat.iteZero (Expr.const 0)
    (res.iteZero (Expr.const 0) (through_expr C hi.succ (res.sub (Expr.const 1))).succ))

theorem trip_expr (C : Clock) (eb : Unary B) (ef : Binary F)
    {n d z t : Env→Nat} (hn : Expr n) (hd : Expr d) (hz : Expr z) (ht : Expr t) :
    Expr (fun e => trip C B F (n e) (d e) (z e) (t e)) :=
  hz.recursor hd (step:=fun e i a => move C B F (n e+i) a (t e))
    (move_expr C eb ef (hn.under.add (Expr.var 0)) (Expr.var 1) ht.under)

theorem trip_step (C B F n d z t) :
    trip C B F n (d+1) z t = trip C B F (n+1) d (move C B F n z t) t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change move C B F (n+(d+1)) (trip C B F n (d+1) z t) t =
      move C B F (n+1+d) (trip C B F (n+1) d _ t) t
    rw [ih, show n+(d+1)=n+1+d by omega]

theorem trip_fail (C B F n d t) (h : snd z=0) :
    snd (trip C B F n d z t)=0 := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change snd (move C B F (n+d) (trip C B F n d z t) t)=0
    simp [move,ih]

def replay (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (n d w y t : Nat) :=
  snd (trip C B F n d (pair w (y+1)) t)

theorem Offers.code (ok : Offers R C B n d) (track : Tracks F R) :
    ∃ w, w<volume B n d ∧ ∃ b, ∀ t,
      let r := replay C B F n d w (record C n) t
      (r=0 ∨ r=record C (n+d)+1) ∧ (b≤t → r=record C (n+d)+1) := by
  induction d generalizing n with
  | zero =>
    refine ⟨0,Nat.zero_lt_one,0,fun t => ?_⟩
    simp [replay,trip,fold]
  | succ d ih =>
    obtain ⟨i,small,y,run,bound⟩ := ok n (Nat.le_refl _) (by omega)
    obtain ⟨a,first⟩ := track _ _ run
    obtain ⟨u,size,b,tail⟩ := ih (n:=n+1) (ok.part (by omega) (by omega))
    refine ⟨u*B n+i,?_,a+b,?_⟩
    · rw [shift,Nat.mul_comm (B n)]
      exact Nat.lt_of_lt_of_le (pack_lt _ _ small) (Nat.mul_le_mul_right _ size)
    intro t
    let r := F (pair (pair n (record C n)) i) t
    have step : move C B F n (pair (u*B n+i) (record C n+1)) t =
        pair u (if r=0 then 0 else through C (n+1) (r-1)+1) := by
      simp [move,r,pack_div _ _ small,pack_mod _ _ small]
    dsimp only [replay]
    rw [trip_step,step,show n+(d+1)=n+1+d by omega]
    by_cases zero : r=0
    · rw [if_pos zero,trip_fail C B F _ _ _ (snd_pair _ _)]
      exact ⟨.inl rfl,fun le => by have good : r=y+1 := (first t).2 (by omega);omega⟩
    have right : r=y+1 := (first t).1.resolve_left zero
    rw [if_neg zero,right,Nat.add_sub_cancel,close bound]
    exact ⟨(tail t).1,fun le => (tail t).2 (by omega)⟩

end
end BusyBeaver.PrefixClock.Menu

/-!
A common stopping distance from the initial pair fixes the entire input length. Even for a bad word the decoder commits to its first completed computation.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {R S : Nat→Nat→Prop} {F : Nat→Nat→Nat} {U : Conditional}

def First (P : Nat→Prop) (d : Nat) := P d ∧ ¬∃ i, i<d ∧ P i

theorem First.unique {P} (a : First P i) (b : First P j) : i=j := by
  have := Nat.le_of_not_lt (fun lt : i<j => b.2 ⟨i,lt,a.1⟩)
  have := Nat.le_of_not_lt (fun lt : j<i => a.2 ⟨j,lt,b.1⟩)
  omega

theorem first_test {P : Env→Nat→Prop} {d : Env→Nat}
    (hd : Expr d) (h : Test (fun e => P e (d e)))
    (b : Test (fun e => P (base e) (e 0))) : Test (fun e => First (P e) (d e)) :=
  h.both (Test.exists_lt (p:=P) hd b).neg

def Len (v l : Nat) := 0<l ∧ 2^(l-1)≤v ∧ v<2^l

theorem Len.eq (h : Len v l) : l=v.log2+1 := by
  obtain ⟨a,b,c⟩ := h
  have := block_log b (by rwa [Nat.sub_add_cancel a])
  omega

theorem canonical (p : 0<v) : Len v (v.log2+1) :=
  ⟨Nat.succ_pos _, Nat.log2_self_le (by omega),Nat.lt_log2_self⟩

def attempt (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (x d w t : Nat) :=
  replay C B F (fst (fst x)) d w (snd (Stream.readout x)) t

def Valid (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (S : Nat→Nat→Prop)
    (x l w y d t : Nat) :=
  w<2^l ∧ First (S (fst x)) d ∧ Len (volume B (fst (fst x)) d) l ∧
    First (fun u => 0<attempt C B F x d w u) t ∧ attempt C B F x d w t=y+1

def batch (C : Clock) (B : Nat→Nat) (F : Nat→Nat→Nat) (S : Nat→Nat→Prop) : Conditional :=
  fun x l w y => ∃ d t, Valid C B F S x l w y d t

theorem batch_prefix (C B F S x) : Prefix (batch C B F S x) := by
  constructor
  · rintro n w y ⟨_,_,ok⟩
    exact ok.1
  rintro n w y m v z ⟨d,t,_,first,len,a,eq⟩ ⟨e,r,_,second,len',b,eq'⟩
  have := first.unique second
  subst e
  have := len.eq.trans len'.eq.symm
  subst m
  rcases Nat.lt_trichotomy w v with h|h|h
  · exact .inr (.inl (Nat.mul_le_mul_right _ h))
  · subst v
    have := a.unique b
    subst r
    exact .inl ⟨rfl,rfl,by omega⟩
  exact .inr (.inr (Nat.mul_le_mul_right _ h))

theorem attempt_expr (C : Clock) (eb : Unary B) (ef : Binary F)
    {x d w t : Env→Nat} (hx : Expr x) (hd : Expr d) (hw : Expr w) (ht : Expr t) :
    Expr (fun e => attempt C B F (x e) (d e) (w e) (t e)) :=
  expr_snd (trip_expr C eb ef (expr_fst (expr_fst hx)) hd
    (expr_pair hw (expr_snd (Stream.readout_expr hx)).succ) ht)

theorem batch_decoder (C : Clock) (eb : Unary B) (ef : Binary F) (es : Testable S) :
    Decoder (batch C B F S) := by
  refine ⟨batch_prefix C B F S,fun l w z r =>
    Valid C B F S (fst z) l w (snd z) (fst r) (snd r),?_,?_⟩
  · intro l w z r hl hw hz hr
    have x := expr_fst hz
    have y := expr_snd hz
    have d := expr_fst hr
    have t := expr_snd hr
    have f := expr_fst x
    have v := volume_expr eb (expr_fst f) d
    have z0 := Expr.const 0
    have two := Expr.const 2
    have done := attempt_expr C eb ef x d hw t
    have early := attempt_expr C eb ef x.under d.under hw.under (Expr.var 0)
    exact (Test.lt hw (two.pow hl)).both
      ((first_test (P:=fun e i => S (fst (fst (z e))) i) d (es f d) (es f.under (Expr.var 0))).both
      (((Test.lt z0 hl).both ((Test.le (two.pow (hl.sub (Expr.const 1))) v).both
        (Test.lt v (two.pow hl)))).both
      ((first_test (P:=fun e i => 0<attempt C B F (fst (z e)) (fst (r e)) (w e) i)
        t (Test.lt z0 done) (Test.lt z0 early)).both (Test.eq done y.succ))))
  intro n w z
  constructor
  · rintro ⟨d,t,h⟩
    exact ⟨pair d t,by simpa only [fst_pair,snd_pair] using h⟩
  rintro ⟨r,h⟩
  exact ⟨_,_,h⟩

theorem batch_success (h : Offers R C B n d) (p : Positive B) (tr : Tracks F R)
    (first : First (S (pair n q)) d) :
    Fits (batch C B F S) (Stream.beginAt n q (record C n))
      ((volume B n d).log2+1) (record C (n+d)) := by
  obtain ⟨w,lt,b,ok⟩ := h.code tr
  have good := (ok b).2 (Nat.le_refl b)
  obtain ⟨t,hit,early⟩ := firstWitness (P:=fun t => 0<replay C B F n d w (record C n) t)
    (i:=b) (by dsimp only; rw [good]; omega)
  have exact' := (ok t).1.resolve_left (Nat.ne_of_gt hit)
  refine ⟨w,d,t,Nat.lt_trans lt Nat.lt_log2_self,?_,?_,?_,?_⟩
  all_goals simp only [Stream.beginAt,Stream.pos,Stream.readout,attempt,fst_pair,snd_pair]
  · exact first
  · exact canonical (positive p _ _)
  · exact ⟨hit,fun ⟨j,lt',yes⟩ => early _ lt' yes⟩
  exact exact'

end
end BusyBeaver.PrefixClock.Menu

/-! ## Necessary product growth and equivalence -/

/-!
Two stopping rules give a uniform lower bound on every interval and a strict surcharge on a suffix of every large aligned interval.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {R S : Nat→Nat→Prop} {F : Nat→Nat→Nat} {U : Conditional}

theorem cost (c : Universal C) (u : Best U) (run : Processes R)
    (eb : Unary B) (p : Positive B) (es : Testable S) :
    ∃ b, ∀ n q d, Offers R C B n d → First (S (pair n q)) d →
      K U (record C n) (record C (n+d)) ≤ (volume B n d).log2 + 3*q.log2 + b := by
  obtain ⟨F,ef,tr⟩ := approximate run
  obtain ⟨b,go⟩ := u.compete (batch_decoder C eb ef es)
  obtain ⟨r,prep⟩ := Stream.setup c u
  refine ⟨b+r+1,?_⟩
  intro n q d acts first
  have := go (batch_success acts p tr first)
  have := prep n q (record C (n+d))
  omega

def savings (B : Nat→Nat) (x d : Nat) := volume B (fst x) d * 2^snd x ≤ 2^d

theorem savings_test (eb : Unary B) : Testable (savings B) := fun x d =>
  Test.le ((volume_expr eb (expr_fst x) d).mul ((Expr.const 2).pow (expr_snd x)))
    ((Expr.const 2).pow d)

theorem deficit (c : Universal C) (run : Processes R) (eb : Unary B) (p : Positive B) :
    ∃ q, ∀ n d, Offers R C B n d → d≤(volume B n d).log2+q := by
  obtain ⟨b,go⟩ := cost c library_best run eb p (savings_test eb)
  obtain ⟨r,low⟩ := lower C c library_best.toDecoder
  obtain ⟨q,big⟩ := Stream.large (b+r)
  refine ⟨q,?_⟩
  intro n d h
  apply Nat.le_of_not_lt
  intro cheap
  have hit : savings B (pair n q) d := by
    simp only [savings,fst_pair,snd_pair]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨j,yes,early⟩ := firstWitness hit
  have le : j≤d := Nat.le_of_not_gt (fun lt => early d lt hit)
  have high := go n q j (h.part (Nat.le_refl _) (by omega))
    ⟨yes,fun ⟨i,lt,good⟩ => early _ lt good⟩
  have small := low (i:=n) (j:=n+j) (library_best.spec _ _).1
  simp only [savings,fst_pair,snd_pair] at yes
  have pay := Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.log2_self_le (Nat.ne_of_gt (positive p n j)))) yes
  rw [←Nat.pow_add,Nat.pow_le_pow_iff_right (by decide : 1<2)] at pay
  omega

def boundary (x d : Nat) :=
  let m := 2^(snd x+2)
  (fst x/m+1)*m ≤ fst x+d

theorem boundary_test : Testable boundary := by
  intro _ _ x d
  have m := (Expr.const 2).pow ((expr_snd x).add (Expr.const 2))
  exact Test.le (((expr_fst x).div m).succ.mul m) ((expr_fst x).add d)

theorem boundary_at (j k d) (pd : 0<d) (small : d≤2^(k+2)) :
    First (boundary (pair (j*2^(k+2)+(2^(k+2)-d)) k)) d := by
  let m := 2^(k+2)
  have lt : m-d<m := Nat.sub_lt (Nat.two_pow_pos _) pd
  change d≤m at small
  have iff (i) : boundary (pair (j*m+(m-d)) k) i ↔ d≤i := by
    simp only [boundary,fst_pair,snd_pair]
    change ((j*m+(m-d))/m+1)*m≤j*m+(m-d)+i ↔ d≤i
    rw [pack_div _ _ lt,Nat.succ_mul]
    omega
  exact ⟨(iff d).mpr (Nat.le_refl _),fun ⟨i,lt,h⟩ => Nat.not_le_of_gt lt ((iff i).mp h)⟩

theorem expensive (c : Universal C) (run : Processes R) (eb : Unary B)
    (p : Positive B) (r : Nat) :
    ∃ k, ∀ j,
      let m := 2^(k+2)
      ∃ d, d≤m ∧ (Offers R C B (j*m+(m-d)) d → d+r < (volume B (j*m+(m-d)) d).log2) := by
  obtain ⟨b,high⟩ := log_excess c library_best
  obtain ⟨a,low⟩ := cost c library_best run eb p boundary_test
  obtain ⟨k,big⟩ := Stream.large (b+a+r)
  let m := 2^(k+2)
  have fit : 2^(k+1)≤m := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨k,?_⟩
  intro j
  obtain ⟨d,lo,hi,hard⟩ := high (j*m+m) k (by omega)
  have cap := Nat.le_trans hi fit
  refine ⟨d,cap,?_⟩
  intro acts
  have easy := low _ _ _ acts (boundary_at j k d (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo) cap)
  have eq : j*m+(m-d)+d=j*m+m := by omega
  rw [show j*m+m-d=j*m+(m-d) by omega] at hard
  rw [eq] at easy
  unfold m at *
  omega

end
end BusyBeaver.PrefixClock.Menu

/-!
Sharp characterization for computable menu sizes. A single fixed block length must give strictly more choices than a binary string throughout the schedule.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {R S : Nat→Nat→Prop} {F : Nat→Nat→Nat} {U : Conditional}

theorem log_add (p : Positive B) (n i j : Nat) :
    (volume B n i).log2 + (volume B (n+i) j).log2 ≤ (volume B n (i+j)).log2 := by
  apply (Nat.le_log2 (Nat.ne_of_gt (positive p n (i+j)))).mpr
  rw [Nat.pow_add,plus]
  exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt (positive p n i)))
    (Nat.log2_self_le (Nat.ne_of_gt (positive p (n+i) j)))

theorem blocks (c : Universal C) (run : Processes R) (eb : Unary B) (p : Positive B) :
    ∃ M, 0<M ∧ ∀ n, Offers R C B n M → M < (volume B n M).log2 := by
  obtain ⟨q,low⟩ := deficit c run eb p
  obtain ⟨k,high⟩ := expensive c run eb p (2*q)
  let m := 2^(k+2)
  have pm : 0<m := Nat.two_pow_pos _
  refine ⟨2*m,by omega,?_⟩
  intro n h
  let j := n/m+1
  have lo : n<j*m := (Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self _)
  have hi : j*m≤n+m := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  obtain ⟨d,cap,fee⟩ := high j
  change d≤m at cap
  have rich : d+2*q<(volume B (j*m+(m-d)) d).log2 := fee
    (h.part (by change n≤j*m+(m-d);omega) (by change j*m+(m-d)+d≤n+2*m;omega))
  let u := j*m+(m-d)-n
  let v := 2*m-u-d
  have sum : u+d+v=2*m := by unfold v u; omega
  have key : n+u=j*m+(m-d) := by unfold u;omega
  have paid := low n u (h.part (by omega) (by omega))
  have due := low (n+(u+d)) v (h.part (by omega) (by omega))
  have final := log_add p n (u+d) v
  have start := log_add p n u d
  rw [sum] at final
  rw [key] at start
  omega

theorem necessary (c : Universal C) (eb : Unary B) (p : Positive B) (h : Estimates C B) :
    Good B := by
  obtain ⟨R,run,ok⟩ := h
  obtain ⟨M,hm,high⟩ := blocks c run eb p
  refine ⟨M,hm,fun n => ?_⟩
  exact Nat.lt_of_lt_of_le ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (high n (ok n M)))
    (Nat.log2_self_le (Nat.ne_of_gt (positive p n M)))

theorem characterization (eb : Unary B) (p : Positive B) :
    (Good B ↔ ∃ C O, Optimal C O ∧ Predicts C B) ∧
    (Good B ↔ ∃ C, Universal C ∧ Estimates C B) := by
  have first : Good B ↔ ∃ C O, Optimal C O ∧ Predicts C B := by
    refine ⟨realize eb p,?_⟩
    rintro ⟨_,_,c,h⟩
    exact necessary c.universal eb p h.estimates
  refine ⟨first,?_,?_⟩
  · intro h
    obtain ⟨C,O,c,f⟩ := first.mp h
    exact ⟨C,c.universal,f.estimates⟩
  rintro ⟨C,c,h⟩
  exact necessary c eb p h

theorem binary (c : Universal C) (run : Processes R) :
    ∃ M, 0<M ∧ ∀ n, ∃ i, n≤i ∧ i<n+M ∧ ∀ w, w<2 → ∀ y,
      R (pair (pair i (record C i)) w) y → y<record C (i+1) := by
  obtain ⟨M,hm,high⟩ := blocks (B:=fun _ => 2) c run (fun _ => Expr.const 2)
    (fun _ => Nat.succ_pos 1)
  have eq (n d) : volume (fun _ => 2) n d=2^d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [grow,ih,Nat.pow_succ]
  refine ⟨M,hm,?_⟩
  intro n
  apply byContradiction
  intro failure
  have bound : (volume (fun _ => 2) n M).log2=M := by
    rw [eq]
    exact block_log (Nat.le_refl _) (by rw [Nat.pow_succ];have := Nat.two_pow_pos M;omega)
  apply Nat.not_lt_of_ge (Nat.le_of_eq bound)
  apply high n
  intro i lo hi
  apply byContradiction
  intro no
  exact failure ⟨i,lo,hi,fun w lt y h => Nat.lt_of_not_ge fun ge => no ⟨w,lt,y,h,ge⟩⟩

theorem three_is_least :
    (∀ C, Universal C → ¬Estimates C (fun _ => 2)) ∧
    (∃ D O, Optimal D O ∧ Predicts D (fun _ => 3)) := by
  refine ⟨?_,ternary⟩
  rintro C c ⟨R,run,h⟩
  obtain ⟨M,_,fail⟩ := binary c run
  obtain ⟨i,lo,hi,no⟩ := fail 0
  obtain ⟨w,lt,y,f,b⟩ := h 0 M i lo hi
  exact Nat.not_lt_of_ge b (no _ lt _ f)

end
end BusyBeaver.PrefixClock.Menu

#print axioms BusyBeaver.PrefixClock.Menu.batch_decoder

#print axioms BusyBeaver.PrefixClock.Menu.blocks

#print axioms BusyBeaver.PrefixClock.Menu.characterization

#print axioms BusyBeaver.PrefixClock.Menu.binary

#print axioms BusyBeaver.PrefixClock.Menu.three_is_least
