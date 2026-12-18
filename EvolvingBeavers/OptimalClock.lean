import EvolvingBeavers.ConstantAdvice

/-!
# An explicit optimal clock

Compile effective tests to finite tables. Enumerate all candidate
descriptions, then filter to enforce prefix freedom. The clock uses
the first certificate as its time, including the computation length
of a binary Turing machine checking the witness.
-/

/-! ## A table index for every enumerable relation -/

namespace BusyBeaver.Introspective.Code
open Merging

theorem realize_digits (size b : Nat) (v : Nat → Nat)
    (fit : ∀ i < size, v i < b) :
    ∃ code < b^size, ∀ i < size, digit b code i = v i := by
  induction size generalizing v with
  | zero => exact ⟨0,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ size ih =>
    obtain ⟨a,ha,digits⟩ := ih (fun i => v (i+1)) (fun i hi => fit _ (by omega))
    let code := a*b + v 0
    have lo : a*b ≤ code := Nat.le_add_right _ _
    have hi : code < (a+1)*b := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (fit 0 (by omega)) _
    have eq : code / b = a := Nat.div_eq_of_lt_le lo hi
    refine ⟨code,?_,?_⟩
    · rw [Nat.pow_succ]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right b ha)
    · intro i h
      cases i with
      | zero =>
        simp only [digit,Nat.pow_zero,Nat.div_one,Nat.mod_eq_sub_div_mul,eq]
        dsimp [code]
        omega
      | succ i =>
        rw [digit,Nat.pow_succ,Nat.mul_comm (b^i),←Nat.div_div_eq_div_mul,eq]
        exact digits i (by omega)

private def radix (n : Nat) := 4*n+1
private def cap (n : Nat) := radix n ^ (2*n)

def instruction (n a : Nat) : Option (Fin n × Bool × Bool) :=
  if h : a < 4*n then some (⟨a/4,by omega⟩,decide (a%2=1),decide (2≤a%4)) else none

def codedMachine (n code : Nat) : Machine n := fun q b =>
  instruction n (digit (radix n) code (2*q.val+b.toNat))

def codeAct : Option (Fin n × Bool × Bool) → Nat
  | none => 4*n
  | some (q,w,d) => 4*q.val + 2*d.toNat + w.toNat

theorem codeAct_spec (a : Option (Fin n × Bool × Bool)) :
    codeAct a < radix n ∧ instruction n (codeAct a) = a := by
  cases a with
  | none => simp [codeAct,instruction,radix]
  | some a =>
    obtain ⟨q,w,d⟩ := a
    have h := q.isLt
    cases w <;> cases d <;> simp [codeAct,instruction,radix,Fin.ext_iff] <;> omega

theorem coded_complete (M : Machine n) :
    ∃ code < (4*n+1)^(2*n), codedMachine n code = M := by
  let v (i : Nat) := if hi : i/2<n then codeAct (M ⟨i/2,hi⟩ (decide (i%2=1))) else 0
  have bound (i : Nat) (hi : i<2*n) : v i < radix n := by
    rw [show v i = codeAct (M ⟨i/2,by omega⟩ (decide (i%2=1))) by
      simp [v,show i/2<n by omega]]
    exact (codeAct_spec _).1
  obtain ⟨code,small,h⟩ := realize_digits (2*n) (radix n) v bound
  refine ⟨code,small,?_⟩
  funext q b
  have inside : 2*q.val+b.toNat < 2*n := by cases b <;> simp <;> omega
  have get : v (2*q.val+b.toNat) = codeAct (M q b) := by
    rw [show v (2*q.val+b.toNat) =
      codeAct (M ⟨(2*q.val+b.toNat)/2,by omega⟩ (decide ((2*q.val+b.toNat)%2=1))) by
      simp [v,show (2*q.val+b.toNat)/2 < n by omega]]
    have a : (⟨(2*q.val+b.toNat)/2,by omega⟩ : Fin n) = q := by
      apply Fin.ext
      cases b <;> simp <;> omega
    have c : decide ((2*q.val+b.toNat)%2=1) = b := by
      cases b <;> simp <;> omega
    rw [a,c]
  rw [codedMachine,h _ inside,get]
  exact (codeAct_spec _).2

theorem expr_digit : Ternary digit := fun hb hx hi => (hx.div (hb.pow hi)).mod hb

end BusyBeaver.Introspective.Code
namespace BusyBeaver.Unused.Delay.Encoding.TraceTest
open Introspective.Code Merging
variable {n : Nat}

/-- The numerical snapshot encodes a state and two finite half-tapes. -/
def pack (q l r : Nat) := pair q (pair l r)
def save (v : View n) := pack v.state.val v.left v.right

noncomputable def scan (x : Nat) := 2*fst x+snd (snd x)%2

noncomputable def side (d : Bool) (x : Nat) :=
  if d then snd (snd x)/2%2 else fst (snd x)%2

def jump (a l r : Nat) :=
  if 2 ≤ a%4 then pack (a/4) (2*l+a%2) (r/2)
  else pack (a/4) (l/2) (2*(2*(r/2)+a%2)+l%2)

noncomputable def next (n c x : Nat) :=
  jump (digit (4*n+1) c (scan x)) (fst (snd x)) (snd (snd x))

noncomputable def run (n c : Nat) := fold (pack 0 0 0) (fun _ x => next n c x)

theorem low (x : Nat) : (x.testBit 0).toNat=x%2 := by
  simp only [Nat.testBit_zero]
  by_cases h : x%2=1 <;> simp [h] <;> omega

theorem jump_spec (v : View n) (a : Nat) (y : Fin n × Bool × Bool)
    (h : instruction n a=some y) : jump a v.left v.right=save (v.move y) := by
  unfold instruction at h
  split at h
  · cases h
    have b : (decide (a%2=1)).toNat=a%2 := by
      simpa only [Nat.testBit_zero] using low a
    have l : (decide (v.left%2=1)).toNat=v.left%2 := by
      simpa only [Nat.testBit_zero] using low v.left
    by_cases d : 2≤a%4 <;> simp [jump,save,View.move,d,push,b,l]
  contradiction

theorem expr_pack : Ternary pack := fun q l r => expr_pair q (expr_pair l r)

theorem expr_scan : Unary scan := fun x =>
  ((Expr.const 2).mul (expr_fst x)).add ((expr_snd (expr_snd x)).mod (Expr.const 2))

theorem expr_side (d : Bool) : Unary (side d) := by
  intro x h
  cases d
  · exact (expr_fst (expr_snd h)).mod (Expr.const 2)
  · exact ((expr_snd (expr_snd h)).div (Expr.const 2)).mod (Expr.const 2)

theorem expr_jump : Ternary jump := by
  intro a l r ha hl hr
  have two := Expr.const 2
  have four := Expr.const 4
  have target := ha.div four
  have write := ha.mod two
  have rest := hr.div two
  exact (Test.le two (ha.mod four)).ite
    (expr_pack target ((two.mul hl).add write) rest)
    (expr_pack target (hl.div two) ((two.mul ((two.mul rest).add write)).add (hl.mod two)))

theorem expr_next : Ternary next := by
  intro n c x h g j
  exact expr_jump (expr_digit ((Expr.const 4).mul h).succ g (expr_scan j))
    (expr_fst (expr_snd j)) (expr_snd (expr_snd j))

end BusyBeaver.Unused.Delay.Encoding.TraceTest

namespace BusyBeaver.Introspective.Code.JumpProcess
noncomputable section
open Merging
namespace Interpreter
open Unused.Delay.Encoding.TraceTest

private def finished (n c x : Nat) := 4*n ≤ digit (4*n+1) c (scan x)

private theorem finished_test {n c x : Env → Nat} (hn : Expr n) (hc : Expr c) (hx : Expr x) :
    Test (fun e => finished (n e) (c e) (x e)) := by
  have k := (Expr.const 4).mul hn
  exact Test.le k (expr_digit k.succ hc (expr_scan hx))

private theorem at_state (n c : Nat) (v : View n) :
    finished n c (save v) ↔ tick (codedMachine n c) v=none := by
  unfold finished
  have idx : scan (save v) = 2*v.state.val+v.scan.toNat := by
    simp only [scan,save,pack,fst_pair,snd_pair,View.scan,low]
  rw [idx,tick,codedMachine]
  let d := digit (4*n+1) c (2*v.state.val+v.scan.toNat)
  change 4*n ≤ d ↔ (instruction n d).map v.move = none
  by_cases h : d < 4*n <;> simp [instruction,h] <;> omega

private theorem next_state {n c : Nat} {v z : View n}
    (h : tick (codedMachine n c) v=some z) :
    next n c (save v)=save z := by
  have idx : scan (save v) = 2*v.state.val+v.scan.toNat := by
    simp only [scan,save,pack,fst_pair,snd_pair,View.scan,low]
  rw [next,idx]
  simp only [save,pack,fst_pair,snd_pair]
  cases act : codedMachine n c v.state v.scan with
  | none => simp [tick,act] at h
  | some a =>
    have eq : v.move a=z := by simpa [tick,act] using h
    subst z
    exact jump_spec v _ a act

private def trace (n c v : Nat) := fold v (fun _ a => next n c a)

private theorem move (n c v k : Nat) :
    trace n c v (k+1)=trace n c (next n c v) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (next n c) ih

private theorem timing {n c t : Nat} {v : View n}
    (r : Ends (codedMachine n c) v t) :
    ∃ j, finished n c (trace n c (save v) j) ∧
      (∀ i < j, ¬finished n c (trace n c (save v) i)) ∧ j+1=t := by
  induction r with
  | halt h => exact ⟨0,(at_state _ _ _).mpr h,fun _ hi => (Nat.not_lt_zero _ hi).elim,rfl⟩
  | @next v z t h _ ih =>
    obtain ⟨j,ok,early,eq⟩ := ih
    refine ⟨j+1,?_,?_,by omega⟩
    · rwa [move,next_state h]
    · intro i lt
      cases i with
      | zero =>
        intro bad
        have incompatible := (at_state n c v).mp bad
        rw [h] at incompatible
        contradiction
      | succ i =>
        rw [move,next_state h]
        exact early i (by omega)

private theorem trace_expr {n c v k : Env → Nat}
    (hn : Expr n) (hc : Expr c) (hv : Expr v) (hk : Expr k) :
    Expr (fun e => trace (n e) (c e) (v e) (k e)) :=
  hv.recursor hk (step:=fun e _ a => next (n e) (c e) a)
    (expr_next hn.under hc.under (Expr.var 1))

/-- Unary input used by the compiled program interface. -/
theorem unary_input : Unary (fun a => field a 0) := by
  intro a ha
  apply (Expr.const 0).recursor ha (step:=fun _ _ i => 2*i+1)
    (((Expr.const 2).mul (Expr.var 1)).succ) |>.congr
  intro e
  induction a e with
  | zero => rfl
  | succ i ih => rw [fold,ih]; rfl

private theorem of_timing {n c : Nat} (v : View n) (j : Nat)
    (last : finished n c (trace n c (save v) j))
    (early : ∀ i < j, ¬finished n c (trace n c (save v) i)) :
    Ends (codedMachine n c) v (j+1) := by
  induction j generalizing v with
  | zero => exact .halt ((at_state _ _ v).mp last)
  | succ j ih =>
    cases step : tick (codedMachine n c) v with
    | none => exact (early 0 (Nat.succ_pos _) ((at_state _ _ _).mpr step)).elim
    | some z =>
      refine .next step (ih z ?_ ?_)
      · rwa [move,next_state step] at last
      · intro i lt
        have h := early (i+1) (by omega)
        rwa [move,next_state step] at h

/-- Exact timing, including the final halting query, on a specified
initial left half-tape. -/
def Reads (n c l t : Nat) :=
  ∃ h : 0<n, Ends (codedMachine n c) ⟨⟨0,h⟩,l,0⟩ t

private theorem reads_iff (n c l t : Nat) :
    Reads n c l t ↔ 0<n ∧ 0<t ∧
      finished n c (trace n c (pack 0 l 0) (t-1)) ∧
      ¬∃ i < t-1, finished n c (trace n c (pack 0 l 0) i) := by
  constructor
  · rintro ⟨hn,run⟩
    obtain ⟨j,ok,before,rfl⟩ := timing run
    simp only [save] at ok before
    exact ⟨hn,Nat.succ_pos _,ok,fun ⟨i,lt,yes⟩ => before i lt yes⟩
  · rintro ⟨hn,ht,last,prior⟩
    refine ⟨hn,?_⟩
    have r := of_timing (c:=c) (n:=n) ⟨⟨0,hn⟩,l,0⟩ (t-1) last
      (fun i lt yes => prior ⟨i,lt,yes⟩)
    rwa [Nat.sub_add_cancel ht] at r

theorem test_reads {n c l t : Env → Nat} (hn : Expr n) (hc : Expr c)
    (hl : Expr l) (ht : Expr t) : Test (fun e => Reads (n e) (c e) (l e) (t e)) := by
  have v := expr_pack (Expr.const 0) hl (Expr.const 0)
  have done := finished_test hn hc (trace_expr hn hc v ht.pred)
  have prior := Test.exists_lt ht.pred (p:=fun e i => finished (n e) (c e)
    (trace (n e) (c e) (pack 0 (l e) 0) i))
    (finished_test hn.under hc.under (trace_expr hn.under hc.under v.under (Expr.var 0)))
  exact ((Test.lt (Expr.const 0) hn).both
    ((Test.lt (Expr.const 0) ht).both (done.both prior.neg))).congr
    (fun _ => (reads_iff _ _ _ _).symm)

end Interpreter
end
end BusyBeaver.Introspective.Code.JumpProcess

/-!
Compile any effective test into a two-symbol table which halts
exactly on the accepting inputs. Consequently one fixed test
suffices to enumerate all enumerable descriptions, with an index.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

open Merging Introspective JumpProcess

private theorem pass {M : Machine n} {u v : View n} (r : Route M u v) :
    (∃ t, Ends M u t) ↔ (∃ t, Ends M v t) := by
  constructor
  · induction r with
    | refl => exact id
    | @next x y z step _ ih =>
      rintro ⟨_,run⟩
      cases run with
      | halt h => simp [step] at h
      | next h g =>
        rw [step] at h
        cases h
        exact ih ⟨_,g⟩
  · rintro ⟨t,run⟩
    obtain ⟨u,_,h⟩ := r.run _ run
    exact ⟨u,h⟩

private def gate : Ports 2 := fun i b =>
  if i=0 then some (none,false,false)
  else if b then none else some (some 1,false,true)

private theorem enter (p : Program) (x : Nat) :
    tick (link p 1 gate) ⟨0,x,0⟩ =
      some (facing (label p none) x) := by
  have first : (0 : Fin (2+Introspective.Code.width p+1)) = label p (some (0:Fin 2)) := by
    exact Fin.ext (show 0=min 0 (2+Introspective.Code.width p) from (Nat.min_eq_left (Nat.zero_le _)).symm)
  rw [tick,first]
  simp [link_action,gate,View.move,facing,push]

private theorem accept (p : Program) (r : Nat) :
    Ends (link p 1 gate) (facing (label p (some 1)) (field 1 r)) 1 := by
  apply Ends.halt
  simp only [tick,facing,View.scan,push_zero,link_action]
  rw [show (field 1 r).testBit 0 = true from push_zero true _]
  rfl

private theorem reject (p : Program) (l : Nat) (t : Nat) :
    ¬Ends (link p 1 gate) ⟨label p (some 1),l,0⟩ t := by
  have step (z : Nat) : tick (link p 1 gate) ⟨label p (some 1),z,0⟩ =
      some ⟨label p (some 1),push false z,0⟩ := by
    simp [tick,link_action,gate,View.scan,View.move]
  induction t generalizing l with
  | zero => intro h; cases h
  | succ t ih =>
    intro h
    cases h with
    | halt h => simp [step] at h
    | next h rest =>
      rw [step] at h
      cases h
      exact ih _ rest

theorem realize {P : Nat → Prop} (hp : ∀ {a}, Expr a → Test (fun e => P (a e))) :
    ∃ n c, ∀ a, P a ↔ ∃ t, Interpreter.Reads n c (field a 0) t := by
  obtain ⟨p,computes⟩ := computes_of_expr (f:=fun x => flag (P x)) (fun h => hp h)
  obtain ⟨c,_,same⟩ := coded_complete (link p 1 gate)
  refine ⟨2+Introspective.Code.width p+1,c,fun a => ?_⟩
  obtain ⟨r,run⟩ := computes a (flag (P a)) rfl
  have path := Route.next (enter p (field a 0)) (link_route run 1 gate)
  unfold Interpreter.Reads
  rw [same]
  constructor
  · intro yes
    rw [flag_true yes] at path
    obtain ⟨t,endt⟩ := (pass path).mpr ⟨_,accept p r⟩
    exact ⟨t,Nat.succ_pos _,endt⟩
  · rintro ⟨t,_,endT⟩
    apply Classical.byContradiction
    intro no
    rw [flag_false no] at path
    obtain ⟨u,finish⟩ := (pass path).mp ⟨t,endT⟩
    simp only [facing,field,show ones 0 (z r) = push false r from rfl,push_zero] at finish
    exact reject p _ _ finish

/-- At the given index, word, output and witness, the table accepts
at the given step. No functionality hypothesis is used here. -/
def confirms (e n w x v u : Nat) : Prop :=
  Interpreter.Reads (fst e) (snd e) (field (pair n (pair w (pair x v))) 0) u

theorem confirms_test {e n w x v u : Env → Nat} (a : Expr e) (b : Expr n)
    (c : Expr w) (d : Expr x) (g : Expr v) (h : Expr u) :
    Test (fun i => confirms (e i) (n i) (w i) (x i) (v i) (u i)) :=
  Interpreter.test_reads (expr_fst a) (expr_snd a)
    (Interpreter.unary_input (expr_pair b (expr_pair c (expr_pair d g)))) h

theorem table_index {P : Language} (test : Enumerable P) :
    ∃ e, ∀ n w x, P n w x ↔ ∃ v u, confirms e n w x v u := by
  obtain ⟨W,check,iff⟩ := test
  let Q := fun a => W (fst a) (fst (snd a)) (fst (snd (snd a))) (snd (snd (snd a)))
  have h : ∀ {a}, Expr a → Test (fun i => Q (a i)) :=
    fun h => check (expr_fst h) (expr_fst (expr_snd h))
      (expr_fst (expr_snd (expr_snd h))) (expr_snd (expr_snd (expr_snd h)))
  obtain ⟨m,c,spec⟩ := realize h
  refine ⟨pair m c,fun n w x => ?_⟩
  rw [iff]
  apply exists_congr
  intro v
  simpa only [Q,confirms,fst_pair,snd_pair] using spec (pair n (pair w (pair x v)))

end
end BusyBeaver.PrefixClock

/-! ## Prefix-free enumeration and its optimality proof -/

/-!
Make every source prefix-free. A candidate is issued only if no
earlier candidate (even one refused) was in conflict. This
conservative rule preserves every already prefix-free source.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

def len (t : Nat) := fst (snd t)
def labelOf (t : Nat) := fst (snd (snd t))
def raw (e t : Nat) :=
  labelOf t < 2^(len t) ∧
  confirms e (len t) (labelOf t) (fst t) (fst (snd (snd (snd t)))) (snd (snd (snd (snd t))))
def earlier (s t : Nat) := Before (len s) (labelOf s) (len t) (labelOf t)
def issued (e t : Nat) :=
  raw e t ∧ ¬∃ s<t, raw e s ∧ ¬earlier s t ∧ ¬earlier t s

theorem len_expr : Unary len := fun t => expr_fst (expr_snd t)
theorem label_expr : Unary labelOf := fun t => expr_fst (expr_snd (expr_snd t))

theorem raw_test : Testable raw := by
  intro e t a b
  have g := expr_snd (expr_snd (expr_snd b))
  exact (Test.lt (label_expr b) ((Expr.const 2).pow (len_expr b))).both
    (confirms_test a (len_expr b) (label_expr b) (expr_fst b) (expr_fst g) (expr_snd g))

theorem earlier_test : Testable earlier := fun s t =>
  Test.le ((label_expr s).succ.mul ((Expr.const 2).pow (len_expr t)))
    ((label_expr t).mul ((Expr.const 2).pow (len_expr s)))

theorem issued_test : Testable issued := by
  intro e t a b
  exact (raw_test a b).both (Test.exists_lt b
    (p:=fun i s => raw (e i) s ∧ ¬earlier s (t i) ∧ ¬earlier (t i) s)
    ((raw_test a.under (Expr.var 0)).both
      ((earlier_test (Expr.var 0) b.under).neg.both
      (earlier_test b.under (Expr.var 0)).neg))).neg

theorem apart_issued (h : issued e t) (a : issued e s) (lt : s<t) :
    earlier s t ∨ earlier t s := by
  by_cases b : earlier s t
  · exact .inl b
  exact .inr (Classical.byContradiction fun g => h.2 ⟨s,lt,a.1,b,g⟩)

theorem source_index {P : Language} (pre : Prefix P) (ok : Enumerable P) :
    ∃ e, ∀ n w x, P n w x ↔ ∃ t, issued e t ∧ len t=n ∧ labelOf t=w ∧ fst t=x := by
  obtain ⟨e,source⟩ := table_index ok
  have valid {t : Nat} (yes : raw e t) : P (len t) (labelOf t) (fst t) :=
    (source _ _ _).mpr ⟨_,_,yes.2⟩
  refine ⟨e,fun n w x => ?_⟩
  constructor
  · intro h
    obtain ⟨v,u,yes⟩ := (source _ _ _).mp h
    let T t := raw e t ∧ len t=n ∧ labelOf t=w ∧ fst t=x
    have a : T (pair x (pair n (pair w (pair v u)))) := by
      simpa only [T,raw,len,labelOf,fst_pair,snd_pair,and_true] using And.intro (pre.fits h) yes
    obtain ⟨t,⟨candidate,matchWord⟩,early⟩ := JumpProcess.firstWitness (P:=T) a
    refine ⟨t,⟨candidate,?_⟩,matchWord⟩
    rintro ⟨s,lt,other,left,right⟩
    rcases pre.free (valid other) (valid candidate) with same|l|r
    · exact early s lt ⟨other,same.1.trans matchWord.1,same.2.1.trans matchWord.2.1,
        same.2.2.trans matchWord.2.2⟩
    · exact left l
    exact right r
  rintro ⟨t,hit,rfl,rfl,rfl⟩
  exact valid hit.1

end
end BusyBeaver.PrefixClock

/-!
An explicit optimal example. Its abstract halt time is the encoded
first certificate, which includes both the output length and a real
machine's execution on the search witness. A fixed tag for the source
gives a uniform additive compiler overhead.
-/

namespace BusyBeaver.PrefixClock
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}

def certified (l z t : Nat) : Prop :=
  len t<l ∧ tag (len t) (labelOf t)=z ∧ issued (l-(len t+1)) t

theorem certified_test : Effective certified := fun l z t =>
  (Test.lt (len_expr t) l).both
    ((Test.eq (((Expr.const 2).pow (len_expr t)).add (label_expr t)) z).both
    (issued_test (l.sub (len_expr t).succ) t))

theorem certified_iff : certified l z t ↔
    ∃ e, issued e t ∧ span e (len t)=l ∧ tag (len t) (labelOf t)=z := by
  constructor
  · rintro ⟨lt,rfl,h⟩
    exact ⟨_,h,by unfold span; omega,rfl⟩
  rintro ⟨e,h,rfl,rfl⟩
  unfold certified span
  rw [show len t+(e+1)-(len t+1)=e by omega]
  exact ⟨by omega,rfl,h⟩

theorem certified_prefix : Prefix certified := by
  constructor
  · intro l z t h
    obtain ⟨e,hit,rfl,rfl⟩ := certified_iff.mp h
    exact tag_fits _ hit.1.1
  intro l z t k w s a b
  obtain ⟨e,p,rfl,rfl⟩ := certified_iff.mp a
  obtain ⟨f,q,rfl,rfl⟩ := certified_iff.mp b
  rcases Nat.lt_trichotomy f e with h|rfl|h
  · exact .inr (.inl (different h p.1.1 _ _))
  · rcases Nat.lt_trichotomy t s with lt|rfl|lt
    · exact .inr ((apart_issued q p lt).imp (tagged _) (tagged _))
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr ((apart_issued p q lt).symm.imp (tagged _) (tagged _))
  exact .inr (.inr (different h q.1.1 _ _))

def reference : Clock := ⟨certified,certified_prefix,certified_test⟩
def prints (l z x : Nat) := ∃ t, certified l z t ∧ fst t=x

theorem prints_enumerable : Enumerable prints :=
  ⟨fun l z x t => certified l z t ∧ fst t=x,
    fun l z x t => (certified_test l z t).both (Test.eq (expr_fst t) x),fun _ _ _ => Iff.rfl⟩

theorem reference_optimal : Optimal reference prints := by
  constructor
  · constructor
    · rintro _ _ _ ⟨t,h,_⟩
      exact certified_prefix.fits h
    rintro _ _ _ _ _ _ ⟨t,h,rfl⟩ ⟨s,g,rfl⟩
    rcases certified_prefix.free h g with same|apart
    · exact .inl ⟨same.1,same.2.1,congrArg fst same.2.2⟩
    exact .inr apart
  · rintro _ _ _ ⟨t,h,rfl⟩
    exact ⟨t,h,Nat.sub_le _ _⟩
  intro P pre test
  obtain ⟨e,spec⟩ := source_index pre test
  refine ⟨e+1,?_⟩
  intro n w x h
  obtain ⟨t,yes,rfl,rfl,rfl⟩ := (spec _ _ _).mp h
  exact ⟨_,Nat.le_refl _,_,t,certified_iff.mpr ⟨e,yes,rfl,rfl⟩,rfl⟩

theorem reference_universal : Universal reference := reference_optimal.universal

end
end BusyBeaver.PrefixClock

#print axioms BusyBeaver.PrefixClock.table_index

#print axioms BusyBeaver.PrefixClock.source_index

#print axioms BusyBeaver.PrefixClock.reference_optimal

#print axioms BusyBeaver.PrefixClock.reference_universal
