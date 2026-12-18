import EvolvingBeavers.AdviceSeries

/-!
# The average cost of separate one-step advice exceeds one bit

Each prediction has the current index and record as auxiliary inputs,
and can aim at any upper bound. A single fixed conditional prefix
decoder is used at every step. Messages can be chosen noncomputably
and the decoder can be partial.

See Stream.strict_rate for the uniform lower bound and Stream.one_bit
for an obstruction in every sufficiently long interval.
-/

/-!
Composition of two conditional prefix decoders. The intermediate
result can be retained at no extra variable cost.
-/

namespace BusyBeaver.PrefixClock.Information
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A B U : Conditional}

def sequence (A B : Conditional) : Conditional := fun x => joint (A x) B

private abbrev Check := Nat → Nat → Nat → Nat → Prop
private def verify (W V : Check) (n w z t : Nat) : Prop :=
  let l := fst t
  let r := snd t
  let a := fst l
  let u := fst (snd l)
  let b := fst r
  let v := fst (snd r)
  let x := fst z
  let y := snd (snd z)
  let m := fst (snd z)
  W a u (pair x y) (snd (snd l)) ∧ V b v (pair y m) (snd (snd r)) ∧
    a+b=n ∧ cat u b v=w ∧ pair m y=snd z

theorem sequence_decoder (p : Decoder A) (q : Decoder B) :
    Decoder (sequence A B) := by
  refine ⟨fun x => joint_prefix (p.prefixAt x) q,?_⟩
  obtain ⟨W,hw,pw⟩ := p.runs
  obtain ⟨V,hv,qv⟩ := q.runs
  have first (a u x y) : A x a u y ↔ ∃ c, W a u (pair x y) c := by
    simpa only [fst_pair,snd_pair] using pw a u (pair x y)
  have last (b v y m) : B y b v m ↔ ∃ c, V b v (pair y m) c := by
    simpa only [fst_pair,snd_pair] using qv b v (pair y m)
  refine ⟨verify W V,?_,?_⟩
  · intro n w z t hn hz hy ht
    have l := expr_fst ht
    have r := expr_snd ht
    have a := expr_fst l
    have b := expr_fst r
    have u := expr_fst (expr_snd l)
    have v := expr_fst (expr_snd r)
    have x := expr_fst hy
    have y := expr_snd (expr_snd hy)
    have m := expr_fst (expr_snd hy)
    have c := (u.mul ((Expr.const 2).pow b)).add v
    exact (hw a u (expr_pair x y) (expr_snd (expr_snd l))).both
      ((hv b v (expr_pair y m) (expr_snd (expr_snd r))).both
      ((Test.eq (a.add b) hn).both ((Test.eq c hz).both
        (Test.eq (expr_pair m y) (expr_snd hy)))))
  intro n w z
  constructor
  · rintro ⟨a,u,b,v,y,m,h,i,rfl,rfl,zy⟩
    obtain ⟨f,g⟩ := (first _ _ _ _).mp h
    obtain ⟨l,k⟩ := (last _ _ _ _).mp i
    refine ⟨pair (pair a (pair u f)) (pair b (pair v l)),?_⟩
    simp only [verify,←zy,fst_pair,snd_pair,g,k,and_self]
  rintro ⟨t,h,i,a,b,c⟩
  exact ⟨_,_,_,_,_,_,(first _ _ _ _).mpr ⟨_,h⟩,(last _ _ _ _).mpr ⟨_,i⟩,a,b,c⟩

theorem Best.two (p : Best U) :
    ∃ c, ∀ x y z, K U x (pair z y)≤K U x y+K U y z+c := by
  obtain ⟨c,go⟩ := p.compete (sequence_decoder p.toDecoder p.toDecoder)
  refine ⟨c,fun x y z => ?_⟩
  obtain ⟨w,h⟩ := (p.spec x y).1
  obtain ⟨v,r⟩ := (p.spec y z).1
  exact go ⟨_,joint_intro h r⟩

theorem Best.triangle (p : Best U) :
    ∃ c, ∀ x y z, K U x z≤K U x y+K U y z+c := by
  obtain ⟨c,h⟩ := p.two
  obtain ⟨d,k⟩ := p.post (f:=fun _ z => fst z) (fun _ z => expr_fst z)
  refine ⟨c+d,fun x y z => ?_⟩
  have a := k x (pair z y)
  rw [fst_pair] at a
  have := h x y z
  omega

end
end BusyBeaver.PrefixClock.Information

/-! ## Reading a stream of messages up to a first stopping event -/

/-!
Read successive prefix messages up to the first stopping event. The running state can use both a decoded value and the length of the message that produced it.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

/-- The test S is evaluated at the current state before reading any more bits. -/
inductive Until (A : Conditional) (S : Nat→Nat→Prop) (F : Nat→Nat→Nat→Nat) : Conditional where
  | stop {x} (done : S x 0) : Until A S F x 0 0 x
  | step {x a u y b v z} (again : ¬S x 0) (run : A x a u y)
      (tail : Until A S F (F x a y) b v z) : Until A S F x (a+b) (cat u b v) z

theorem Until.fits (h : Until A S F x n w y) (p : Decoder A) : w<2^n := by
  induction h with
  | stop => decide
  | step again run tail ih => exact cat_fits ((p.prefixAt _).fits run) ih

theorem Until.free (h : Until A S F x n w y) (p : Decoder A)
    (other : Until A S F x m v z) :
    (n=m ∧ w=v ∧ y=z) ∨ Before n w m v ∨ Before m v n w := by
  induction h generalizing m v z with
  | stop done =>
    cases other with
    | stop => exact .inl ⟨rfl,rfl,rfl⟩
    | step no => exact False.elim (no done)
  | step again run tail ih =>
    cases other with
    | stop done => exact False.elim (again done)
    | step _ second rest =>
      rcases (p.prefixAt _).free run second with ⟨rfl,rfl,rfl⟩|lt|gt
      · rcases ih rest with ⟨rfl,rfl,rfl⟩|lt|gt
        · exact .inl ⟨rfl,rfl,rfl⟩
        · exact .inr (.inl (cat_tail _ _ lt))
        exact .inr (.inr (cat_tail _ _ gt))
      · exact .inr (.inl (cat_head lt (tail.fits p) _ _))
      exact .inr (.inr (cat_head gt (rest.fits p) _ _))

theorem until_prefix (p : Decoder A) (S F x) : Prefix (Until A S F x) :=
  ⟨fun _ _ _ h => h.fits p,fun _ _ _ _ _ _ h => h.free p⟩

end
end BusyBeaver.PrefixClock.Information.Stream

/-!
A finite certificate stores the current state, remaining message and one computation witness per step.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

def state (t : Nat) := fst (fst t)
def width (t : Nat) := fst (snd (fst t))
def word (t : Nat) := snd (snd (fst t))
def rest (t : Nat) := snd (snd t)
def row (t : Nat) := fold t (fun _ v => rest v)
def node (x n w c t : Nat) := pair (pair x (pair n w)) (pair c t)
def proof (t : Nat) := fst (snd t)

theorem row_succ (t i : Nat) : row t (i+1)=row (rest t) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg rest ih

def valid (W : Nat→Nat→Nat→Nat→Prop) (S : Nat→Nat→Prop) (F : Nat→Nat→Nat→Nat)
    (t : Nat) :=
  let a := fst (proof t)
  let u := fst (snd (proof t))
  let y := fst (snd (snd (proof t)))
  let c := snd (snd (snd (proof t)))
  let r := rest t
  ¬S (state t) 0 ∧ W a u (pair (state t) y) c ∧ F (state t) a y=state r ∧
    a+width r=width t ∧ cat u (width r) (word r)=word t

def final (S : Nat→Nat→Prop) (t z : Nat) :=
  S (state t) 0 ∧ width t=0 ∧ word t=0 ∧ state t=z

def trace (W : Nat→Nat→Nat→Nat→Prop) (S : Nat→Nat→Prop) (F : Nat→Nat→Nat→Nat)
    (n w z c : Nat) :=
  let k := fst c
  let t := snd c
  state t=fst z ∧ width t=n ∧ word t=w ∧ final S (row t k) (snd z) ∧
    ¬∃ i<k, ¬valid W S F (row t i)

def Describes (W : Nat→Nat→Nat→Nat→Prop) (A : Conditional) :=
  ∀ n w x y, A x n w y ↔ ∃ c, W n w (pair x y) c

theorem Until.history (run : Until A S F x n w z) (desc : Describes W A) :
    ∃ t k, state t=x ∧ width t=n ∧ word t=w ∧ final S (row t k) z ∧
      ∀ i, i<k → valid W S F (row t i) := by
  induction run with
  | @stop x done =>
    refine ⟨node x 0 0 0 0,0,?_⟩
    simp [node,state,width,word,final,row,fold,done]
  | @step x a u y b v z again run tail ih =>
    obtain ⟨t,k,sx,nb,wv,last,ok⟩ := ih
    obtain ⟨c,cert⟩ := (desc _ _ _ _).mp run
    let q := node x (a+b) (cat u b v) (pair a (pair u (pair y c))) t
    have sr : rest q=t := by simp [q,node,rest]
    refine ⟨q,k+1,by simp [state,q,node],by simp [width,q,node],by simp [word,q,node],?_,?_⟩
    · rwa [row_succ,sr]
    intro i hi
    cases i with
    | zero =>
      change valid W S F q
      simp only [valid,sr,sx,nb,wv]
      simp [q,node,state,width,word,proof,again,cert]
    | succ i =>
      rw [row_succ,sr]
      exact ok _ (by omega)

theorem of_history (desc : Describes W A) (last : final S (row t k) z)
    (ok : ∀ i, i<k → valid W S F (row t i)) :
    Until A S F (state t) (width t) (word t) z := by
  induction k generalizing t with
  | zero =>
    change final S t z at last
    obtain ⟨hit,a,b,c⟩ := last
    rw [a,b,←c]
    exact .stop hit
  | succ k ih =>
    have head : valid W S F t := ok 0 (by omega)
    obtain ⟨again,cert,same,nw,wv⟩ := head
    rw [row_succ] at last
    have tail := ih last (fun i hi => by rw [←row_succ]; exact ok (i+1) (by omega))
    rw [←nw,←wv]
    rw [←same] at tail
    exact .step again ((desc _ _ _ _).mpr ⟨_,cert⟩) tail

end
end BusyBeaver.PrefixClock.Information.Stream

/-!
First-hit decoding is effective even with an unbounded number of zero-bit steps.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

theorem state_expr : Unary state := fun t => expr_fst (expr_fst t)
theorem width_expr : Unary width := fun t => expr_fst (expr_snd (expr_fst t))
theorem word_expr : Unary word := fun t => expr_snd (expr_snd (expr_fst t))
theorem rest_expr : Unary rest := fun t => expr_snd (expr_snd t)
theorem row_expr : Binary row := fun t i =>
  t.recursor i (step:=fun _ _ v => rest v) (rest_expr (Expr.var 1))

theorem valid_test (ew : IndexedTest W) (es : Testable S) (ef : Ternary F)
    {t : Env→Nat} (ht : Expr t) : Test (fun e => valid W S F (t e)) := by
  have x := state_expr ht
  have p := expr_fst (expr_snd ht)
  have a := expr_fst p
  have u := expr_fst (expr_snd p)
  have y := expr_fst (expr_snd (expr_snd p))
  have c := expr_snd (expr_snd (expr_snd p))
  have r := rest_expr ht
  have b := width_expr r
  have v := word_expr r
  exact (es x (Expr.const 0)).neg.both ((ew a u (expr_pair x y) c).both
    ((Test.eq (ef x a y) (state_expr r)).both
    ((Test.eq (a.add b) (width_expr ht)).both
      (Test.eq ((u.mul ((Expr.const 2).pow b)).add v) (word_expr ht)))))

theorem trace_test (ew : IndexedTest W) (es : Testable S) (ef : Ternary F) :
    IndexedTest (trace W S F) := by
  intro n w z c hn hw hz hc
  have k := expr_fst hc
  have t := expr_snd hc
  have u := row_expr t k
  have stop := (es (state_expr u) (Expr.const 0)).both ((Test.isZero (width_expr u)).both
    ((Test.isZero (word_expr u)).both (Test.eq (state_expr u) (expr_snd hz))))
  have all := (Test.exists_lt k (p:=fun e i => ¬valid W S F (row (snd (c e)) i))
    (valid_test ew es ef (row_expr t.under (Expr.var 0))).neg).neg
  exact (Test.eq (state_expr t) (expr_fst hz)).both ((Test.eq (width_expr t) hn).both
    ((Test.eq (word_expr t) hw).both (stop.both all)))

theorem until_decoder (p : Decoder A) (es : Testable S) (ef : Ternary F) :
    Decoder (Until A S F) := by
  obtain ⟨W,ew,spec⟩ := p.runs
  have has : Describes W A := fun n w x y => by
    simpa only [fst_pair,snd_pair] using spec n w (pair x y)
  refine ⟨until_prefix p _ _,_,trace_test ew es ef,?_⟩
  intro n w z
  constructor
  · intro run
    obtain ⟨t,k,x,wn,ww,last,ok⟩ := run.history has
    refine ⟨pair k t,?_⟩
    simp only [trace,fst_pair,snd_pair,x,wn,ww,last,true_and]
    exact fun ⟨i,hi,no⟩ => no (ok i hi)
  rintro ⟨c,x,wn,ww,last,ok⟩
  have yes := of_history has last (fun i hi => byContradiction fun no => ok ⟨i,hi,no⟩)
  rwa [x,wn,ww] at yes

end
end BusyBeaver.PrefixClock.Information.Stream

/-! ## Decoding a longer jump by concatenating successive messages -/

/-!
A step decoder receives both the current index and the current record. To make a longer jump, concatenate one message per step and stop by an effective rule on the accumulated cost or the index.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

def Acts (A : Conditional) (C : Clock) (L : Nat→Nat) (i d : Nat) :=
  ∀ n, i≤n → n<i+d → Fits A (pair n (record C n)) (L n) (record C (n+1))

theorem Acts.part (h : Acts A C L i d) (le : i≤j) (hi : j+m≤i+d) :
    Acts A C L j m := fun n hn lt => h n (by omega) (by omega)

def price (L : Nat→Nat) (n d : Nat) := total d (fun i => L (n+i))

theorem price_succ (L n d) : price L n (d+1)=price L n d + L (n+d) := rfl

theorem price_add (L n a b) : price L n (a+b)=price L n a + price L (n+a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,price_succ,ih,price_succ,Nat.add_assoc n,Nat.add_assoc]

def pos (n q t i y : Nat) := pair (pair n q) (pair t (pair i y))
def beginAt (n q y : Nat) := pos n q 0 n y
def travel (C : Clock) (L : Nat→Nat) (n q d : Nat) :=
  pos n q (price L n d) (n+d) (record C (n+d))
def readout (x : Nat) := snd (snd x)
def advance (x a y : Nat) :=
  pair (fst x) (pair (fst (snd x)+a) (pair (fst (readout x)+1) y))

theorem readout_expr : Unary readout := fun x => expr_snd (expr_snd x)
theorem advance_expr : Ternary advance := fun x a y =>
  expr_pair (expr_fst x) (expr_pair ((expr_fst (expr_snd x)).add a)
    (expr_pair (expr_fst (readout_expr x)).succ y))

def Hits (S : Nat→Nat→Prop) (C : Clock) (L : Nat→Nat) (n q d : Nat) :=
  S (travel C L n q d) 0 ∧ ∀ i, i<d → ¬S (travel C L n q i) 0

def watch (A : Conditional) (S : Nat→Nat→Prop) :=
  post (Until (pull A readout) S advance) (fun _ z => snd (readout z))

theorem watch_decoder (a : Decoder A) (es : Testable S) : Decoder (watch A S) :=
  post_decoder (until_decoder (pull_decoder a readout_expr) es advance_expr)
    (fun _ x => expr_snd (readout_expr x))

theorem travel_steps (acts : Acts A C L n d) (hit : Hits S C L n q d) (j : Nat) (eq : i+j=d) :
    Fits (Until (pull A readout) S advance) (travel C L n q i)
      (price L (n+i) j) (travel C L n q d) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨0,.stop hit.1⟩
  | succ j ih =>
    obtain ⟨v,tail⟩ := ih (i:=i+1) (by omega)
    obtain ⟨u,h⟩ := acts (n+i) (by omega) (by omega)
    have run : pull A readout (travel C L n q i) (L (n+i)) u (record C (n+i+1)) := by
      simpa only [pull,travel,pos,readout,fst_pair,snd_pair] using h
    have step : advance (travel C L n q i) (L (n+i)) (record C (n+i+1))=travel C L n q (i+1) := by
      simp only [advance,travel,pos,readout,fst_pair,snd_pair,price_succ,Nat.add_assoc]
    have len : price L (n+i) (j+1)=L (n+i)+price L (n+(i+1)) j := by
      rw [Nat.add_comm j 1,price_add,Nat.add_assoc n i 1]
      simp [price,total,fold]
    rw [←step] at tail
    rw [len]
    exact ⟨_,.step (hit.2 _ (by omega)) run tail⟩

theorem watch_success (acts : Acts A C L n d) (hit : Hits S C L n q d) :
    Fits (watch A S) (beginAt n q (record C n)) (price L n d) (record C (n+d)) := by
  obtain ⟨w,ok⟩ := travel_steps (i:=0) acts hit d (Nat.zero_add d)
  refine ⟨w,_,ok,?_⟩
  simp only [readout,travel,pos,snd_pair]

end
end BusyBeaver.PrefixClock.Information.Stream

/-!
The self-delimiting description of a whole trip pays for its control parameter only once. The starting index can be recovered with a bounded offset.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

def initialInput (C : Clock) (g a x : Nat) :=
  beginAt (locate C g (snd x)+a) (fst x) (snd x)

theorem setup (c : Universal C) (u : Best U) :
    ∃ b, ∀ n q y, K U (record C n) y ≤
      K U (beginAt n q (record C n)) y + 3*q.log2 + b := by
  obtain ⟨g,step⟩ := c.stride
  have test : ∀ a, Unary (initialInput C g a) := by
    intro a x hx
    have v := expr_snd hx
    have i := (locate_expr C g v).add (Expr.const a)
    exact expr_pair (expr_pair i (expr_fst hx))
      (expr_pair (Expr.const 0) (expr_pair i v))
  obtain ⟨a,go⟩ := u.choices test g
  obtain ⟨b,bin⟩ := u.binary
  obtain ⟨f,make⟩ := u.post (f:=fun x y => pair y x) (fun x y => expr_pair y x)
  obtain ⟨e,tri⟩ := u.triangle
  refine ⟨a+b+f+e+2,?_⟩
  intro n q y
  obtain ⟨i,lt,eq⟩ := offset step n
  have start := go i lt (pair q (record C n)) y
  simp only [initialInput,snd_pair,fst_pair,eq] at start
  have := bin (record C n) q
  have := Nat.log2_le_self (q.log2+1)
  have := make (record C n) q
  have := tri (record C n) (pair q (record C n)) y
  omega

theorem itinerary (c : Universal C) (u : Best U) (a : Decoder A) (es : Testable S) :
    ∃ b, ∀ L n q d, Acts A C L n d → Hits S C L n q d →
      K U (record C n) (record C (n+d)) ≤ price L n d + 3*q.log2+b := by
  obtain ⟨x,start⟩ := setup c u
  obtain ⟨y,run⟩ := u.compete (watch_decoder a es)
  refine ⟨x+y,?_⟩
  intro L n q d ok hit
  have := run (watch_success ok hit)
  have := start n q (record C (n+d))
  omega

theorem large (b : Nat) : ∃ q, 3*q.log2+b<q := by
  let q := 2^(b+4)
  have bigger : 3*(b+4)+b < q := by
    unfold q
    induction b with
    | zero => decide
    | succ b ih => rw [show b+1+4=b+4+1 by omega,Nat.pow_succ 2 (b+4)]; omega
  exact ⟨q,by rw [show q.log2=b+4 from block_log (Nat.le_refl _) (by
    unfold q;rw [Nat.pow_succ 2 (b+4)]; have := Nat.two_pow_pos (b+4);omega)];exact bigger⟩

end
end BusyBeaver.PrefixClock.Information.Stream

/-! ## Uniform bounds on all intervals -/

/-!
If a stream ever saved many bits, one could decode at its first such saving. This gives a bound uniform in the starting index, interval length, and choice of valid messages.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

def saves (x _ : Nat) :=
  fst (fst x) + fst (snd x) + snd (fst x) ≤ fst (readout x)

theorem saves_test : Testable saves := fun x _ =>
  Test.le (((expr_fst (expr_fst x)).add (expr_fst (expr_snd x))).add (expr_snd (expr_fst x)))
    (expr_fst (readout_expr x))

theorem saves_at (C L n q d) :
    saves (travel C L n q d) 0 ↔ price L n d + q ≤ d := by
  simp only [saves,travel,pos,readout,fst_pair,snd_pair]
  omega

theorem deficit (c : Universal C) (a : Decoder A) :
    ∃ q, ∀ L n d, Acts A C L n d → d<price L n d + q := by
  obtain ⟨b,go⟩ := itinerary c library_best a saves_test
  obtain ⟨r,low⟩ := lower C c library_best.toDecoder
  obtain ⟨q,big⟩ := large (b+r)
  refine ⟨q,?_⟩
  intro L n d ok
  apply Nat.lt_of_not_ge
  intro cheap
  obtain ⟨j,good,early⟩ := firstWitness (P:=fun j => saves (travel C L n q j) 0)
    ((saves_at C L n q d).mpr cheap)
  have le : j≤d := Nat.le_of_not_gt (fun lt =>
    early d lt ((saves_at C L n q d).mpr cheap))
  have h := go L n q j (ok.part (Nat.le_refl _) (by omega)) ⟨good,early⟩
  have l := low (i:=n) (j:=n+j) (library_best.spec _ _).1
  have := (saves_at ..).mp good
  omega

def across (x _ : Nat) :=
  let m := 2^(snd (fst x)+2)
  (fst (fst x)/m+1)*m ≤ fst (readout x)

theorem across_test : Testable across := by
  intro _ _ x _
  have m := (Expr.const 2).pow ((expr_snd (expr_fst x)).add (Expr.const 2))
  exact Test.le (((expr_fst (expr_fst x)).div m).succ.mul m) (expr_fst (readout_expr x))

theorem across_at (C L n k d) : across (travel C L n k d) 0 ↔
    (n/2^(k+2)+1)*2^(k+2)≤n+d := by
  simp only [across,travel,pos,readout,fst_pair,snd_pair]

theorem hit_end (C L a k d) (pd : 0<d) (small : d≤2^(k+2)) :
    Hits across C L (a*2^(k+2)+(2^(k+2)-d)) k d := by
  let s := 2^(k+2)
  have lt : s-d<s := Nat.sub_lt (Nat.two_pow_pos _) pd
  change d≤s at small
  have last (i) : across (travel C L (a*s+(s-d)) k i) 0 ↔ d≤i := by
    rw [across_at]
    change ((a*s+(s-d))/s+1)*s≤a*s+(s-d)+i ↔ d≤i
    rw [pack_div _ _ lt,Nat.succ_mul]
    omega
  exact ⟨(last d).mpr (Nat.le_refl _),fun i hi yes => Nat.not_le_of_gt hi ((last i).mp yes)⟩

end
end BusyBeaver.PrefixClock.Information.Stream

/-!
Every sufficiently long block pays a strict surcharge. An aligned endpoint lets many starting points use the same small parameter for the stopping rule.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

theorem expensive (c : Universal C) (a : Decoder A) (r : Nat) :
    ∃ k, ∀ j,
      let m := 2^(k+2)
      ∃ d, d≤m ∧ ∀ L, Acts A C L (j*m+(m-d)) d → d+r < price L (j*m+(m-d)) d := by
  obtain ⟨b,high⟩ := log_excess c library_best
  obtain ⟨p,low⟩ := itinerary c library_best a across_test
  obtain ⟨k,big⟩ := large (b+p+r)
  let m := 2^(k+2)
  have fit : 2^(k+1)≤m := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨k,?_⟩
  intro j
  obtain ⟨d,lo,hi,hard⟩ := high (j*m+m) k (by omega)
  have cap := Nat.le_trans hi fit
  refine ⟨d,cap,?_⟩
  intro L acts
  have easy := low L _ _ _ acts (hit_end C L j k d (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo) cap)
  have eq : j*m+(m-d)+d=j*m+m := by omega
  rw [show j*m+m-d=j*m+(m-d) by omega] at hard
  rw [eq] at easy
  unfold m at *
  omega

theorem blocks (c : Universal C) (a : Decoder A) :
    ∃ M, 0<M ∧ ∀ L n, Acts A C L n M → M < price L n M := by
  obtain ⟨q,low⟩ := deficit c a
  obtain ⟨k,high⟩ := expensive c a (2*q)
  let m := 2^(k+2)
  have pm : 0<m := Nat.two_pow_pos _
  refine ⟨2*m,by omega,?_⟩
  intro L n acts
  let j := n/m+1
  have lo : n<j*m := (Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self _)
  have hi : j*m≤n+m := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  obtain ⟨d,cap,fee⟩ := high j
  change d≤m at cap
  have paidFee : d+2*q<price L (j*m+(m-d)) d := fee L (acts.part (by change n≤j*m+(m-d);omega) (by change j*m+(m-d)+d≤n+2*m;omega))
  let u := j*m+(m-d)-n
  let v := 2*m-u-d
  have sum : u+d+v=2*m := by unfold v u; omega
  have key : n+u=j*m+(m-d) := by unfold u;omega
  have paid := low L n u (acts.part (by omega) (by omega))
  have due := low L (n+(u+d)) v (acts.part (by omega) (by omega))
  have cost := price_add L n (u+d) v
  rw [sum,price_add L n u d,key] at cost
  omega

end
end BusyBeaver.PrefixClock.Information.Stream

/-!
In the independent one-step task, no fixed prefix decoder achieves an average of one advice bit per step. It may know the index, use partial computations, and predict only an upper bound.
-/

namespace BusyBeaver.PrefixClock.Information.Stream
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess

variable {A U : Conditional} {C : Clock} {S : Nat→Nat→Prop}
variable {L : Nat→Nat}
variable {F : Nat→Nat→Nat→Nat} {W : Nat→Nat→Nat→Nat→Prop}

/-- Every step gets a fresh message. The only other inputs are the index
and the current record. Only the predictions inside this interval matter. -/
def Bounds (A : Conditional) (C : Clock) (L : Nat→Nat) (n d : Nat) :=
  ∀ i, n≤i → i<n+d → ∃ y, Fits A (pair i (record C i)) (L i) y ∧ record C (i+1)≤y

theorem Acts.bounds (h : Acts A C L n d) : Bounds A C L n d :=
  fun i le lt => ⟨_,h i le lt,Nat.le_refl _⟩

def exactify (A : Conditional) (C : Clock) :=
  post A (fun x y => through C (fst x+1) y)

theorem exactify_decoder (a : Decoder A) (C : Clock) : Decoder (exactify A C) :=
  post_decoder a (fun x y => through_expr C (expr_fst x).succ y)

theorem Bounds.exact (h : Bounds A C L n d) : Acts (exactify A C) C L n d := by
  intro i le lt
  obtain ⟨y,⟨w,run⟩,enough⟩ := h i le lt
  exact ⟨w,y,run,by simpa only [fst_pair] using (close (C:=C) enough)⟩

theorem paid_blocks (high : ∀ L n, Acts A C L n M → M<price L n M)
    (j : Nat) (h : Acts A C L n (j*M)) : j*M+j ≤ price L n (j*M) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ j ih =>
    rw [Nat.succ_mul] at h ⊢
    have low := ih (h.part (Nat.le_refl _) (by omega))
    have extra := high L (n+j*M) (h.part (by omega) (by omega))
    rw [price_add]
    omega

theorem strict_rate (c : Universal C) (a : Decoder A) :
    ∃ M q, 0<M ∧ (∀ L n, Bounds A C L n M → M<price L n M) ∧
      ∀ L n d, Bounds A C L n d → d+d/M≤price L n d+q := by
  obtain ⟨M,pos,high⟩ := blocks c (exactify_decoder a C)
  obtain ⟨q,low⟩ := deficit c (exactify_decoder a C)
  refine ⟨M,q,pos,fun _ _ h => high _ _ h.exact,?_⟩
  intro L n d h
  have eq := Nat.div_add_mod d M
  rw [Nat.mul_comm] at eq
  have full := paid_blocks high (d/M) (h.exact.part (Nat.le_refl _) (by omega))
  have small := low L (n+d/M*M) (d%M) (h.exact.part (by omega) (by omega))
  have sum := price_add L n (d/M*M) (d%M)
  rw [eq] at sum
  omega

theorem one_bit (c : Universal C) (a : Decoder A) :
    ∃ M, 0<M ∧ ∀ n, ∃ i, n≤i ∧ i<n+M ∧
      ∀ l, l≤1 → ∀ y, Fits A (pair i (record C i)) l y → y<record C (i+1) := by
  obtain ⟨M,_,pos,high,_⟩ := strict_rate c a
  refine ⟨M,pos,?_⟩
  intro n
  let P := fun i l => ∃ y, Fits A (pair i (record C i)) l y ∧ record C (i+1)≤y
  let L := fun i => if P i 0 then 0 else 1
  have cheap : price L n M ≤ M := by
    refine Nat.le_trans (mono (A:=fun i => L (n+i)) (B:=fun _ => 1) (z:=M) ?_) (Nat.le_of_eq ((uniform _ _).trans (Nat.mul_one _)))
    intro i _
    change L (n+i) ≤ 1
    unfold L
    split <;> omega
  apply byContradiction
  intro no
  apply Nat.not_lt_of_ge cheap
  apply high
  intro i lo lt
  change P i (L i)
  by_cases free : P i 0
  · simpa only [L,if_pos free] using free
  rw [show L i=1 from if_neg free]
  apply byContradiction
  intro impossible
  apply no
  refine ⟨i,lo,lt,?_⟩
  intro l le y ok
  apply Nat.lt_of_not_ge
  intro ge
  rcases Nat.eq_or_lt_of_le le with rfl|zero
  · exact impossible ⟨y,ok,ge⟩
  rw [show l=0 by omega] at ok
  exact free ⟨y,ok,ge⟩

end
end BusyBeaver.PrefixClock.Information.Stream

#print axioms BusyBeaver.PrefixClock.Information.Stream.until_decoder

#print axioms BusyBeaver.PrefixClock.Information.Stream.strict_rate

#print axioms BusyBeaver.PrefixClock.Information.Stream.one_bit
