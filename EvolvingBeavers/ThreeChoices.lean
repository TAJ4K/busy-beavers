import EvolvingBeavers.StreamCost

/-!
# Three choices suffice for a suitable optimal clock

The clock constructed here is an effective time assignment.
An event at time t is testable from the program and t.
The time assigned need not count physical machine transitions.
-/

/-! ## Schedules, weights and the cost of propagating events -/

/-!
A schedule B supplies B(i) possible messages at step i. We compare the product of the menu sizes on an interval with one bit per step.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

def volume (B : Nat→Nat) (n d : Nat) := fold 1 (fun i v => v*B (n+i)) d
def Positive (B : Nat→Nat) := ∀ i, 0<B i
def Rich (B : Nat→Nat) (m : Nat) := ∀ n, 2^m<volume B n m
def Good (B : Nat→Nat) := ∃ m, 0<m ∧ Rich B m

theorem volume_expr (eb : Unary B) : Binary (volume B) := by
  intro n d hn hd
  exact (Expr.const 1).recursor hd (step:=fun e i v => v*B (n e+i))
    ((Expr.var 1).mul (eb (hn.under.add (Expr.var 0))))

theorem start (B n) : volume B n 0=1 := rfl
theorem grow (B n d) : volume B n (d+1)=volume B n d * B (n+d) := rfl

theorem positive (h : Positive B) (n d) : 0<volume B n d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos ih (h _)

theorem plus (B n i j) : volume B n (i+j)=volume B n i*volume B (n+i) j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih => rw [←Nat.add_assoc,grow,ih,grow,Nat.add_assoc,Nat.mul_assoc]

theorem shift (B n d) : volume B n (d+1)=B n*volume B (n+1) d := by
  rw [Nat.add_comm d,plus,grow,start,Nat.one_mul,Nat.add_zero]

theorem Rich.higher (h : Rich B M) (t : Nat) : ∃ j, t≤j ∧ 2≤B j := by
  apply byContradiction
  intro no
  have small (d) : volume B t d≤1 := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have bound : B (t+d)≤1 := Nat.le_of_not_gt (fun hi => no ⟨_,by omega,hi⟩)
      exact Nat.mul_le_mul ih bound
  have := h t
  have := small M
  have := Nat.two_pow_pos M
  omega

def offset (B : Nat→Nat) (h i : Nat) := B (i+h)

theorem offset_expr (eb : Unary B) (h : Nat) : Unary (offset B h) :=
  fun i => eb (i.add (Expr.const h))

theorem Rich.shifted (h : Rich B M) (k : Nat) : Rich (offset B k) M := by
  have eq (n d) : volume (offset B k) n d=volume B (n+k) d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [grow,grow,ih,offset,Nat.add_right_comm n d k]
  intro n
  rw [eq]
  exact h _

end
end BusyBeaver.PrefixClock.Menu

/-!
A uniform integer weight for every schedule with strict growth on all blocks of one fixed length. This lets a long string of small menus be paid for by the other levels.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

def weight (B : Nat→Nat) : Nat→Nat
  | 0 => 1
  | i+1 => 2+2*weight B i/B i

def cap (M : Nat) := (2^M+1)*2^(M+1)

theorem weight_pos (B n) : 0<weight B n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => exact Nat.add_pos_left (by decide : 0<2) _

theorem weight_up (B n) : weight B (n+1) * B n ≤ 2*B n+2*weight B n := by
  rw [weight,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

theorem weight_down (h : Positive B) (n : Nat) :
    2*weight B n ≤ (weight B (n+1)-1)*B n := by
  have p := (Nat.div_lt_iff_lt_mul (h n)).mp (Nat.lt_succ_self (2*weight B n/B n))
  rw [weight,show ∀ i : Nat, 2+i-1=i+1 by omega]
  exact Nat.le_of_lt p

theorem along (h : Positive B) (n d : Nat) :
    weight B (n+d)*volume B n d + 2*volume B n d ≤
      2^d * weight B n + 2^(d+1)*volume B n d := by
  induction d with
  | zero => simp [start]
  | succ d ih =>
    let p := volume B n d
    let q := volume B n (d+1)
    have le : p≤q := Nat.le_mul_of_pos_right p (h (n+d))
    have delta := Nat.mul_le_mul_right (q-p)
      (show 4≤2^(d+2) from Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤d+2))
    rw [Nat.mul_sub,Nat.mul_sub,Nat.pow_succ 2 (d+1),Nat.mul_right_comm (2^(d+1)) 2 p,
      Nat.mul_right_comm (2^(d+1)) 2 q] at delta
    have step := Nat.mul_le_mul_right p (weight_up B (n+d))
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (B (n+d)) p] at step
    rw [←Nat.add_assoc,Nat.pow_succ 2 (d+1),Nat.mul_right_comm _ 2 q]
    have same : 2^(d+1)*weight B n=2*(2^d*weight B n) := by rw [Nat.pow_succ];ac_rfl
    rw [same]
    change weight B (n+d+1)*q + 2*q ≤ 2*(2^d*weight B n)+2^(d+1)*q*2
    change weight B (n+d+1)*q ≤ 2*q+2*(weight B (n+d)*p) at step
    change weight B (n+d)*p + 2*p ≤ 2^d * weight B n + 2^(d+1)*p at ih
    have mono := Nat.mul_le_mul_left (2^(d+1)) le
    omega

theorem first_bound (h : Positive B) (d : Nat) : weight B d ≤ (2^d+2^(d+1)) := by
  have p := along h 0 d
  rw [Nat.zero_add,weight,Nat.mul_one] at p
  have pos := positive h 0 d
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul]
  have := Nat.le_mul_of_pos_right (2^d) pos
  omega

theorem bounded (h : Positive B) (hm : 0<M) (rich : Rich B M) (i : Nat) :
    weight B i≤cap M := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i<M
    · have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤M+1)
      have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1≤M+1)
      have ans := first_bound h i
      have w := Nat.mul_le_mul_right (2^(M+1))
        (show 2≤2^M+1 by have := Nat.two_pow_pos M;omega)
      unfold cap
      omega
    let n := i-M
    have eq : n+M=i := by unfold n;omega
    have low := ih n (by omega)
    have pay := along h n M
    rw [eq] at pay
    let p := volume B n M
    have high : 2^M+1≤p := rich n
    have charged : 2^M*weight B n ≤ 2^M*(2^(M+1)*p) := by
      apply Nat.mul_le_mul_left
      apply Nat.le_trans low
      rw [cap,Nat.mul_comm _ p]
      exact Nat.mul_le_mul_right _ high
    apply Nat.le_of_mul_le_mul_right _ (positive h n M)
    rw [cap,Nat.succ_mul,Nat.add_mul,Nat.mul_assoc (2^M) (2^(M+1))]
    unfold p at charged
    omega

end
end BusyBeaver.PrefixClock.Menu

/-!
The counter at level n contains the original halts there, plus one carry per B(n) units from the next level. A public event at any lower level is also an event at every higher level.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

def carry (C : Clock) (B : Nat→Nat) (n s : Nat) :=
  fold 0 (fun i r => count C (s-(i+1)) (i+1) + r/B (s-(i+1))) (s-n)

def height (C : Clock) (B : Nat→Nat) (n s : Nat) := total (n+1) (fun i => carry C B i s)
def group (C : Clock) (B : Nat→Nat) (n t : Nat) :=
  if t=0 then 0 else height C B n (t-1)+1
def Event (C : Clock) (B : Nat→Nat) (n t : Nat) :=
  group C B n t<group C B n (t+1)

theorem outside (C B) (le : s≤n) : carry C B n s=0 := by
  rw [carry,Nat.sub_eq_zero_of_le le,fold]

theorem formula (C B n s) :
    carry C B n s=count C n (s-n)+carry C B (n+1) s/B n := by
  rcases Nat.lt_or_ge n s with small|le
  · unfold carry
    rw [show s-n=s-(n+1)+1 by omega,fold,show s-(s-(n+1)+1)=n by omega]
  rw [outside _ _ le,outside _ _ (by omega : s≤n+1),Nat.sub_eq_zero_of_le le,
    zero_count,Nat.zero_div]

theorem height_step (C B n s) :
    height C B (n+1) s=height C B n s+carry C B (n+1) s := rfl

theorem divide (le : a≤b) : a/c≤b/c := by
  by_cases h : c=0
  · simp [h]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) le)

theorem carry_mono (C B) (le : s≤t) (n : Nat) : carry C B n s≤carry C B n t := by
  suffices ∀ d n, t≤n+d → carry C B n s≤carry C B n t from this t n (by omega)
  intro d
  induction d with
  | zero =>
    intro n hi
    rw [outside _ _ (by omega : s≤n)]
    exact Nat.zero_le _
  | succ d ih =>
    intro n hi
    rw [formula,formula C B n t]
    exact Nat.add_le_add (count_mono _ _ (by omega))
      (divide (ih (n+1) (by omega)))

theorem height_mono (C B n) (le : s≤t) : height C B n s≤height C B n t :=
  mono fun i _ => carry_mono C B le i

theorem group_mono (C B n) (le : s≤t) : group C B n s≤group C B n t := by
  by_cases empty : s=0
  · rw [group,if_pos empty]; exact Nat.zero_le _
  rw [group,group,if_neg empty,if_neg (by omega : t≠0)]
  exact Nat.succ_le_succ (height_mono _ _ _ (by omega))

theorem shift_event (C B n s) :
    Event C B n (s+1) ↔ height C B n s < height C B n (s+1) := by
  simp [Event,group]

theorem Event.lift (p : Event C B n s) (le : n≤m) : Event C B m s := by
  induction le with
  | refl => exact p
  | @step m _ ih =>
    cases s with
    | zero => simp [Event,group]
    | succ s =>
      rw [shift_event] at ih ⊢
      exact Nat.add_lt_add_of_lt_of_le ih (carry_mono C B (Nat.le_succ s) _)

theorem seed (C B n) : Event C B n 0 := by simp [Event,group]

theorem event_of (B) (h : C.halt n w t) : Event C B n (n+t+1) := by
  rw [shift_event]
  have inc : carry C B n (n+t)<carry C B n (n+t+1) := by
    rw [formula,formula C B n (n+t+1),show n+t-n=t by omega,show n+t+1-n=t+1 by omega]
    exact Nat.add_lt_add_of_lt_of_le ((single_step ..).mpr ⟨w,h⟩)
      (divide (carry_mono C B (Nat.le_succ _) _))
  exact Nat.add_lt_add_of_le_of_lt (mono (fun _ _ => carry_mono C B (Nat.le_succ _) _)) inc

end
end BusyBeaver.PrefixClock.Menu

/-!
Charge the carries by telescoping a weighted sum. Passing all events to every longer length costs a second factor of at most two.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

theorem telescope {X Y Z : Nat→Nat}
    (le : ∀ i, i≤N → X i+Z i≤Y i+Z (i+1)) :
    total (N+1) X + Z 0 ≤ total (N+1) Y + Z (N+1) := by
  induction N with
  | zero =>
    rw [succ,succ,zero,zero]
    have := le 0 (by omega)
    omega
  | succ n ih =>
    have h := ih (fun i hi => le _ (by omega))
    have := le (n+1) (Nat.le_refl _)
    rw [succ _ X,succ _ Y]
    omega

theorem price (C : Clock) (p : Positive B) (i s : Nat) :
    2*(weight B i * carry C B i s) ≤
      2*(weight B i * count C i s)+(weight B (i+1)-1)*carry C B (i+1) s := by
  have paid := Nat.mul_le_mul_right (carry C B (i+1) s/B i) (weight_down p i)
  rw [Nat.mul_assoc,Nat.mul_assoc] at paid
  have fee := Nat.le_trans paid (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  have more := Nat.mul_le_mul_left (weight B i) (count_mono C i (Nat.sub_le s i))
  rw [formula,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ more) fee

theorem carry_bound (C : Clock) (p : Positive B) (hm : 0<M) (rich : Rich B M) (le : s≤N+1) :
    total (N+1) (fun i => carry C B i s*2^(N-i)) ≤ cap M*2^N := by
  let X := fun i => carry C B i s*2^(N-i)
  let Y := fun i => cap M*(count C i s*2^(N-i))
  let Z := fun i => (weight B i-1)*carry C B i s*2^(N-i)
  have charge (i) (hi : i≤N) : X i + Z i ≤ Y i + Z (i+1) := by
    have scale : X i+Z i=weight B i*carry C B i s*2^(N-i) := by
      rw [show weight B i=weight B i-1+1 by have := weight_pos B i; omega,Nat.succ_mul,Nat.add_mul]
      exact Nat.add_comm _ _
    rw [scale]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    rw [←Nat.mul_assoc,Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (price C p i s))
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · unfold Y
      rw [Nat.mul_assoc 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (bounded p hm rich i))
    unfold Z
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rw [outside _ _ le,Nat.mul_zero,Nat.zero_mul]
      exact Nat.zero_le _
    rw [show N-i=N-(i+1)+1 by omega,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)
  have limit := telescope charge
  have last : Z (N+1)=0 := by simp [Z,outside _ _ le]
  rw [last,Nat.add_zero] at limit
  have cost : total (N+1) Y ≤ cap M*2^N := by
    unfold Y
    rw [left]
    exact Nat.mul_le_mul_left _ (kraft ..)
  change total (N+1) X ≤ cap M*2^N
  omega

theorem reverse_sum {X Y Z : Nat→Nat}
    (le : ∀ i, i≤N → X i+Z (i+1)≤Y i+Z i) :
    total (N+1) X + Z (N+1) ≤ total (N+1) Y + Z 0 := by
  induction N with
  | zero =>
    rw [succ,succ,zero,zero]
    have := le 0 (by omega)
    omega
  | succ n ih =>
    have h := ih (fun i hi => le _ (by omega))
    have := le (n+1) (Nat.le_refl _)
    rw [succ _ X,succ _ Y]
    omega

theorem doubled (A : Nat→Nat) (N : Nat) :
    total (N+1) (fun i => total (i+1) A*2^(N-i)) ≤
      2*total (N+1) (fun i => A i*2^(N-i)) := by
  let X := fun i => total (i+1) A*2^(N-i)
  let Y := fun i => 2*(A i*2^(N-i))
  let Z := fun i => total i A*2^(N+1-i)
  have charge (i) (hi : i≤N) : X i+Z (i+1) ≤ Y i+Z i := by
    unfold X Y Z
    rw [Nat.add_sub_add_right,show N+1-i=N-i+1 by omega,Nat.pow_succ,succ,
      Nat.add_mul,←Nat.mul_assoc (total i A)]
    omega
  have limit := reverse_sum charge
  have zero' : Z 0=0 := by simp [Z,zero]
  rw [zero',Nat.add_zero] at limit
  rw [←left]
  exact Nat.le_trans (Nat.le_add_right _ _) limit

theorem geometric (N : Nat) :
    total (N+1) (fun i => 2^(N-i)) < 2*2^N := by
  let A := fun i => 2^(N-i)
  have all (n) (h : n≤N+1) : total n A + 2^(N+1-n) = 2*2^N := by
    induction n with
    | zero => simp [zero,Nat.pow_succ,Nat.mul_comm]
    | succ n ih =>
      rw [succ,Nat.add_assoc]
      have := ih (by omega)
      rw [show N+1-n=N-n+1 by omega,Nat.pow_succ] at this
      unfold A at *
      rw [Nat.add_sub_add_right]
      omega
  have := all (N+1) (Nat.le_refl _)
  rw [Nat.sub_self,Nat.pow_zero] at this
  exact Nat.lt_of_succ_le (Nat.le_of_eq this)

theorem height_bound (C : Clock) (p : Positive B) (hm : 0<M) (rich : Rich B M) (le : s≤N+1) :
    total (N+1) (fun i => (height C B i s+1)*2^(N-i)) ≤ (2*cap M+2)*2^N := by
  have low := Nat.le_trans (doubled (fun i => carry C B i s) N)
    (Nat.mul_le_mul_left _ (carry_bound C p hm rich le))
  simp only [Nat.succ_mul (height C B _ s)]
  rw [add,Nat.add_mul, Nat.mul_assoc 2 (cap M) _]
  exact Nat.add_le_add low (Nat.le_of_lt (geometric _))

end
end BusyBeaver.PrefixClock.Menu

/-! ## A prefix code for each event and a second branch for ordinary programs -/

/-!
An effective prefix-free word for each event, using one extra bit to round the endpoints of its allocation interval.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

def Budget (C : Clock) (B : Nat→Nat) (g : Nat) :=
  ∀ N, total (N+1) (fun i => (height C B i N+1)*2^(N-i)) ≤ 2^(N+g)

theorem budget (C : Clock) (p : Positive B) (hm : 0<M) (rich : Rich B M)
    (big : 2*cap M+2≤2^g) : Budget C B g := by
  intro N
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.le_trans (height_bound C p hm rich (by omega)) (Nat.mul_le_mul_right _ big)

def bill (C : Clock) (B : Nat→Nat) (s i j : Nat) :=
  group C B j (date s i j)*2^(s-j)

def used (C : Clock) (B : Nat→Nat) (s i : Nat) := total (s+1) (bill C B s i)

theorem used_le (ok : Budget C B g) (s i) : used C B s i≤2^(s+g) := by
  apply Nat.le_trans _ (ok s)
  apply mono
  intro j _
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (group_mono C B j (t:=s+1) _)
  · simp [group]
  unfold date flag
  split <;> omega

theorem rise (C B) (h : order s i t j) :
    used C B s i * 2^t ≤ used C B t j * 2^s := by
  have st : s≤t := by unfold order at h; omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (nonneg_tail
    (A:=bill C B t j) (Nat.succ_le_succ st)))
  unfold used
  rw [←right,←right]
  apply mono
  intro k lt
  unfold bill
  rw [Nat.mul_assoc _ (2^(s-k)),Nat.mul_assoc _ (2^(t-k)),
    ←Nat.pow_add,←Nat.pow_add,show s-k+t=t-k+s by omega]
  exact Nat.mul_le_mul_right _ (group_mono _ _ _ (date_order h k lt))

theorem Event.room (h : Event C B n s) (g : Nat) :
    used C B (n+s) n + 2^(n+s+g-(n+g)) ≤ used C B (n+s) (n+1) := by
  unfold used
  apply strict_step (i:=n) (by omega)
  · intro k hk
    unfold bill
    exact Nat.mul_le_mul_right _ (group_mono _ _ _ (date_order (.inr ⟨rfl,Nat.le_succ _⟩) _ hk))
  unfold bill date
  rw [flag_true (Nat.lt_succ_self _),flag_false (Nat.lt_irrefl _),
    Nat.add_zero,show n+s-n=s by omega,show n+s+g-(n+g)=s by omega]
  exact Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _).symm) (Nat.mul_le_mul_right _ h)

def ticket (C : Clock) (B : Nat→Nat) (g n s : Nat) :=
  mark (n+s+g) (n+g) (used C B (n+s) n)

theorem Event.inside (h : Event C B n s) (g : Nat) :
    Inside (n+s+g) (n+g+1) (used C B (n+s) n) (used C B (n+s) (n+1))
      (ticket C B g n s) :=
  mark_inside (by omega) (h.room g)

theorem Event.fits (h : Event C B n s) (ok : Budget C B g) :
    ticket C B g n s < 2^(n+g+1) := (h.inside g).fits (used_le ok _ _)

theorem Event.before (h : Event C B n s) (e : Event C B m t) (g : Nat)
    (le : order (n+s) (n+1) (m+t) m) :
    Before (n+g+1) (ticket C B g n s) (m+g+1) (ticket C B g m t) := by
  apply (h.inside g).before (e.inside g)
  rw [Nat.pow_add 2 (m+t),Nat.pow_add 2 (n+s),←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (rise C B le)

end
end BusyBeaver.PrefixClock.Menu

/-!
The new prefix clock has two tags. One simulates the original printer. The other issues times that encode both the level and the latest event at that level.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

def stamp (n s : Nat) := pair (n+1) s

def showWord (C : Clock) (B : Nat→Nat) (g n s : Nat) :=
  tag (n+g+1) (ticket C B g n s)

def lifted (C : Clock) (g : Nat) : Language := fun l w t =>
  ∃ n v, C.halt n v t ∧ n+(g+2)=l ∧ tag n v=w

def extra (C : Clock) (B : Nat→Nat) (g : Nat) : Language := fun l w t =>
  ∃ n s, Event C B n s ∧ n+(g+2)=l ∧ showWord C B g n s=w ∧ stamp n s=t

def merged (C : Clock) (B : Nat→Nat) (g : Nat) : Language := fun l w t =>
  lifted C g l w t ∨ extra C B g l w t

theorem prefix_lifted (C g) : Prefix (lifted C g) := by
  constructor
  · rintro _ _ _ ⟨n,v,h,rfl,rfl⟩
    exact tag_fits (g+1) (C.prefixCode.fits h)
  rintro _ _ _ _ _ _ ⟨n,v,h,rfl,rfl⟩ ⟨m,w,j,rfl,rfl⟩
  rcases C.prefixCode.free h j with ⟨rfl,rfl,rfl⟩|l|r
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl (tagged (g+1) l))
  exact .inr (.inr (tagged (g+1) r))

theorem prefix_extra (ok : Budget C B g) : Prefix (extra C B g) := by
  constructor
  · rintro _ _ _ ⟨n,s,h,rfl,rfl,rfl⟩
    exact tag_fits 0 (h.fits ok)
  rintro _ _ _ _ _ _ ⟨n,s,h,rfl,rfl,rfl⟩ ⟨m,t,j,rfl,rfl,rfl⟩
  by_cases early : order (n+s) (n+1) (m+t) m
  · exact .inr (.inl (tagged 0 (h.before j g early)))
  by_cases late : order (m+t) (m+1) (n+s) n
  · exact .inr (.inr (tagged 0 (j.before h g late)))
  unfold order at early late
  obtain rfl : n=m := by omega
  obtain rfl : s=t := by omega
  exact .inl ⟨rfl,rfl,rfl⟩

theorem apart (a : lifted C g n x s) (b : extra C B g m y t) : Before n x m y := by
  obtain ⟨_,v,h,rfl,rfl⟩ := a
  obtain ⟨_,u,_,rfl,rfl,_⟩ := b
  exact different (r:=0) (q:=g+1) (by omega) (C.prefixCode.fits h) _ _

theorem prefix_merged (ok : Budget C B g) : Prefix (merged C B g) := by
  constructor
  · rintro _ _ _ (h|h)
    · exact (prefix_lifted C g).fits h
    exact (prefix_extra ok).fits h
  rintro _ _ _ _ _ _ (a|a) (b|b)
  · exact (prefix_lifted ..).free a b
  · exact .inr (.inl (apart a b))
  · exact .inr (.inr (apart b a))
  exact (prefix_extra ok).free a b

end
end BusyBeaver.PrefixClock.Menu

/-!
Every counter, carry, event and assigned word can be tested by a finite computation at a specified stage.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

theorem carry_expr (C : Clock) (eb : Unary B) : Binary (carry C B) := by
  intro n s hn hs
  have i := (Expr.var 0).succ
  have j := hs.under.sub i
  exact (Expr.const 0).recursor (hs.sub hn)
    (step:=fun e i r => count C (s e-(i+1)) (i+1)+r/B (s e-(i+1)))
    ((count_expr C j i).add ((Expr.var 1).div (eb j)))

theorem height_expr (C : Clock) (eb : Unary B) : Binary (height C B) := fun {_ s} hn hs =>
  compiled hn.succ (a:=fun e i => carry C B i (s e)) (carry_expr C eb (Expr.var 0) hs.under)

theorem group_expr (C : Clock) (eb : Unary B) : Binary (group C B) :=
  fun n t => t.iteZero (Expr.const 0) (height_expr C eb n t.pred).succ

theorem event_test (C : Clock) (eb : Unary B) : Testable (Event C B) :=
  fun n s => Test.lt (group_expr C eb n s) (group_expr C eb n s.succ)

theorem used_expr (C : Clock) (eb : Unary B) : Binary (used C B) := by
  intro s i hs hi
  have j := Expr.var 0
  have v := group_expr C eb j (date_expr hs.under hi.under j)
  exact compiled hs.succ (a:=fun e => bill C B (s e) (i e))
    (v.mul ((Expr.const 2).pow (hs.under.sub j)))

theorem word_expr (C : Clock) (eb : Unary B) (g : Nat) : Binary (showWord C B g) := by
  intro n s hn hs
  have h := Expr.const g
  have v := mark_expr ((hn.add hs).add h) (hn.add h) (used_expr C eb (hn.add hs) hn)
  exact ((Expr.const 2).pow (hn.add h).succ).add v

theorem lift_test (C : Clock) (g : Nat) : Effective (lifted C g) := by
  intro l w t hl hw ht
  let n := fun d => l d-(g+2)
  have hn : Expr n := hl.sub (Expr.const (g+2))
  have len := Test.le (Expr.const (g+2)) hl
  have seen := Test.exists_lt ((Expr.const 2).pow hn)
    (p:=fun d v => C.halt (n d) v (t d) ∧ tag (n d) v=w d)
    ((C.test hn.under (Expr.var 0) ht.under).both
      (Test.eq (((Expr.const 2).pow hn.under).add (Expr.var 0)) hw.under))
  apply (len.both seen).congr
  intro d
  constructor
  · rintro ⟨le,v,_,hit,eq⟩
    exact ⟨_,_,hit,Nat.sub_add_cancel le,eq⟩
  rintro ⟨m,v,hit,eq,same⟩
  have e : n d=m := by unfold n;omega
  exact ⟨by omega,v,by rw [e];exact C.prefixCode.fits hit,by dsimp only; rw [e];exact ⟨hit,same⟩⟩

theorem extra_test (C : Clock) (eb : Unary B) (g : Nat) : Effective (extra C B g) := by
  intro l w t hl hw ht
  have n := hl.sub (Expr.const (g+2))
  have s := expr_snd ht
  apply ((Test.le (Expr.const (g+2)) hl).both ((event_test C eb n s).both
    ((Test.eq (word_expr C eb g n s) hw).both (Test.eq (expr_pair n.succ s) ht)))).congr
  intro d
  constructor
  · rintro ⟨le,ev,eq,same⟩
    exact ⟨_,_,ev,Nat.sub_add_cancel le,eq,same⟩
  rintro ⟨m,u,ev,eq,same,st⟩
  have e : l d-(g+2)=m := by omega
  have f : snd (t d)=u := by rw [←st,stamp,snd_pair]
  rw [e,f]
  exact ⟨by omega,ev,same,st⟩

def clock (eb : Unary B) (ok : Budget C B g) : Clock :=
  ⟨merged C B g,prefix_merged ok,fun l w t => (lift_test C g l w t).either (extra_test C eb g l w t)⟩

end
end BusyBeaver.PrefixClock.Menu

/-!
The new printer preserves optimality. The record at each level is the time encoding the final event there, so both the level and its last stage can be read back from the record.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {eb : Unary B} {ok : Budget C B g}

def wrapped (O : Language) (g : Nat) : Language := fun l w t =>
  ∃ n v, O n v t ∧ n+(g+2)=l ∧ tag n v=w

theorem optimal (eb : Unary B) (ok : Budget C B g) (h : Optimal C O) :
    Optimal (clock eb ok) (wrapped O g) := by
  constructor
  · constructor
    · rintro _ _ _ ⟨_,_,run,rfl,rfl⟩
      exact tag_fits (g+1) (h.valid.fits run)
    rintro _ _ _ _ _ _ ⟨_,_,a,rfl,rfl⟩ ⟨_,_,b,rfl,rfl⟩
    rcases h.valid.free a b with ⟨rfl,rfl,rfl⟩|l|r
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact .inr (.inl (tagged (g+1) l))
    exact .inr (.inr (tagged (g+1) r))
  · rintro _ _ _ ⟨n,v,run,rfl,rfl⟩
    obtain ⟨t,hit,ge⟩ := h.printable run
    exact ⟨t,.inl ⟨n,v,hit,rfl,rfl⟩,ge⟩
  intro P p ep
  obtain ⟨c,go⟩ := h.compiler _ p ep
  refine ⟨c+(g+2),?_⟩
  intro n w t run
  obtain ⟨m,le,v,hit⟩ := go run
  exact ⟨m+(g+2),by omega,_,m,v,hit,rfl,rfl⟩

theorem old_le (n t : Nat) : t≤stamp n t := by
  have le : t+1≤n+1+t := by omega
  have := Nat.mul_le_mul_left (n+1+t) (by omega : 1≤n+1+t)
  unfold stamp pair
  omega

theorem stamp_strict (n : Nat) (lt : s<t) : stamp n s<stamp n t := by
  have hi : n+1+s+1≤n+1+t := by omega
  have sq := Nat.mul_le_mul hi hi
  rw [Nat.succ_mul,Nat.mul_succ] at sq
  unfold stamp pair
  omega

theorem stamp_mono (le : n≤m) (s : Nat) : stamp n s≤stamp m s :=
  Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem Event.before_record (eb : Unary B) (ok : Budget C B g) (a : Event C B n s) :
    stamp n s ≤ record (clock eb ok) (n+(g+2)) := by
  have halt : (clock eb ok).halt (n+(g+2)) (showWord C B g n s) (stamp n s) :=
    .inr ⟨n,s,a,rfl,rfl,rfl⟩
  exact by_record halt (Nat.le_refl _)

theorem last_event (eb : Unary B) (ok : Budget C B g) (n : Nat) :
    ∃ s, Event C B n s ∧ record (clock eb ok) (n+(g+2))=stamp n s := by
  let x := record (clock eb ok) (n+(g+2))
  suffices ∃ s, Event C B n s ∧ x≤stamp n s by
    obtain ⟨s,h,le⟩ := this
    exact ⟨s,h,Nat.le_antisymm le (h.before_record eb ok)⟩
  rcases (record_spec (clock eb ok) (n+(g+2))).1 with empty|⟨m,le,w,_,halt⟩
  · exact ⟨0,seed ..,Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _)⟩
  change merged C B g m w x at halt
  rcases halt with ⟨j,v,a,eq,_⟩|⟨j,s,a,eq,_,same⟩
  · have ev := (event_of B a).lift (m:=n) (by omega)
    exact ⟨_,ev,Nat.le_trans (by omega : x≤j+x+1) (old_le _ _)⟩
  exact ⟨s,a.lift (by omega),Nat.le_trans (Nat.le_of_eq same.symm) (stamp_mono (by omega) _)⟩

end
end BusyBeaver.PrefixClock.Menu

/-! ## Counting the late events and reading a hint -/

/-!
After the last event at level n, the next level gains fewer than B(n) units. Its last stage is recoverable from that difference.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {eb : Unary B} {ok : Budget C B g}

def Last (C : Clock) (B : Nat→Nat) (n s : Nat) :=
  Event C B n s ∧ ∀ t, Event C B n t → t≤s

theorem terminal (eb : Unary B) (ok : Budget C B g) (n : Nat) :
    ∃ s, Last C B n s ∧ record (clock eb ok) (n+(g+2))=stamp n s := by
  obtain ⟨s,hit,eq⟩ := last_event eb ok n
  refine ⟨s,⟨hit,?_⟩,eq⟩
  intro t ev
  have le := ev.before_record eb ok
  rw [eq] at le
  exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge le (stamp_strict _ lt))

theorem Last.stable (l : Last C B n s) (le : s≤t) : height C B n s=height C B n t := by
  induction le with
  | refl => rfl
  | @step t le ih =>
    apply ih.trans
    exact Nat.le_antisymm (height_mono C B n (Nat.le_succ _)) (Nat.le_of_not_gt
      (fun inc => Nat.not_lt_of_ge (l.2 _ ((shift_event ..).mpr inc)) (Nat.lt_succ_of_le le)))

theorem Last.paid (l : Last C B n s) (le : s≤t) : carry C B n s=carry C B n t := by
  have same := l.stable le
  unfold height at same
  rw [succ _ (fun i => carry C B i s),succ _ (fun i => carry C B i t)] at same
  have low : total n (fun i => carry C B i s) ≤ total n (fun i => carry C B i t) :=
    mono (fun i _ => carry_mono _ _ le i)
  have := carry_mono C B le n
  omega

theorem Last.small (l : Last C B n s) (p : Positive B) (le : s≤t) :
    height C B (n+1) t < height C B (n+1) s + B n := by
  have eq := l.paid le
  rw [formula,formula C B n t] at eq
  have up := count_mono C n (Nat.sub_le_sub_right le n)
  have order := carry_mono C B le (n+1)
  have agree : carry C B (n+1) t/B n = carry C B (n+1) s/B n := by
    apply Nat.le_antisymm _ (divide order)
    omega
  have small := diff_small (p n) agree
  rw [height_step,height_step C B n s,l.stable le]
  omega

theorem Last.next (l : Last C B n s) (r : Last C B (n+1) t) (p : Positive B) :
    ∃ a, a<B n ∧ s≤t ∧ height C B (n+1) s + a ≤ height C B (n+1) t ∧
      ∀ u, s≤u → u<t → height C B (n+1) u < height C B (n+1) s + a := by
  have le := r.2 _ (l.1.lift (Nat.le_succ _))
  have up := height_mono C B (n+1) le
  have cap := l.small p le
  refine ⟨height C B (n+1) t - height C B (n+1) s,by omega,le,by omega,?_⟩
  intro u _ lt
  cases t with
  | zero => omega
  | succ t =>
    have step := (shift_event ..).mp r.1
    have := height_mono C B (n+1) (by omega : u≤t)
    omega

end
end BusyBeaver.PrefixClock.Menu

/-!
A single partial program searches for the requested increase. The old record itself tells it which level to use.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}
variable {eb : Unary B} {ok : Budget C B g}

def seek (C : Clock) (B : Nat→Nat) (v x y : Nat) :=
  let old := fst x
  let index := fst old
  let s := snd old
  let i := snd x
  (old=0 ∧ y=(if i=0 then 0 else v)) ∨
  (old≠0 ∧ stamp index (snd y)=y ∧ s≤snd y ∧ height C B index s+i≤height C B index (snd y))

def read (C : Clock) (B : Nat→Nat) (v x y : Nat) :=
  seek C B v x y ∧ ∀ z<y, ¬seek C B v x z

theorem read_test (C : Clock) (eb : Unary B) (v : Nat) : Testable (seek C B v) := by
  intro x y hx hy
  have old := expr_fst hx
  have i := expr_snd hx
  have idx := expr_fst old
  have s := expr_snd old
  have t := expr_snd hy
  exact ((Test.isZero old).both (Test.eq hy (i.iteZero (Expr.const 0) (Expr.const v)))).either
    ((Test.isZero old).neg.both ((Test.eq (expr_pair idx.succ t) hy).both
    ((Test.le s t).both (Test.le ((height_expr C eb idx s).add i) (height_expr C eb idx t)))))

theorem reader (C : Clock) (eb : Unary B) (v : Nat) : Processes (read C B v) := by
  have f : Computes id := computes_of_expr (fun x => x)
  exact restrict (f.after_least (read_test C eb v)) fun _ y h => ⟨y,h.1,h.2,rfl⟩

theorem blank (C B v i) :
    read C B v (pair 0 i) (if i=0 then 0 else v) := by
  constructor
  · simp [seek]
  intro z lt hit
  simp [seek] at hit
  omega

theorem forecast (p : Positive B) (l : Last C B n s) (r : Last C B (n+1) t) (v : Nat) :
    ∃ i<B n, read C B v (pair (stamp n s) i) (stamp (n+1) t) := by
  obtain ⟨i,small,le,inc,earlier⟩ := l.next r p
  have nz : stamp n s≠0 := by unfold stamp pair;omega
  have criterion (y) : seek C B v (pair (stamp n s) i) y ↔
      stamp (n+1) (snd y)=y ∧ s≤snd y ∧ height C B (n+1) s+i≤height C B (n+1) (snd y) := by
    simp only [seek,fst_pair,snd_pair,nz,ne_eq,not_false_eq_true,true_and,false_and,false_or]
    simp only [stamp,fst_pair,snd_pair]
  refine ⟨i,small,(criterion _).mpr ?_,?_⟩
  · simp only [stamp,snd_pair]
    exact ⟨trivial,le,inc⟩
  intro z lt trial
  obtain ⟨eq,low,high⟩ := (criterion z).mp trial
  have before : snd z<t := by
    apply Nat.lt_of_not_ge
    intro after
    have bound := Nat.le_of_not_gt (fun smaller : stamp (n+1) (snd z)<stamp (n+1) t => by
      rcases Nat.eq_or_lt_of_le after with same|strict
      · rw [same] at smaller; exact Nat.lt_irrefl _ smaller
      exact Nat.lt_asymm smaller (stamp_strict _ strict))
    exact Nat.not_lt_of_ge bound (by rwa [eq])
  exact Nat.not_lt_of_ge high (earlier _ low before)

def Predicts (D : Clock) (B : Nat→Nat) :=
  ∃ R, Processes R ∧ ∀ n, ∃ i<B n, R (pair (record D n) i) (record D (n+1))

end
end BusyBeaver.PrefixClock.Menu

/-!
Constructing an optimal prefix clock with a prescribed schedule of advice choices.
-/

namespace BusyBeaver.PrefixClock.Menu
noncomputable section
open Classical Introspective.Code
open PrimeRecord.Harmonic (total zero succ mono eq add left right exchange tally_eq empty one_le compiled)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z H M N : Nat}
open Introspective.Code.JumpProcess Information

variable {C D : Clock} {B W : Nat→Nat} {O : Language}

theorem before (eb : Unary B) (ok : Budget C B g) (lt : n<g+2) :
    record (clock eb ok) n=0 := by
  rcases (record_spec (clock eb ok) n).1 with zero|⟨k,small,x,_,hit⟩
  · exact zero
  change merged C B g k x _ at hit
  rcases hit with ⟨j,_,_,e,_⟩|⟨j,_,_,e,_⟩ <;> omega

theorem predict (eb : Unary B) (p : Positive B) (hi : 2≤B (g+1))
    (ok : Budget C (offset B (g+2)) g) :
    Predicts (clock (offset_expr eb (g+2)) ok) B := by
  have f : Unary (offset B (g+2)) := offset_expr eb (g+2)
  let v := record (clock f ok) (g+2)
  refine ⟨_,reader C f v,?_⟩
  intro n
  by_cases lt : n<g+2
  · rw [before f ok lt]
    by_cases top : n=g+1
    · subst n
      exact ⟨1,hi,blank ..⟩
    rw [before f ok (by omega)]
    exact ⟨0,p _,blank ..⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=m+(g+2) := ⟨n-(g+2),by omega⟩
  obtain ⟨s,l,e⟩ := terminal f ok m
  obtain ⟨t,r,a⟩ := terminal f ok (m+1)
  rw [e,show m+(g+2)+1=m+1+(g+2) by omega,a]
  exact forecast (B:=offset B (g+2)) (fun _ => p _) l r v

theorem realize (eb : Unary B) (p : Positive B) (good : Good B) :
    ∃ D O, Optimal D O ∧ Predicts D B := by
  obtain ⟨M,hm,rich⟩ := good
  obtain ⟨j,lo,hi⟩ := rich.higher (2*cap M+3)
  obtain ⟨g,rfl⟩ : ∃ g, j=g+1 := ⟨j-1,by omega⟩
  have ok := budget (g:=g) reference (fun _ => p _) hm (rich.shifted (g+2))
    (by have := Nat.lt_two_pow_self (n:=g); omega)
  exact ⟨_,_,optimal (offset_expr eb _) ok reference_optimal, predict eb p hi ok⟩

theorem ternary : ∃ D O, Optimal D O ∧ Predicts D (fun _ => 3) := by
  apply realize (fun _ => Expr.const 3) (fun _ => by decide)
  exact ⟨1,by decide,fun _ => by rw [grow,start]; decide⟩

end
end BusyBeaver.PrefixClock.Menu

#print axioms BusyBeaver.PrefixClock.Menu.realize

#print axioms BusyBeaver.PrefixClock.Menu.ternary
