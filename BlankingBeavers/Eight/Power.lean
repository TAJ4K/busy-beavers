import BlankingBeavers.Eight.Clock

/-!
Kernel calculation of the shared gap and duration residues. The same modulus handles all digits and multiplicities.
-/

namespace BusyBeaver.Blanking.Eight.Arithmetic
section

set_option exponentiation.threshold 512
variable {a b c d g i k m n u v x y : Nat}

/-- One modulus controls the last hundred digits and small factors of both scores. -/
def Z := 10^100*20134066393154935432775550483003816666691407652598019
def M := 9*Z

def pow2 : Nat → Nat → Nat
  | 0,_ => 1%M
  | l+1,e =>
    let v := pow2 l (e/2)
    let w := v*v%M
    if e%2=0 then w else w*2%M

theorem pow2_eq (l e : Nat) (he : e<2^l) : 2^e%M=pow2 l e := by
  induction l generalizing e with
  | zero =>
    have z : e=0 := by simpa using he
    simp [pow2,z]
  | succ l ih =>
    have small := ih (e/2) (by rw [Nat.pow_succ] at he; omega)
    have sq : 2^(e/2+e/2)%M=pow2 l (e/2)*pow2 l (e/2)%M := by
      rw [Nat.pow_add,Nat.mul_mod,small]
    rw [pow2]
    split
    · rwa [show e/2+e/2=e by omega] at sq
    · rw [←sq,Nat.mod_mul_mod,← Nat.pow_succ]
      exact congrArg (fun t => 2^t%M) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cycle_check : pow2 510 (M+100)=2^100%M := by decide +kernel

theorem cycle : 2^(M+100)%M=2^100%M :=
  (pow2_eq 510 _ (by decide)).trans cycle_check

def bump (g : Nat) := (8 * pow2 510 g)%M

def advanceTime (g x c : Nat) := (c+x*x+3*x+3*g+11)%M

def trace : Nat → (Nat × Nat)
  | 0 => (128, 128*128+3*128+3*4+11)
  | j+1 =>
    let r := trace j
    let x := bump r.1
    (x, advanceTime r.1 x r.2)

def guardAll : Nat → Bool
  | 0 => decide (100 ≤ (trace 0).1)
  | j+1 => guardAll j && decide (100 ≤ (trace (j+1)).1)

def fixedGap : Nat := 1667968219156000694070657758102741194659533480214065177906014638216339605877019780124333019161727622001114846846461792218008213239954784512519836425781248
def fixedTime : Nat := (trace 99).2
def increment : Nat := (fixedGap*fixedGap+3*fixedGap+3*fixedGap+11)%M
def large : Nat := 51798249824315525784232552668825726972934417871486611395238303351678632390723050573798691890530275514457390802602664298155069880266865618450633820283686
def small : Nat := 69313654907031892948823609410736706615026344791076020726542028826011544062871558482327108502198531531226999632021066669577143287664093250019310425417834

def edgeCost (k x : Nat) := (2*x)*(2*x)+3*(2*x)+3*(k+1)+11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem check :
    guardAll 99=true ∧ (trace 99).1=fixedGap ∧ bump fixedGap=fixedGap ∧
    (9*large+905*increment)%M =
      (9*22215+3*(trace 83).2+3*edgeCost (trace 83).1 (trace 84).1+9*fixedTime+
        (2*(trace 84).1+fixedGap+fixedGap)*increment)%M ∧
    (9*small+604*increment)%M =
      (9*432+3*(trace 9).2+6*fixedTime+((trace 9).1+fixedGap)*increment)%M := by decide +kernel

theorem reduce (n : Nat) (h : 100≤n%M) :
    2^n%M=2^(n%M)%M := by
  have step (k : Nat) (hk : 100≤k) : 2^(k+M)%M=2^k%M := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 100+j+M=j+(M+100) by omega,show 100+j=j+100 by omega,
      Nat.pow_add, Nat.mul_mod, cycle,Nat.mod_mul_mod,Nat.mul_mod_mod,←Nat.pow_add]
  have many (q : Nat) : 2^(n%M+M*q)%M=2^(n%M)%M := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]
  simpa only [Nat.mod_add_div] using many (n/M)

theorem gap_step (i g : Nat) (e : gap i%M=g) (lo : 100≤g) :
    gap (i+1)%M=bump g := by
  have lt : g<2^510 :=
    Nat.lt_trans (e ▸ Nat.mod_lt _ (show 0<M by decide) : g<M) (by decide)
  rw [gap,width_eq,Nat.mul_mod,reduce _ (by rwa [e]),e,pow2_eq _ _ lt,Nat.mod_mul_mod,
      bump]

def Same (x y : Nat) := x%M=y%M

theorem Same.add (h : Same a b) (e : Same u v) : Same (a+u) (b+v) := by
  unfold Same at *
  rw [Nat.add_mod, Nat.add_mod b,h,e]

theorem Same.mul (h : Same a b) (e : Same u v) : Same (a*u) (b*v) := by
  unfold Same at *
  rw [Nat.mul_mod, Nat.mul_mod b,h,e]

theorem Same.ofMod (e : a%M=b) : Same a b := by
  rw [Same,←e,Nat.mod_mod]

theorem cancel (h : Same (a+u) (b+u)) : Same a b := by
  have h' := h.add (show Same (M-u%M) (M-u%M) from rfl)
  have step (k : Nat) : (k+u+(M-u%M))%M=k%M := by
    have le := Nat.le_of_lt (Nat.mod_lt u (show 0<M by decide))
    rw [Nat.add_assoc,←Nat.add_mod_mod k,←Nat.mod_add_mod u,
        Nat.add_sub_of_le le,Nat.add_mod_mod,Nat.add_mod_right]
  rwa [Same,step,step] at h'

theorem cert (j : Nat) (h : guardAll j=true) :
    gap (j+1)%M=(trace j).1 ∧ (3*duration (j+1))%M=(trace j).2 ∧ 100≤(trace j).1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [guardAll,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨g,c,l⟩ := ih h.1
    have e := gap_step _ _ g l
    refine ⟨e,?_,h.2⟩
    rw [duration_eq]
    have u := Same.ofMod e
    exact ((((Same.ofMod c).add (u.mul u)).add (Same.mul rfl u)).add
      (Same.mul rfl (Same.ofMod g))).add rfl

theorem stable (i : Nat) (hi : 100≤i) :
    gap i%M=fixedGap ∧ Same (3*duration i+100*increment) (fixedTime+i*increment) := by
  induction hi with
  | refl =>
    obtain ⟨h,e,_⟩ := cert 99 check.1
    rw [show 100=99+1 from rfl,fixedTime]
    exact ⟨h.trans check.2.1,(Same.ofMod e).add (show Same (100*increment) (100*increment) from rfl)⟩
  | @step i _ ih =>
    have next := (gap_step i fixedGap ih.1 (by decide)).trans check.2.2.1
    refine ⟨next,?_⟩
    have a := Same.ofMod next
    have inc : Same (gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11) increment :=
      Eq.trans ((((a.mul a).add (Same.mul rfl a)).add
        (Same.mul rfl (Same.ofMod ih.1))).add rfl) (Nat.mod_mod _ _).symm
    rw [duration_eq,Nat.succ_mul i]
    have e : Same (3*duration i+100*increment+(gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11))
        (fixedTime+i*increment+increment) := ih.2.add inc
    rw [show 3*duration i+gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11+100*increment =
      3*duration i+100*increment+(gap (i+1)*gap (i+1)+3*gap (i+1)+3*gap i+11) by omega,
      ←Nat.add_assoc fixedTime]
    exact e

end
end BusyBeaver.Blanking.Eight.Arithmetic
