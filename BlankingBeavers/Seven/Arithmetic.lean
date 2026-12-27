import BlankingBeavers.Seven.Clock

/-!
All later rounds have identical increment modulo 9Z once the gap has stabilized.
-/

namespace BusyBeaver.Blanking.Seven
section

set_option exponentiation.threshold 512
variable {a b c d g i k m n u v x y : Nat}

/-- The target modulus gives the last hundred digits and multiplicities at 3, 5 and 23. -/
def Z := 10^100*3^5*11*23^2
def M := 9*Z

private def pow2 : Nat → Nat → Nat
  | 0,_ => 1%M
  | l+1,e =>
    let v := pow2 l (e/2)
    let w := v*v%M
    if e%2=0 then w else w*2%M

private theorem pow2_eq (l e : Nat) (he : e<2^l) : 2^e%M=pow2 l e := by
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
private theorem cycle_check : pow2 366 (M+100)=2^100%M := by decide +kernel

private theorem cycle : 2^(M+100)%M=2^100%M :=
  (pow2_eq 366 _ (by decide)).trans cycle_check

private def bump (g : Nat) := (8 * pow2 366 g)%M

private def advanceTime (g x c : Nat) := (c+x*x+3*x+3*g+11)%M

private def trace : Nat → (Nat × Nat)
  | 0 => (128, 128*128+3*128+3*4+11)
  | j+1 =>
    let r := trace j
    let x := bump r.1
    (x, advanceTime r.1 x r.2)

private def guardAll : Nat → Bool
  | 0 => decide (100 ≤ (trace 0).1)
  | j+1 => guardAll j && decide (100 ≤ (trace (j+1)).1)

private def fixedGap : Nat := 62392367906014638216339605877019780124333019161727622001114846846461792218008213239954784512519836425781248
private def fixedTime : Nat := (trace 99).2
private def increment : Nat := (fixedGap*fixedGap+3*fixedGap+3*fixedGap+11)%M
private def rem7 : Nat :=
  14129045090436247139358513561534326082924496035538927707015292712775599704388833432503622631489420196215895

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private theorem check :
    guardAll 99 = true ∧ (trace 99).1=fixedGap ∧ bump fixedGap=fixedGap ∧
    (9*rem7+(3*(trace 0).2+604*increment))%M =
      (9*5698+3*(trace 1).2+6*fixedTime+(2^131+fixedGap)*increment)%M := by decide +kernel

private theorem reduce (n : Nat) (h : 100≤n%M) :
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

private theorem gap_step (i g : Nat) (e : gap i%M=g) (lo : 100≤g) :
    gap (i+1)%M=bump g := by
  have lt : g<2^366 :=
    Nat.lt_trans (e ▸ Nat.mod_lt _ (show 0<M by decide) : g<M) (by decide)
  rw [gap,width_eq,Nat.mul_mod,reduce _ (by rwa [e]),e,pow2_eq _ _ lt,Nat.mod_mul_mod,
      bump]

private def Same (x y : Nat) := x%M=y%M

private theorem Same.add (h : Same a b) (e : Same u v) : Same (a+u) (b+v) := by
  unfold Same at *
  rw [Nat.add_mod, Nat.add_mod b,h,e]

private theorem Same.mul (h : Same a b) (e : Same u v) : Same (a*u) (b*v) := by
  unfold Same at *
  rw [Nat.mul_mod, Nat.mul_mod b,h,e]

private theorem Same.ofMod (e : a%M=b) : Same a b := by
  rw [Same,←e,Nat.mod_mod]

private theorem cancel (h : Same (a+u) (b+u)) : Same a b := by
  have h' := h.add (show Same (M-u%M) (M-u%M) from rfl)
  have step (k : Nat) : (k+u+(M-u%M))%M=k%M := by
    have le := Nat.le_of_lt (Nat.mod_lt u (show 0<M by decide))
    rw [Nat.add_assoc,←Nat.add_mod_mod k,←Nat.mod_add_mod u,
        Nat.add_sub_of_le le,Nat.add_mod_mod,Nat.add_mod_right]
  rwa [Same,step,step] at h'

private theorem cert (j : Nat) (h : guardAll j=true) :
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

private theorem stable (i : Nat) (hi : 100≤i) :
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

private theorem join {t a b A B c d g i j u v : Nat}
    (costs : t+a=5698+b+u+v)
    (x : 3*i+2=2^131) (y : 3*j+2=g)
    (ha : Same (3*a) A) (hb : Same (3*b) B)
    (hu : Same (3*u+100*d) (c+i*d)) (hv : Same (3*v+100*d) (c+j*d))
    (hg : Same g fixedGap) :
    Same (9*t+(3*A+604*d)) (9*5698+3*B+6*c+(2^131+fixedGap)*d) := by
  have left : Same (9*t+(3*(3*a)+604*d)) (9*t+(3*A+604*d)) :=
    Same.add rfl ((Same.mul rfl ha).add rfl)
  have right : Same (9*5698+3*(3*b+((3*u+100*d)+(3*v+100*d)))+4*d)
      (9*5698+3*(B+((c+i*d)+(c+j*d)))+4*d) :=
    (Same.add rfl (Same.mul rfl (hb.add (hu.add hv)))).add rfl
  have last : Same (9*5698+3*B+6*c+(2^131+g)*d)
      (9*5698+3*B+6*c+(2^131+fixedGap)*d) :=
    Same.add rfl (Same.mul (Same.add rfl hg) rfl)
  have l : 9*t+(3*(3*a)+604*d)=9*5698+3*(3*b+((3*u+100*d)+(3*v+100*d)))+4*d := by
    omega
  have r : 9*5698+3*(B+((c+i*d)+(c+j*d)))+4*d=9*5698+3*B+6*c+(2^131+g)*d := by
    rw [←x,←y,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3 i,Nat.mul_assoc 3 j]
    omega
  rw [l] at left
  rw [r] at right
  exact Eq.trans (Eq.symm left) (Eq.trans right last)

private theorem summary {t i j : Nat} (x : 3*i+2=2^131) (y : 3*j+2=gap i)
    (eq : t+duration 1=5698+duration 2+duration i+duration j) : t%Z=rem7 := by
  have hi : 100≤i := by omega
  obtain ⟨gi,hi'⟩ := stable i hi
  have hj : 100≤j := by
    have lo : 1000≤gap i := Nat.le_trans (show 1000≤fixedGap by decide) (gi ▸ Nat.mod_le (gap i) M)
    omega
  have a : Same (3*duration 1) (trace 0).2 := Same.ofMod (cert 0 (by decide)).2.1
  have b : Same (3*duration 2) (trace 1).2 := by
    rw [show 2=1+1 by rfl]
    exact Same.ofMod (cert 1 (by decide +kernel)).2.1
  have h := join eq x y a b hi' (stable j hj).2 (Same.ofMod gi)
  have s : Same (9*t) (9*rem7) :=
    cancel (u:=3*(trace 0).2+604*increment) (Eq.trans h (Eq.symm check.2.2.2))
  rw [Same,M,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at s
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<9) s).trans (by decide)

/-- The two nested countdowns are evaluated modulo Z by stabilizing the increment. -/
theorem score_residue : score%Z =
    14129045090436247139358513561534326082924496035538927707015292712775599704388833432503622631489420196215895 := by
  refine summary first_eq second_eq ?_
  rw [score_eq,show duration 2=duration 1+cost 128 by rw [duration,show gap 1=128 by decide]]
  omega

theorem score_digits :
    score%10^100=5090436247139358513561534326082924496035538927707015292712775599704388833432503622631489420196215895 := by
  rw [←Nat.mod_mod_of_dvd score (show 10^100 ∣ Z by decide),score_residue]

theorem score_factors :
    score%2=1 ∧ score%3^5=81 ∧ score%5^2=20 ∧ score%23^2=391 ∧ 9315 ∣ score := by
  have aux (d : Nat) (h : d ∣ Z) : score%d=rem7%d := by
    rw [← Nat.mod_mod_of_dvd score h,score_residue]
    rfl
  rw [Nat.dvd_iff_mod_eq_zero,aux 2 (by decide),aux (3^5) (by decide),aux (5^2) (by decide),
    aux (23^2) (by decide),aux 9315 (by decide)]
  decide

end
end BusyBeaver.Blanking.Seven
