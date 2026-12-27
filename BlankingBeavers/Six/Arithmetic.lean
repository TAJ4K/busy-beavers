import BlankingBeavers.Six.Clock

/-!
Modular computation for the first six-state return above a tower of height 85.
-/

namespace BusyBeaver.Blanking.Six.Ladder
section
set_option exponentiation.threshold 512
variable {a b c d g i k m n u v x y : Nat}

/-- One modulus controls the last hundred digits, all four factors and their squares. -/
def M := 3*10^100*67067^2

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

private def advanceClock (g x c : Nat) := (c+x*x+3*x+3*g+11)%M

private def trace : Nat → (Nat × Nat)
  | 0 => (128, 3*22165+128*128+3*128+3*4+11)
  | j+1 =>
    let r := trace j
    let x := bump r.1
    (x, advanceClock r.1 x r.2)

private def guardAll : Nat → Bool
  | 0 => decide (100 ≤ (trace 0).1)
  | j+1 => guardAll j && decide (100 ≤ (trace (j+1)).1)

private def remainder : Nat := 31512580904685179799532386275478966957648804020514991483801661884206201000951477482918650347870445050829762077

private def RHS (g x c : Nat) := (c+4*(x*x)+3*g)%M
private def LHS (t x : Nat) := (3*t+6*x+16)%M

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem check :
    guardAll 83 = true ∧
    LHS remainder (bump (trace 83).1) =
      RHS (trace 83).1 (bump (trace 83).1) (trace 83).2 := by decide +kernel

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
    gap (j+1)%M=(trace j).1 ∧ (3*clock (j+1))%M=(trace j).2 ∧ 100≤(trace j).1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [guardAll,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨g,c,l⟩ := ih h.1
    have e := gap_step _ _ g l
    refine ⟨e,?_,h.2⟩
    rw [clock_eq]
    have u := Same.ofMod e
    exact ((((Same.ofMod c).add (u.mul u)).add (Same.mul rfl u)).add
      (Same.mul rfl (Same.ofMod g))).add rfl

private theorem recover {i g x c t : Nat}
    (h : gap i % M = g) (e : gap (i+1) % M = x) (time : 3*clock i % M = c)
    (num : LHS t x = RHS g x c) : Same (3*total i) (3*t) := by
  have u := Same.ofMod e
  have left : Same (3*total i + 6*gap (i+1) + 16)
      (3*total i + 6*x + 16) :=
    (Same.add (show Same (3*total i) (3*total i) from rfl) (Same.mul (show Same 6 6 from rfl) u)).add (show Same 16 16 from rfl)
  have right := ((Same.ofMod time).add (Same.mul (show Same 4 4 from rfl)
    (u.mul u))).add (Same.mul (show Same 3 3 from rfl) (Same.ofMod h))
  have eq : Same (3*total i+6*x+16)
      (3*t+6*x+16) := by
    exact Eq.trans (Eq.symm left) (Eq.trans (congrArg (fun z => z%M) (total_eq i))
      (Eq.trans right (Eq.symm num)))
  exact cancel (cancel eq)

/-- The machine's step count modulo a common multiple of 10^100 and 67067². -/
theorem score_residue :
    score % (10^100 * 67067^2) = 31512580904685179799532386275478966957648804020514991483801661884206201000951477482918650347870445050829762077 := by
  obtain ⟨g,c,l⟩ := cert 83 check.1
  have e := gap_step _ _ g l
  have ans := recover g e c check.2
  have extract (q t : Nat) (h : Same (3*q) (3*t)) : q%(10^100*67067^2)=t%(10^100*67067^2) := by
    rw [Same,M,Nat.mul_assoc 3,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) h
  have done := extract _ _ ans
  rw [score,show 84=83+1 by decide]
  exact Eq.trans done (by decide)

theorem score_digits :
    score % (10^100) = 4685179799532386275478966957648804020514991483801661884206201000951477482918650347870445050829762077 := by
  rw [←Nat.mod_mod_of_dvd score (Nat.dvd_mul_right (10^100) (67067^2)),score_residue]

/-- All four small prime factors occur exactly once. -/
theorem score_factors :
    score%2=1 ∧ score%7^2=14 ∧ score%11^2=77 ∧ score%13^2=91 ∧ score%67^2=603 ∧
    67067 ∣ score := by
  have aux (d : Nat) (h : d ∣ 10^100*67067^2) : score%d=remainder%d := by
    rw [← Nat.mod_mod_of_dvd score h,score_residue]
    rfl
  rw [Nat.dvd_iff_mod_eq_zero, aux 2 (by decide),aux (7^2) (by decide),
    aux (11^2) (by decide),aux (13^2) (by decide),aux (67^2) (by decide),
    aux 67067 (by decide)]
  decide

end
end BusyBeaver.Blanking.Six.Ladder
