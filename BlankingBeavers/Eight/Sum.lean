import BlankingBeavers.Eight.Power

/-!
Eliminate huge countdown indices using each affine identity prior to taking residues.
-/

namespace BusyBeaver.Blanking.Eight.Arithmetic
section

variable {a b i j k m n u v x y w z c d : Nat}

theorem prefixSafe {k j : Nat} (h : guardAll k=true) (le : j≤k) : guardAll j=true := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [guardAll,Bool.and_eq_true] at h
    exact ih h.1

theorem atRow {i j : Nat} (h : i=j+1) (le : j≤99) :
    Same (gap i) (trace j).1 ∧ Same (3*duration i) (trace j).2 := by
  subst i
  obtain ⟨a,b,_⟩ := cert j (prefixSafe check.1 le)
  exact ⟨Same.ofMod a,Same.ofMod b⟩

theorem big (i : Nat) (h : 0<i) : 1000 ≤ gap (i+1) := by
  have a : 8≤gap i := by
    cases i with
    | zero => omega
    | succ j =>
      rw [gap,width_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [gap,width_eq]
  have b := Nat.pow_le_pow_right (by decide : 0<2) a
  omega

theorem Same.scale (h : Same x y) (j : Nat) : Same (j*x) (j*y) :=
  Same.mul rfl h

theorem Same.flip (h : Same x y) : Same y x := Eq.symm h

theorem Same.then (h : Same x y) (b : Same y z) : Same x z := Eq.trans h b

theorem Same.step (h : Same x y) (e : Same z w) : Same (edgeCost x z) (edgeCost y w) :=
  let pair := e.scale 2
  (((pair.mul pair).add (pair.scale 3)).add ((h.add (show Same 1 1 from rfl)).scale 3)).add rfl

theorem stepCost (i : Nat) : 3*cost (gap i+1) = edgeCost (gap i) (gap (i+1)) := by
  rw [cost_eq,width_succ,edgeCost,gap]

theorem shift (h : Same (3*n+100*d) (c+i*d)) (e : 3*i+a=x)
    (r : Same x y) : Same (9*n+(300+a)*d) (3*c+y*d) := by
  have z := (h.scale 3).add (show Same (a*d) (a*d) from rfl)
  have v : Same (3*c+x*d) (3*c+y*d) := Same.add rfl (r.mul rfl)
  have left : 3*(3*n+100*d)+a*d=9*n+(300+a)*d := by rw [Nat.add_mul]; omega
  have right : 3*(c+i*d)+a*d=3*c+x*d := by
    rw [←e,Nat.add_mul,Nat.mul_assoc 3 i]
    omega
  rw [left,right] at z
  exact z.then v

theorem sumTerm (h : 100≤i) (e : 3*i+a=x) (r : Same x y) :
    Same (9*duration i+(300+a)*increment) (3*fixedTime+y*increment) :=
  shift (stable i h).2 e r

theorem finish {a b u : Nat} (h : Same (9*a+u) (9*b+u)) (hb : b<Z) : a%Z=b := by
  have p := cancel h
  rw [Same,M,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at p
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<9) p).trans (Nat.mod_eq_of_lt hb)

theorem combineTwo
    (one : Same (3*u) a)
    (two : Same (9*v+(300+2)*d) (3*c+x*d))
    (three : Same (9*w+(300+2)*d) (3*c+y*d)) :
    Same (9*(432+u+v+w)+604*d) (9*432+3*a+6*c+(x+y)*d) := by
  have e := (((show Same (9*432) (9*432) from rfl).add (one.scale 3)).add two).add three
  rw [show 9*(432+u+v+w)+604*d =
      9*432+3*(3*u)+(9*v+(300+2)*d)+(9*w+(300+2)*d) by omega,
    show 9*432+3*a+6*c+(x+y)*d=9*432+3*a+(3*c+x*d)+(3*c+y*d) by rw [Nat.add_mul]; omega]
  exact e

theorem clean_mod : cleanScore%Z=small := by
  have le : 100≤smallFirst+1 := by
    have p := big seed (by rw [seed_eq]; decide)
    have := smallFirst_eq
    omega
  have le' : 100≤smallSecond+1 := by
    have p := big smallFirst (by omega)
    have := smallSecond_eq
    omega
  have r := atRow (i:=seed+1) (j:=9) (by rw [seed_eq]) (by decide)
  have one := sumTerm le smallFirst_eq r.1
  have two := sumTerm le' smallSecond_eq (Same.ofMod (stable _ le).1)
  rw [cleanScore_eq]
  exact finish ((combineTwo r.2 one two).then (Eq.symm check.2.2.2.2)) (by decide)

theorem combineThree
    (one : Same (3*u) a)
    (two : Same (3*v) b)
    (three : Same (9*w+(300+1)*d) (3*c+(2*x)*d))
    (four : Same (9*z+(300+2)*d) (3*c+y*d))
    (five : Same (9*m+(300+2)*d) (3*c+y*d)) :
    Same (9*(22215+u+v+w+z+m)+905*d) (9*22215+3*a+3*b+9*c+(2*x+y+y)*d) := by
  have e := (((((show Same (9*22215) (9*22215) from rfl).add (one.scale 3)).add
    (two.scale 3)).add three).add four).add five
  rw [show 9*(22215+u+v+w+z+m)+905*d =
      9*22215+3*(3*u)+3*(3*v)+(9*w+(300+1)*d)+(9*z+(300+2)*d)+(9*m+(300+2)*d) by omega,
    show 9*22215+3*a+3*b+9*c+(2*x+y+y)*d =
      9*22215+3*a+3*b+(3*c+(2*x)*d)+(3*c+y*d)+(3*c+y*d) by
        rw [Nat.add_mul,Nat.add_mul]; omega]
  exact e

theorem main_mod : score%Z=large := by
  have l : 100≤first+1 := by
    have p := big base (by rw [base_eq]; decide)
    have := first_eq
    omega
  have m : 100≤second+1 := by
    have p := big first (by omega)
    have := second_eq
    omega
  have n : 100≤third+1 := by
    have p := big second (by omega)
    have := third_eq
    omega
  have r := atRow (i:=base) (j:=83) (by rw [base_eq]) (by decide)
  have s := atRow (i:=base+1) (j:=84) (by rw [base_eq]) (by decide)
  have t : Same (3*cost (gap base+1)) (edgeCost (trace 83).1 (trace 84).1) := by
    rw [stepCost]
    exact r.1.step s.1
  have eq : 3*(first+1)+1=2*gap (base+1) := by have := first_eq; omega
  have a := sumTerm l eq (s.1.scale 2)
  have b := sumTerm m second_eq (Same.ofMod (stable _ l).1)
  have c := sumTerm n third_eq (Same.ofMod (stable _ m).1)
  rw [score_eq]
  exact finish ((combineThree r.2 t a b c).then (Eq.symm check.2.2.2.1)) (by decide)

end
end BusyBeaver.Blanking.Eight.Arithmetic
