import BlankingBeavers.Eight.Starts

/-!
Counter rules common to both eight-state variants. The parameter l is
an arbitrary prefix to the left of the separator, allowing a sentinel
to be composed of several marks.
-/
namespace BusyBeaver.Blanking.Eight
variable {flag : Bool}

def stage (l x k : Nat) := P (zeros k (ones x (O l))) 4

theorem consume (k l : Nat) :
    Segment flag (P (zeros k l) 4) (walk k) (P l (row k)) := by
  induction k generalizing l with
  | zero => exact .nil _
  | succ k ih =>
    have h : zeros (k+1) l=zeros k (O l) := by rw [zeros_add]; rfl
    obtain ⟨m,pos,e⟩ := row_even k
    rw [h,walk,row,e,show 2*(2*m)+4=4*m+4 by omega]
    have a := ih (O l)
    rw [e] at a
    exact a.append (double l m pos)

theorem round (l x k : Nat) :
    Segment flag (stage l (x+3) k) (cost k) (stage l x (width k)) := by
  let v := ones x (O l)
  have a := consume (flag:=flag) k (I (I (I v)))
  obtain ⟨m,_,e⟩ := row_even k
  rw [e] at a
  unfold stage cost width
  rw [e,show 3*(2*m)+21=6*m+21 by omega]
  exact a.append (triple v m)

theorem countdown (l i r : Nat) :
    Segment flag (stage l (3*i+r) 4) (duration i) (stage l r (gap i)) := by
  induction i generalizing r with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; exact .nil _
  | succ i ih =>
    rw [show 3*(i+1)+r=3*i+(r+3) by omega,duration,gap]
    exact (ih (r+3)).append (round l r (gap i))

theorem oneLeft (k : Nat) :
    Segment flag (stage (I 0) 1 k) (cost k+14) (stage (I 0) (row k+1) 4) := by
  have a := consume (flag:=flag) k (I (O (I 0)))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [cost,h,show walk k+(3*(2*m)+21)+14=walk k+(6*m+35) by omega]
  exact a.append (one m)

theorem twoLeft (k : Nat) :
    Segment flag (stage (I 0) 2 k) (cost k+12) (stage (I (I 0)) (row k) 4) := by
  have a := consume (flag:=flag) k (I (I (O (I 0))))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [cost,h,show walk k+(3*(2*m)+21)+12=walk k+(6*m+33) by omega]
  exact a.append (setup (I 0) m)

theorem finish (k : Nat) :
    Segment flag (stage (I (I 0)) 1 k) (walk k+(3*row k+16)) (cfg G 0 (I 0)) := by
  have a := consume (flag:=flag) k (I (O (I (I 0))))
  obtain ⟨m,_,h⟩ := row_even k
  rw [h] at a
  rw [h,show 3*(2*m)+16=6*m+16 by omega]
  exact a.append (terminal m)

theorem onePhase (i : Nat) :
    Segment flag (stage (I 0) (3*i+1) 4) (duration (i+1)+14)
      (stage (I 0) (3*after i+2) 4) := by
  have a := (countdown (flag:=flag) (I 0) i 1).append (oneLeft (gap i))
  rw [index_second,←Nat.add_assoc,←duration] at a
  exact a

theorem twoPhase (i : Nat) :
    Segment flag (stage (I 0) (3*i+2) 4) (duration (i+1)+12)
      (stage (I (I 0)) (3*after i+1) 4) := by
  have a := (countdown (flag:=flag) (I 0) i 2).append (twoLeft (gap i))
  rw [index_two,←Nat.add_assoc,←duration] at a
  exact a

def pre (i : Nat) := duration i+(walk (gap i)+(3*row (gap i)+16))

theorem pre_eq (i : Nat) : pre i+5=duration (i+1) := by
  rw [pre,duration.eq_2 i,cost]
  omega

theorem finalPhase (i : Nat) :
    Segment flag (stage (I (I 0)) (3*i+1) 4) (pre i) (cfg G 0 (I 0)) :=
  (countdown _ i 1).append (finish (gap i))

end BusyBeaver.Blanking.Eight
