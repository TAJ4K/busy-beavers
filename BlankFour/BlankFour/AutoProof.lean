import BlankFour.Language

/-! Proof of the finite automaton nonblanking criterion. -/

namespace BusyBeaver.BlankFour
open Merging Blanking

variable {M : Machine 4} {m k t s : Nat} {v : View 4}

theorem origin (ok : Dir s) (h : Clean M (.blank 0) t) :
    Clean (orient M s) (.blank 0) t := by
  rcases ok with rfl | rfl
  · simpa [orient,flip,View.blank,View.scan,Merging.push] using flip_run h
  · exact h

namespace Auto

theorem fwd (s : Nat) : Dir (forward s) := by
  unfold forward
  cases bit s 4
  · exact .inr rfl
  · exact .inl rfl

def Good (s : Nat) (v : View 4) :=
  ∀ i, Left s v.left i → Right s v.right (label s v.state.val i)

theorem bt_apply {p w q b j d u y : Nat} (ok : bt s p w q b j d=true)
    (one : bit (row s (label s p j) d) u=true)
    (two : bit (row s u w) y=true) :
    bit (row s (label s q (delta s j d)) b) y=true := by
  unfold bt at ok
  dsimp only at ok
  have yes := all_eq ok u (index_bound one)
  simp only [one,Bool.not_true,Bool.false_or,Nat.beq_eq] at yes
  exact subsumes yes two

theorem Valid.pre (ok : Valid m s) (fit : Fits M m k)
    (h : ∀ z, tick (orient M (forward s)) v=some z → Good s z) : Good s v := by
  intro i l
  have lo := l.bound ok
  let c := slot m v.state.val v.right
  have test' := ok.step v.state.val v.state.isLt v.scan
  have eq : slot m v.state.val v.scan.toNat=c := (scan_slot _ _ _).symm
  unfold test at test'
  rw [eq] at test'
  dsimp only at test'
  rw [←push_recover v.right]
  change Right s (Merging.push v.scan (v.right/2)) _
  cases works : Nat.ble 16 c with
  | false =>
    simp only [works,cond_false] at test'
    exact .push (all_eq test' i lo) (.sink_all ok _)
  | true =>
    have high := Nat.ble_eq.mp works
    have act := (fit.act (fwd s) v high).2
    have tail := h (v.move (action c (forward s))) (by rw [tick,act]; rfl)
    obtain ⟨de,_,_⟩ := decode_all high (slot_lt _ _ _)
    cases dir : Nat.beq (Nat.land c 2) (forward s) with
    | true =>
      simp only [works,dir,cond_true] at test'
      simp only [View.move,action,dir,if_true] at tail
      have next := tail _ (.push (c.testBit 0) l)
      rw [de,←low_one] at next
      exact .push (all_eq test' i lo) next
    | false =>
      simp only [works,dir,cond_true,cond_false] at test'
      simp only [View.move,action,dir,Bool.false_eq_true,if_false] at tail
      obtain ⟨j,rest,fst⟩ := l.pop ok
      have hi := rest.bound ok
      have next := tail _ rest
      obtain ⟨u,one,middle⟩ := next.pop ok (label_lt hi)
      obtain ⟨y,two,last⟩ := middle.pop ok (index_bound one)
      rw [de] at one
      rw [←low_one] at two
      have step := Bool.and_eq_true_iff.mp (all_eq test' j hi)
      have good : bt s (dest c) (Nat.land c 1) v.state.val v.scan.toNat j
          (v.left.testBit 0).toNat=true := by
        cases v.left.testBit 0
        · exact step.1
        · exact step.2
      rw [←fst]
      exact .push (bt_apply good one two) last


/-- A last erasure needs only the right language accepting the blank
tail. For an unknown instruction we require the whole right language. -/
theorem Valid.terminal {z : View 4} (ok : Valid m s) (fit : Fits M m k)
    (dirty : ¬Clear v) (one : tick (orient M (forward s)) v=some z)
    (clear : Clear z) : Good s v := by
  let c := slot m v.state.val v.right
  cases works : Nat.ble 16 c with
  | false =>
    intro i l
    have test' := ok.step v.state.val v.state.isLt v.scan
    have eq : slot m v.state.val v.scan.toNat=c := (scan_slot _ _ _).symm
    simp only [test,eq,works,cond_false] at test'
    rw [←push_recover v.right]
    exact .push (all_eq test' i (l.bound ok)) (.sink_all ok _)
  | true =>
    have key := (fit.act (fwd s) v (Nat.ble_eq.mp works)).2
    have eq : v.move (action c (forward s))=z := by
      simpa only [tick,key,Option.map,Option.some.injEq] using one
    subst z
    obtain ⟨x,y,_,write⟩ := lone dirty clear
    have no : bit (slot m v.state.val 1) 0 ≠ true := by
      rw [bit_eq,←y]
      change c.testBit 0≠true
      change c.testBit 0=false at write
      simp [write]
    intro i l
    rw [l.blank ok x,y]
    have hit := (ok.erase v.state.val v.state.isLt).resolve_left no
    exact .push (b:=true) hit (.done ok.bot)

theorem Valid.sound (ok : Valid m s) (fit : Fits M m k)
    (run : Clean (orient M (forward s)) v t)
    (nontrivial : ¬Clear v ∨ 1<t) : Good s v := by
  induction run with
  | last one clear => exact ok.terminal fit (nontrivial.resolve_right (by omega)) one clear
  | next one dirty _ ih =>
    apply ok.pre fit
    intro z h
    rw [one] at h
    cases h
    exact ih (.inl dirty)

theorem no_run (fit : Fits M m k) (check' : check m s=true)
    (run : Clean M (.blank 0) t) (lt : 1<t) : False := by
  have ok := checked check'
  have hit : Right s 0 0 := by
    have h := ok.sound fit (origin (fwd s) run) (.inr lt) 0 .zero
    change Right s 0 (0*size s+0) at h
    simpa using h
  have bound : 0<width s := by unfold width; exact Nat.zero_lt_succ _
  have final := hit.blank ok bound rfl
  rw [misses check'] at final
  contradiction

end Auto
end BusyBeaver.BlankFour
