import BlankFour.Motion

/-!
Returning to state A at the first blank is much more restrictive.
With translations allowed the longest excursion takes 121 steps.
If the head must also return to the origin, the maximum is 48.
-/
namespace BusyBeaver.BlankFour
open Merging Blanking Motion

/-- `1RB0RA_1LC0RB_0LD1LD_1LA0LA`. -/
def translated : Machine 4 := table 0x847bcb6657

/-- `1RB0RB_1LC0LD_1RA1LB_0LB0RA`. -/
def stationary : Machine 4 := table 0x952b3e66d7

namespace Motion

def endpoint (t m q r : Nat) :=
  !(Nat.beq q 0) ||
  ((Nat.ble t 90 || (Nat.beq t 121 && Nat.beq m 0x847bcb6657)) &&
   (!(Nat.beq t (Nat.mul 2 r)) || (Nat.beq t 48 && Nat.beq m 0x952b3e66d7)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked : longer.all (fun p => follow p.2 (endpoint p.1 p.2) p.1 0 0 0 0)=true := by
  decide +kernel

end Motion

variable {M : Machine 4} {t : Nat}

theorem Listed.starts (listed : Listed M t) (high : 90<t) (start : InA M t) :
    t=121 ∧ Isomorphic M translated := by
  obtain ⟨m,N,k,mem,iso,fit⟩ := listed
  obtain ⟨z,path,atA⟩ := iso.starts start
  have yes : follow m (endpoint t m) t 0 0 0 0=true := List.all_eq_true.mp checked _ mem
  obtain ⟨d,r,w,test,_⟩ := follow_sound (right:=0) fit (.blank 0) yes
  rw [walk_unique w path,atA] at test
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at test
  obtain ⟨ht,rfl⟩ := ((test.resolve_left (by decide)).1.resolve_left (by omega))
  have eq : N=translated := fit.fixed (by decide)
  exact ⟨ht,eq ▸ iso⟩

theorem Listed.repeats (listed : Listed M t) (start : AtStart M t) :
    t=48 ∧ Isomorphic M stationary := by
  obtain ⟨m,N,k,mem,iso,fit⟩ := listed
  have yes : follow m (endpoint t m) t 0 0 0 0=true := List.all_eq_true.mp checked _ mem
  obtain ⟨d,r,w,test,dist⟩ := follow_sound (right:=0) fit (.blank 0) yes
  rw [walk_unique w (iso.exact_start start)] at test dist
  have eq : t=Nat.mul 2 r := by
    change t=2*r
    simp only [Config.blank] at dist
    omega
  simp only [endpoint,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at test
  obtain ⟨ht,rfl⟩ := (test.resolve_left (by decide)).2.resolve_left (by simp [eq])
  have same : N=stationary := fit.fixed (by decide)
  exact ⟨ht,same ▸ iso⟩

theorem translated_run : CleansAt translated 121 ∧
    ∃ d, Walk translated (.blank 0) 121 d ∧ d.state=0 ∧ d.head=7 := by
  have yes : follow 0x847bcb6657 (fun q r => (q==0 && r==64)) 121 0 0 0 0=true :=
    by decide +kernel
  obtain ⟨d,r,w,test,dist⟩ := follow_sound (right:=0) (table_fits _) (.blank 0) yes
  simp at test
  simp only [Config.blank] at dist
  exact ⟨replay (table_fits _) (by decide +kernel),d,w,Fin.ext test.1,by omega⟩

theorem translated_in_A : InA translated 121 := by
  obtain ⟨d,w,q,_⟩ := translated_run.2
  exact ⟨d,w,q⟩

theorem stationary_run : CleansAt stationary 48 ∧ AtStart stationary 48 := by
  have run : CleansAt stationary 48 := replay (table_fits _) (by decide +kernel)
  have yes : follow 0x952b3e66d7 (fun q r => (q==0 && r==24)) 48 0 0 0 0=true :=
    by decide +kernel
  obtain ⟨⟨s,h,tape⟩,r,w,test,dist⟩ := follow_sound (right:=0) (table_fits _) (.blank 0) yes
  obtain ⟨_,_,⟨d,w',empty⟩,_⟩ := CleansAt.ordinary.mp run
  have eq := walk_unique w w'
  subst d
  have : s=0 ∧ r=24 := by
    simp at test
    exact ⟨Fin.ext test.1,test.2⟩
  obtain ⟨rfl,rfl⟩ := this
  have clear : tape=fun _ => false := funext empty
  have at0 : h=0 := by simp only [Config.blank] at dist; omega
  subst h tape
  exact ⟨run,w⟩

end BusyBeaver.BlankFour
