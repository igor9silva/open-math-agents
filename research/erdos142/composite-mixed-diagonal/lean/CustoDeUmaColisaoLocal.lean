import AusenciasEmOrdem

/-! If an interior hole spacing is k or k−1, a local block consumes k
units of the total spacing deficit. Every disjoint sufficiently long
block with a smaller deficit consequently has short interior spacings. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 1800000

def deficit (k : ℕ) (y : ℕ→ℕ) (i : ℕ) := k*i-y i

theorem advance {f : ℕ→ℕ} {a b s : ℕ} (ab : a ≤ b)
    (step : ∀ i,a ≤ i → i < b → f (i+1) ≤ f i+s) : f b ≤ f a+(b-a)*s := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have old:=ih (fun i ai ib => step i ai (by omega))
    have one:=step b h (by omega)
    rw [show b+1-a=(b-a)+1 by omega,Nat.succ_mul];omega

theorem accumulate {f : ℕ→ℕ} {a b s : ℕ} (ab : a ≤ b)
    (step : ∀ i,a ≤ i → i < b → f i+s ≤ f (i+1)) : f a+(b-a)*s ≤ f b := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have old:=ih (fun i ai ib => step i ai (by omega))
    have one:=step b h (by omega)
    rw [show b+1-a=(b-a)+1 by omega,Nat.succ_mul];omega

theorem deficit_eq {n c k : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < k) (hit : hits k n H) {i : ℕ} (ic : i ≤ c) :
    deficit k y i+y i=k*i := by
  have hi:=advance (a:=0) (b:=i) (s:=k) (Nat.zero_le _) (fun j _ ji => unit_gap h kp hit (ji.trans_le ic))
  rw [h.first,Nat.sub_zero,Nat.zero_add,Nat.mul_comm] at hi
  exact Nat.sub_add_cancel hi

theorem deficit_mono {n c k : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < k) (hit : hits k n H) {a b : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    deficit k y a ≤ deficit k y b := by
  have all_:=accumulate (f:=deficit k y) (s:=0) ab (by
    intro i ai ib
    have old:=deficit_eq h kp hit (i:=i) (by omega)
    have new_:=deficit_eq h kp hit (i:=i+1) (by omega)
    have step:=unit_gap h kp hit (j:=i) (by omega)
    rw [Nat.mul_succ] at new_;omega)
  simpa only [Nat.mul_zero,Nat.add_zero] using all_

/-- Every spacing strictly above the proposed stride has a divisor among
the available moduli. The lower bound 2 makes a collision meaningful. -/
def CoveredAbove (stride k d : ℕ) : Prop :=
  ∀ v, stride < v → v ≤ k → ∃ t, 2 ≤ t ∧ t ≤ d ∧ t ∣ v

theorem local_charge {stride k d n c l r j : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0 < k) (hit : hits k n H) (cover : CoveredAbove stride k d)
    (room : l+d+1 ≤ r) (rc : r ≤ c) (lj : l < j) (jr : j+1 < r) (bad : y j+stride < y (j+1)) :
    ∃ a b, l ≤ a ∧ b ≤ r ∧ b ≤ a+d+1 ∧ a < b ∧ deficit k y a+k ≤ deficit k y b := by
  have up:=unit_gap h kp hit (j:=j) (by omega)
  let v:=y (j+1)-y j
  have eq : y (j+1)=y j+v := by dsimp only [v];omega
  obtain ⟨t,t2,td,dvd⟩:=cover v (by omega) (by omega)
  have same : y j%t=y (j+1)%t := by
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod]
  let a:=max l (j+1-t)
  have al : l ≤ a := le_max_left ..
  have ar : a+t+1 ≤ r := by dsimp only [a];omega
  have short:=short_of_repeat (b:=a) h kp hit (by omega : 0 < t) (by omega)
    (by dsimp only [a];omega : a < j) (by dsimp only [a];omega) same
  have start:=deficit_eq h kp hit (i:=a) (by omega)
  have end_:=deficit_eq h kp hit (i:=a+t+1) (by omega)
  rw [Nat.mul_succ,Nat.mul_add] at end_
  exact ⟨a,a+t+1,al,ar,by omega,by omega,by omega⟩

#print axioms local_charge
end Erdos142OrderedSites
