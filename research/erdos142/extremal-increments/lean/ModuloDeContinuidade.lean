import Erdos142Product
import EscalasBehrend

/-! A two-sided estimate for the optimal uniform relative-increment modulus
of the original Erdős extremal function. Builds on witeg4's product_lower
and uniform_increment. The lower witness is the first unit jump after Q.
https://github.com/witeg4/open-math-agents/blob/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean -/
namespace Erdos142Modulus
open Finset Real Erdos142ScaleLoss ProgressionProduct
set_option maxHeartbeats 1700000

def halfUp (q : ℕ) : ℕ := (q+1)/2

noncomputable def jump (k n h : ℕ) : ℝ := ((r k (n+h)-r k n:ℕ):ℝ)/(r k n:ℝ)

theorem positive {k n : ℕ} (hk : 3≤k) (hn : 0<n) : 0<r k n :=
  (full_short (k:=k) (n:=1) (by omega) (by omega)).trans (maxCard_monotone k hn)

theorem increment_bound {k q n h : ℕ} (hk : 3≤k) (fit : q*h≤n) :
    (r k (n+h)-r k n)*r k (halfUp q)≤r k n := by
  have inc : r k (n+h)≤r k n+r k h := maxCard_add_le k n h
  have pos : r k (n+h)-r k n≤r k h := by omega
  have step : 2*halfUp q-1≤q := by unfold halfUp; omega
  have cap := (Nat.mul_le_mul_right h step).trans fit
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ pos).trans ((product_lower hk (halfUp q) h).trans (maxCard_monotone k cap))

theorem upper {k q n h : ℕ} (hk : 3≤k) (qp : 0<q) (hp : 0<h) (fit : q*h≤n) :
    jump k n h ≤ 1/(r k (halfUp q):ℝ) := by
  have np : 0<n := (Nat.mul_pos qp hp).trans_le fit
  have rp : 0<(r k n:ℝ) := by exact_mod_cast positive hk np
  have sp : 0<(r k (halfUp q):ℝ) := by exact_mod_cast positive hk (show 0<halfUp q by unfold halfUp; omega)
  apply (div_le_div_iff₀ rp sp).mpr
  rw [one_mul]; exact_mod_cast increment_bound hk fit

/-- The very first subsequent unit increment realizes the reciprocal rₖ(Q).
It already occurs before 3Q, by replicating an extremal set twice. -/
theorem first_jump {k q : ℕ} (hk : 3≤k) (qp : 0<q) :
    ∃ n : ℕ, q≤n ∧ n<3*q ∧ r k n=r k q ∧ r k (n+1)=r k q+1 := by
  have rp := positive hk qp
  have two := full_short (k:=k) (n:=2) (by omega) (by omega)
  have gt : r k q < r k (3*q) := by
    have double := (Nat.mul_le_mul_right (r k q) two).trans (product_lower hk 2 q)
    norm_num at double
    omega
  let P := fun j : ℕ => r k q<r k (q+j+1)
  have exh : ∃ j : ℕ, P j := ⟨2*q-1,by dsimp [P]; rwa [show q+(2*q-1)+1=3*q by omega]⟩
  classical
  let j := Nat.find exh
  have hit : P j := Nat.find_spec exh
  have cap : j≤2*q-1 := Nat.find_min' exh (by dsimp [P]; rwa [show q+(2*q-1)+1=3*q by omega])
  have flat : r k (q+j)=r k q := by
    apply le_antisymm _ (maxCard_monotone k (by omega))
    by_cases z : j=0
    · simp [z]
    · have notprev := Nat.find_min exh (m:=j-1) (by change j-1<j; omega)
      change ¬r k q<r k (q+(j-1)+1) at notprev
      rw [show q+(j-1)+1=q+j by omega] at notprev
      exact not_lt.mp notprev
  have step : r k (q+j+1)≤r k (q+j)+r k 1 := maxCard_add_le k (q+j) 1
  have one : r k 1≤1 := interval_cap k 1
  change r k q<r k (q+j+1) at hit
  exact ⟨q+j,by omega,by omega,flat,by omega⟩

def increments (k q : ℕ) : Set ℝ := {z | ∃ n h : ℕ, 0<h ∧ q*h≤n ∧ z=jump k n h}
noncomputable def modulus (k q : ℕ) : ℝ := sSup (increments k q)

theorem sharp_modulus {k q : ℕ} (hk : 3≤k) (qp : 0<q) :
    1/(r k q:ℝ) ≤ modulus k q ∧ modulus k q ≤ 1/(r k (halfUp q):ℝ) ∧
      1/(r k (halfUp q):ℝ) ≤ 2/(r k q:ℝ) := by
  obtain ⟨n,fit,_,eq,next⟩ := first_jump hk qp
  have low : 1/(r k q:ℝ) ∈ increments k q :=
    ⟨n,1,by decide,by simpa using fit,by simp [jump,eq,next]⟩
  have bounds (x : ℝ) (hx : x∈increments k q) : x ≤ 1/(r k (halfUp q):ℝ) := by
    obtain ⟨a,b,hb,hab,rfl⟩ := hx
    exact upper hk qp hb hab
  have qq : q≤2*halfUp q := by unfold halfUp; omega
  have double := (maxCard_monotone k qq).trans (multiple_upper k 2 (halfUp q) (by omega))
  refine ⟨le_csSup ⟨_,fun _ h => bounds _ h⟩ low,csSup_le ⟨_,low⟩ bounds,?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast positive hk (show 0<halfUp q by unfold halfUp; omega))
    (by exact_mod_cast positive hk qp)).mpr
  simpa using (show (r k q:ℝ)≤2*(r k (halfUp q):ℝ) by exact_mod_cast double)

#print axioms first_jump
#print axioms sharp_modulus
end Erdos142Modulus
