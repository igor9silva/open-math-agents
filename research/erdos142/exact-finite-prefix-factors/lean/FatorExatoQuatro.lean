import IntervaloW21
import FronteiraPara4Termos
import TestemunhasDePrefixos
import LimiteDosFatoresFinitos

namespace Erdos142ExactFourPrefixes
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142Wagstaff Erdos142PrefixWitnesses Erdos142PrefixFrontier Erdos142PrefixCompactness
set_option maxRecDepth 20000

private def baseline (n : ℕ) := (#[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20] : Array ℕ).getD n 0
private theorem widths : ∀ i : Fin 37,i.val<prior 22 (baseline i.val+1) := by decide +kernel
private theorem table {n : ℕ} (hn : n≤36) : r 4 n≤baseline n := by
  by_contra! high
  exact (not_le_of_gt (widths ⟨n,by omega⟩)) (ready22 _ _ high)

private def W : Finset ℕ := maskSet 38 (2*79697138359)
private theorem room : W⊆Icc 1 38 := by decide +kernel
private theorem good : (W:Set ℕ).IsAPOfLengthFree 4 := safe_witness (by decide) W room (by decide +kernel)
private theorem numeric : ∀ i : Fin 39,6*(baseline (min i.val 36)+(i.val-36)) ≤ 7*(W.filter (fun x : ℕ => x ≤ (i : ℕ))).card := by decide +kernel

private theorem shadow : (7/6:ℝ)∈finiteFactors 4 38 := by
  refine ⟨W,room,good,?_⟩
  intro n hn
  have split : n=min n 36+(n-36) := by omega
  have bound := (ProgressionProduct.maxCard_add_le 4 (min n 36) (n-36)).trans
    (Nat.add_le_add (table (Nat.min_le_right _ _)) (Erdos142ScaleLoss.interval_cap 4 (n-36)))
  rw [←split] at bound
  change r 4 n ≤ _ at bound
  have mul := (Nat.mul_le_mul_left 6 bound).trans (numeric ⟨n,by omega⟩)
  rw [counted (fun x hx => (mem_Icc.mp (room hx)).1)]
  have real : 6*(r 4 n:ℝ)≤7*((W.filter (fun x : ℕ => x ≤ n)).card:ℝ) := by exact_mod_cast mul
  linarith

theorem exact_on_horizons {H : ℕ} (lo : 27≤H) (hi : H≤38) : IsLeast (finiteFactors 4 H) (7/6) := by
  refine ⟨shorten hi shadow,?_⟩
  rintro c ⟨S,_,safe,bound⟩
  exact Erdos142Frontier4.factor_lower safe (fun n hn => bound n (hn.trans lo))

#print axioms exact_on_horizons
end Erdos142ExactFourPrefixes
