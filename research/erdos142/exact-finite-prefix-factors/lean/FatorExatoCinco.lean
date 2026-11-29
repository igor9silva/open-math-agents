import CertificadoCincoVinteTres
import FronteiraPara5Termos
import TestemunhasDePrefixos
import LimiteDosFatoresFinitos

namespace Erdos142ExactFivePrefixes
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixWitnesses Erdos142PrefixCompactness Erdos142MissingSites
set_option maxRecDepth 20000

private theorem five : r 5 5 ≤ 4 := upper (k:=5) (n:=5) (t:=1) (by decide)
  (pack {(1,1)} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem blocks (q s : ℕ) : r 5 (5*q+s)≤4*q+s := by
  induction q with
  | zero => simpa using Erdos142ScaleLoss.interval_cap 5 s
  | succ q ih =>
    calc
      r 5 (5*(q+1)+s) = r 5 (5+(5*q+s)) := by congr 1; ring
      _ ≤ r 5 5 + r 5 (5*q+s) := Erdos142Seven.subadditive _ _ _ (by decide)
      _ ≤ 4+(4*q+s) := Nat.add_le_add five ih
      _ = _ := by ring

private def cap (n : ℕ) := min (4*(n/5)+n%5) (16+(n-23))
private theorem ceiling (n : ℕ) : r 5 n ≤ cap n := by
  apply Nat.le_min.mpr
  constructor
  · simpa only [show 5*(n/5)+n%5=n by omega] using blocks (n/5) (n%5)
  · have room : n≤23+(n-23) := by omega
    exact ((ProgressionProduct.maxCard_monotone 5 room).trans (Erdos142Seven.subadditive _ _ _ (by decide))).trans
      (Nat.add_le_add Erdos142Five23.upper23 (Erdos142ScaleLoss.interval_cap 5 _))

private def W : Finset ℕ := maskSet 27 (2*394509807)
private theorem room : W⊆Icc 1 27 := by decide +kernel
private theorem good : (W:Set ℕ).IsAPOfLengthFree 5 := safe_witness (by decide) W room (by decide +kernel)
private theorem numeric : ∀ i : Fin 28,15*cap i.val ≤ 16*(W.filter (fun x : ℕ => x ≤ (i : ℕ))).card := by decide +kernel

private theorem shadow : (16/15:ℝ)∈finiteFactors 5 27 := by
  refine ⟨W,room,good,?_⟩
  intro n hn
  have mul := (Nat.mul_le_mul_left 15 (ceiling n)).trans (numeric ⟨n,by omega⟩)
  rw [counted (fun x hx => (mem_Icc.mp (room hx)).1)]
  have real : 15*(r 5 n:ℝ)≤16*((W.filter (fun x : ℕ => x ≤ n)).card:ℝ) := by exact_mod_cast mul
  linarith

theorem exact_on_horizons {H : ℕ} (lo : 25≤H) (hi : H≤27) : IsLeast (finiteFactors 5 H) (16/15) := by
  refine ⟨shorten hi shadow,?_⟩
  rintro c ⟨S,_,safe,bound⟩
  exact Erdos142Frontier5.factor_lower safe (fun n hn => bound n (hn.trans lo))

#print axioms exact_on_horizons
end Erdos142ExactFivePrefixes
