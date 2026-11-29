import LimiteDosFatoresFinitos
import LimiarDeCinco

namespace Erdos142PrefixCompactness
open Erdos142Seven Erdos142TernaryAssembly Filter
open scoped Topology

theorem best_le_ratio {p k : ℕ} (hp : 1≤p) (hk : 2*((5*p)/2+1)+1≤k) :
    bestFactor k ≤ ((p:ℝ)+1)/p := by
  obtain ⟨A,inf,safe,bound,_⟩ := Erdos142NarrowGaps.improved_threshold p k hp hk
  apply (best_is_attained (k:=k) (by omega)).2
  refine ⟨A,inf,safe,?_⟩
  intro n
  have pos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have h : (p:ℝ)*r k n ≤ ((p:ℝ)+1)*count A n := by exact_mod_cast bound n
  calc
    (r k n:ℝ) = ((p:ℝ)*r k n)/p := by field_simp
    _ ≤ (((p:ℝ)+1)*count A n)/p := div_le_div_of_nonneg_right h pos.le
    _ = ((p:ℝ)+1)/p*count A n := by ring

theorem long_lengths_converge : Tendsto bestFactor atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨p,large⟩ := exists_nat_gt (max (1/ε) 1)
  have pp : (1:ℝ)<p := (le_max_right _ _).trans_lt large
  have hp : 1≤p := by exact_mod_cast pp.le
  have pos : 0<(p:ℝ) := by linarith
  have h := (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt large)
  have small : (1:ℝ)/p<ε := (div_lt_iff₀ pos).mpr (by linarith only [h])
  refine ⟨2*((5*p)/2+1)+1,fun k hk => ?_⟩
  have lo := (best_range (k:=k) (by omega)).1
  have hi := best_le_ratio hp hk
  have identity : ((p:ℝ)+1)/p=1+1/p := by field_simp
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith only [hi,identity,small]

#print axioms long_lengths_converge
end Erdos142PrefixCompactness
