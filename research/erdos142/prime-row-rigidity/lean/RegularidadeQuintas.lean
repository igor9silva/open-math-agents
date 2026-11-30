import DensidadeRankin
import LimiarMorris

/-! Logarithmic-density-one smoothness at the scale required for the
one-dimensional counting theorem of Morris, Ortega and Rué. All inputs
to the smoothness statement, including the Rankin construction, are proved. -/
namespace Erdos142TypicalSmoothness
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142MovingWindows
  Erdos142LogDensity Erdos142MorrisThreshold Erdos142DyadicMass Erdos142Rankin
open scoped Topology BigOperators

theorem typical {k : ℕ} (hk : 5 ≤ k) :
    Tendsto (fun N : ℕ => mass (fails k) N/log (N:ℝ)) atTop (𝓝 0) :=
  transfer (eventual_detection _) (moving_five hk)

open Classical in
/-- Harmonic mass of the exceptional positive lengths up to an arbitrary integer cutoff. -/
theorem explicit {k : ℕ} (hk : 5 ≤ k) :
    Tendsto (fun N : ℕ => (∑ n ∈ (Ico 1 N : Finset ℕ).filter (fun n : ℕ =>
      let m := ⌊(n:ℝ)*exp (-sqrt (log (n:ℝ)))⌋₊
      (r k n:ℝ)/n < (1-1/log (log (n:ℝ)))*((r k m:ℝ)/m)), 1/(n:ℝ))/log (N:ℝ)) atTop (𝓝 0) := by
  apply (typical hk).congr
  intro N
  apply congrArg (fun z : ℝ => z/log (N:ℝ))
  simp only [mass,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases yes : fails k n
  · rw [if_pos yes]
    symm
    apply if_pos
    exact yes
  · rw [if_neg yes]
    symm
    apply if_neg
    exact yes

#print axioms typical
#print axioms explicit
end Erdos142TypicalSmoothness
