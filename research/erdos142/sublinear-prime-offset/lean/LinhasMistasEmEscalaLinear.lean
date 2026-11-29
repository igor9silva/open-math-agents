import DesvioSublinearNosPrimos

namespace Erdos142SublinearPrimeOffset
open Erdos142FirstHorizon Erdos142PrimePlateau Erdos142MixedPlateau
set_option maxHeartbeats 1500000

theorem strict_mixed_rows {ε : ℝ} (pos : 0 < ε) : ∃ P : ℕ,∀ p ≥ P,p.Prime →
    ∀ c : ℕ,(1+ε)*(p:ℝ) ≤ c → (p-1)^2+c < w₂ p c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let R := max 4 N
  have rpos : 4 ≤ R := le_max_left _ _
  have big : 1 ≤ ε*R := by
    have step := (div_lt_iff₀ pos).mp hN
    have bigger := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ R by exact_mod_cast (le_max_right 4 N)) pos.le
    linarith
  obtain ⟨P,within⟩ := any_scale R rpos
  refine ⟨max P 3,fun p hp prime c colors => ?_⟩
  have rr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have budget : ((p/R:ℕ):ℝ)*R ≤ p := by exact_mod_cast Nat.div_mul_le_self p R
  have enough := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg p)
  have win : ((p/R:ℕ):ℝ) ≤ ε*p := by
    apply le_of_mul_le_mul_right _ rr
    nlinarith only [budget,enough]
  have need : p+p/R ≤ c := by
    have z : (p:ℝ)+(p/R:ℕ) ≤ c := by linarith
    exact_mod_cast z
  have ar := congrArg ((p-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at ar
  change (p-1)^2+(p-1)=start p at ar
  have F := within p (by omega) prime
  have pc : p ≤ c := (Nat.le_add_right p (p/R)).trans need
  obtain ⟨low,sharp⟩ := sharp_range prime ((le_max_right P 3).trans hp) pc
  omega

#print axioms strict_mixed_rows
end Erdos142SublinearPrimeOffset
