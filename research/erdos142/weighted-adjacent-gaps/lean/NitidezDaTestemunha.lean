import FatorQuatroInfinito
import NenhumaMajoranteGeometrica

/-! For each fixed k the factor four is optimal for the ternary assembly.
The gap endpoints already force arbitrarily close approaches to four. -/
namespace Erdos142TernaryAssembly
open Real Erdos142Seven
set_option maxHeartbeats 1900000

theorem near_four {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 ≤ c) (ct : c < 4) (J : ℕ) :
    ∃ j≥J, c*(baseCount k j:ℝ) < (r k (2*3^j):ℝ) := by
  by_contra! cap
  let s := sqrt ((c+4)/2)
  have pos : 0 < s := sqrt_pos_of_pos (by linarith)
  have sq : s^2=(c+4)/2 := sq_sqrt (by linarith)
  have st : s < 2 := by nlinarith only [sq,ct,sq_nonneg (s-2)]
  let u (j : ℕ) : ℝ := r k (3^j)
  let B (j : ℕ) : ℝ := baseCount k j
  let v (j : ℕ) : ℝ := u j+s*B j
  have bp j : 0 ≤ B j := Nat.cast_nonneg _
  have up j : 0 ≤ u j := Nat.cast_nonneg _
  have vp j : 0 ≤ v j := add_nonneg (up j) (mul_nonneg pos.le (bp j))
  have step j (hj : J ≤ j) : v (j+1) ≤ (1+s)*v j := by
    have h := ProgressionProduct.maxCard_add_le k (3^j) (2*3^j)
    rw [show 3^j+2*3^j=3^(j+1) by rw [pow_succ]; ring] at h
    have h' : u (j+1) ≤ u j+(r k (2*3^j):ℝ) := by
      dsimp [u]; exact_mod_cast h
    have b' : B (j+1)=B j+u j := by simp [B,baseCount,u]
    have one := cap j hj
    change (r k (2*3^j):ℝ) ≤ c*B j at one
    have coeff : c*B j ≤ s^2*B j := mul_le_mul_of_nonneg_right (by linarith only [sq,ct]) (bp j)
    dsimp only [v]
    rw [b']
    nlinarith only [h',one,coeff]
  have iter (m : ℕ) : v (J+m) ≤ v J*(1+s)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have stp := step (J+m) (by omega)
      calc
        _  ≤  (1+s)*v (J+m) := stp
        _  ≤  (1+s)*(v J*(1+s)^m) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by rw [pow_succ]; ring
  apply no_smaller_base hk (b:=1+s) (C:=v J+1) (by linarith) (by linarith) (by linarith only [vp J]) J
  intro j hj
  have vs : u j ≤ v j := by exact le_add_of_nonneg_right (mul_nonneg pos.le (bp j))
  have it := iter (j-J)
  rw [Nat.add_sub_of_le hj] at it
  change u j ≤ _
  calc
    _  ≤  v J*(1+s)^(j-J) := vs.trans it
    _  ≤  (v J+1)*(1+s)^j := mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (by positivity) (by linarith only [vp J])

#print axioms near_four
end Erdos142TernaryAssembly
