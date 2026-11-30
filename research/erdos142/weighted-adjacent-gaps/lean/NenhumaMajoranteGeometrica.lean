import EscalasBehrend

/-! Behrend prevents the extremal sizes at ternary cutoffs from being
bounded eventually by any geometric sequence with ratio less than three. -/
namespace Erdos142TernaryAssembly
open Real Erdos142Seven Erdos142ScaleLoss
set_option maxHeartbeats 1900000

theorem no_smaller_base {k : ℕ} (hk : 3≤k) {b C : ℝ} (bp : 0<b) (small : b<3) (cp : 0<C) (J : ℕ) :
    ¬∀ j≥J,(r k (3^j):ℝ)≤C*b^j := by
  intro cap
  let x := log (3:ℝ)
  let d := x-log b
  have xp : 0<x := log_pos (by norm_num)
  have dp : 0<d := sub_pos.mpr (log_lt_log bp small)
  obtain ⟨n,large⟩ := exists_nat_gt ((2*log C+16*x/d)/d)
  let j := J+n
  have np : (n:ℝ)≤j := by exact_mod_cast (Nat.le_add_left n J)
  have margin : 2*log C+16*x/d<(j:ℝ)*d := ((div_lt_iff₀ dp).mp large).trans_le (mul_le_mul_of_nonneg_right np dp.le)
  have low := behrend_density hk (3^j) (pow_pos (by decide) _)
  change exp (-4*sqrt (log ((3^j:ℕ):ℝ)))≤(r k (3^j):ℝ)/((3^j:ℕ):ℝ) at low
  push_cast at low
  rw [log_pow] at low
  have both := ((le_div_iff₀ (by positivity : 0<(3:ℝ)^j)).mp low).trans (cap j (by dsimp [j]; omega))
  have logs := log_le_log (mul_pos (exp_pos _) (by positivity)) both
  rw [log_mul (exp_ne_zero _) (pow_ne_zero _ (by norm_num)),log_exp,log_pow,
    log_mul cp.ne' (pow_ne_zero _ bp.ne'),log_pow] at logs
  let v := sqrt ((j:ℝ)*x)
  have sq : v^2=(j:ℝ)*x := sq_sqrt (mul_nonneg (Nat.cast_nonneg _) xp.le)
  have slack : 8*x*d*v≤x*d^2*j+16*x^2 := by
    have eq := congrArg (fun y:ℝ => d^2*y) sq
    nlinarith only [sq_nonneg (d*v-4*x),eq]
  have cost : 8*v≤(j:ℝ)*d+16*x/d := by
    apply (mul_le_mul_iff_right₀ (mul_pos xp dp)).mp
    have cancel : ((j:ℝ)*d+16*x/d)*(x*d)=x*d^2*j+16*x^2 := by field_simp
    rw [mul_comm (x*d) ((j:ℝ)*d+16*x/d),cancel]
    nlinarith only [slack]
  change -4*v+(j:ℝ)*x≤log C+(j:ℝ)*log b at logs
  have diff : (j:ℝ)*d=(j:ℝ)*x-(j:ℝ)*log b := by dsimp [d]; ring
  linarith only [logs,diff,cost,margin]

#print axioms no_smaller_base
end Erdos142TernaryAssembly
