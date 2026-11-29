import CamadasRankin
import RegularidadeMovel

/-! Quantitative one-dimensional Rankin bound at the dyadic scales required
for the moving-window theorem. Both digit box dimensions are u. -/
namespace Erdos142Rankin
open Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142MovingBudget Erdos142MovingWindows
open scoped Topology
set_option maxHeartbeats 2400000

private theorem simplify_ratio (u : ℕ) (E D : ℝ) (u₀ : 0 < (u:ℝ)) (E₀ : 0 < E) :
    D^u*(E^u/((u:ℝ)*E^2))/(2*(4*E)^u) =
      (2*D)^u/((2:ℝ)^(3*u)*(2*(u:ℝ)*E^2)) := by
  rw [pow_mul,show (2:ℝ)^3=2*4 by norm_num]
  simp only [mul_pow]
  field_simp

theorem dyadic_rankin {k : ℕ} (hk : 5 ≤ k) (u : ℕ) (hu : 1 ≤ u) :
    budget k 2 (2*u^3) ≤ 15*(u:ℝ) := by
  let D := 2^(2*u^2)
  let B := 2*D
  let E := 2^(5*u)
  let V := 4*E
  let Y := V^u
  have u₀ : 0 < (u:ℝ) := by exact_mod_cast hu
  have E₀ : 0 < (E:ℝ) := by dsimp [E]; positivity
  have many : u ≤ 2^u := (show u < 2^u from Nat.lt_two_pow_self).le
  have fits : u*D^2 ≤ Y := by
    calc
      _ ≤ 2^u*D^2 := Nat.mul_le_mul_right _ many
      _ = 2^(u+(2*u^2)*2) := by dsimp [D]; rw [←pow_mul,pow_add]
      _ ≤ 2^((2+5*u)*u) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ = Y := by dsimp [Y,V,E]; rw [pow_mul,pow_add]; rfl
  obtain ⟨S,room,free,size⟩ := radius_set u E V (by dsimp [V,E]; positivity) (le_refl V)
  have avg := shell_bound (B:=B) hk (by dsimp [B,D]; positivity) (le_refl B)
    (by dsimp [Y,V,E]; positivity) room fits free
  have lower : (D:ℝ)^u*((E:ℝ)^u/((u:ℝ)*E^2))/(2*(4*(E:ℝ))^u) ≤ r k (B^u) := calc
    _ ≤ (D:ℝ)^u*S.card/(2*(4*(E:ℝ))^u) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left size (by positivity)) (by positivity)
    _ ≤ _ := by simpa only [Y,V,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using avg
  rw [simplify_ratio u E D u₀ E₀] at lower
  have den : 0 < (2:ℝ)^(3*u)*(2*(u:ℝ)*E^2) := by positivity
  have scaled := (div_le_iff₀ den).mp lower
  have factor : 2^(3*u)*(2*u*E^2) ≤ 2^(15*u) := calc
    _ ≤ 2^(3*u)*(2*(2^u)*E^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 many))
    _ = 2^((3*u)+(1+u+(5*u)*2)) := by
      dsimp [E]
      rw [←pow_mul,show (2:ℕ)*2^u=2^(1+u) by rw [pow_add,pow_one],←pow_add,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have realFactor : (2:ℝ)^(3*u)*(2*(u:ℝ)*E^2) ≤ (2:ℝ)^(15*u) := by exact_mod_cast factor
  have cost : ((B^u:ℕ):ℝ) ≤ (r k (B^u):ℝ)*(2:ℝ)^(15*u) := by
    have eq : ((B^u:ℕ):ℝ)=(2*(D:ℝ))^u := by simp [B]
    rw [eq]
    exact scaled.trans (mul_le_mul_of_nonneg_left realFactor (by positivity))
  have positive : 0 < ((B^u:ℕ):ℝ) := by dsimp [B,D]; positivity
  have dens : 1/(2:ℝ)^(15*u) ≤ density k (B^u) := by
    apply (div_le_div_iff₀ (by positivity) positive).mpr
    simpa only [one_mul] using cost
  have logd := log_le_log (by positivity) dens
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at logd
  have N : B^u=2^(2*u^3+u) := by
    dsimp [B,D]
    rw [show (2:ℕ)*2^(2*u^2)=2^(1+2*u^2) by rw [pow_add,pow_one],←pow_mul]
    congr 1; ring
  have logle : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (budget_mono (by omega : 3 ≤ k) (by decide : 0 < 2) (by omega : 2*u^3 ≤ 2*u^3+u)).trans
  unfold budget Erdos142ScaleBlocks.D
  rw [←N]
  push_cast at logd
  nlinarith only [logd,mul_le_mul_of_nonneg_left logle (by positivity : 0 ≤ 15*(u:ℝ))]

/-- No external lower-bound assumption is needed in this specialization. -/
theorem moving_five {k : ℕ} (hk : 5 ≤ k) :
    Filter.Tendsto (fun N : ℕ => Erdos142DyadicMass.mass (bad k 6) N/log (N:ℝ)) Filter.atTop (𝓝 0) := by
  apply moving_zero (a:=4) (by omega : 3 ≤ k) (by decide) (by decide) (by decide) 15 (by norm_num)
  intro q hq
  have h := dyadic_rankin hk (q^4) (Nat.one_le_pow 4 q (by omega))
  simpa only [←pow_mul,Nat.cast_pow] using h

#print axioms dyadic_rankin
#print axioms moving_five
end Erdos142Rankin
