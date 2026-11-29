import GradePolilogaritmica

/-! A sufficient purely extremal condition at every interval length for the
sharp Cameron--Erdős count. This is a quantitative finite analogue of the
regularity criterion in the earlier manuscript of Pollard and Codex. -/
namespace Erdos142RepeatedGrids
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142Counting Erdos142CountingTransfer
  Erdos142ContainerFamilies Erdos142DyadicGrid Erdos142MovingWindows
open scoped Topology
set_option maxHeartbeats 1700000

theorem count_from_budget {k n m : ℕ} (hk : 3≤k) (hn : 0<n) {a b : ℝ}
    (ap : 0≤a) (cover : Budget k n (a*(r k n:ℝ)) (b*((n:ℝ)*density k m))) :
    1≤ratio k n ∧ ratio k n ≤ 2*a+b*(density k m/density k n) := by
  obtain ⟨C,cov,size,cnt⟩ := cover
  have h := log_count_bounds (by omega : 1<k) cov _ (fun B hb => (size B hb).2)
  have l₂ : 0<log (2:ℝ) := log_pos (by norm_num)
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<density k n := (exp_pos _).trans_le (behrend_density hk n hn)
  have rp := (div_pos_iff_of_pos_right nn).mp dp
  have den := mul_pos rp l₂
  have trans := h.2.trans (add_le_add cnt le_rfl)
  have eq : density k m/density k n*(r k n:ℝ)=(n:ℝ)*density k m := by
    unfold density
    field_simp [nn.ne',rp.ne']
  have bound := mul_le_mul_of_nonneg_left log_two_bounds.1
    (show 0≤2*a*(r k n:ℝ) by positivity)
  refine ⟨(le_div_iff₀ den).mpr (by simpa using h.1),(div_le_iff₀ den).mpr ?_⟩
  apply trans.trans
  have hit := congrArg (fun z : ℝ => b*z*log 2) eq
  nlinarith only [bound,hit]

theorem every_length_inequality {k : ℕ} (hk : 3≤k) :
    ∀ᶠ n : ℕ in atTop, let q : ℝ := (Nat.log 2 n+1:ℕ)
      1≤ratio k n ∧ ratio k n ≤ 2*(costConstant k/q)+
        (1+4/q)*(density k (gridLength k n)/density k n) := by
  filter_upwards [at_every_length hk,eventually_ge_atTop 1] with n cov hn
  let q : ℝ := (Nat.log 2 n+1:ℕ)
  have cap : costConstant k*(r k n:ℝ)/q=costConstant k/q*(r k n:ℝ) := by ring
  change Budget k n (costConstant k*(r k n:ℝ)/q) _ at cov
  rw [cap] at cov
  apply count_from_budget hk hn _ cov
  dsimp [q,costConstant]; positivity

theorem smooth_implies_all_lengths {k : ℕ} (hk : 3≤k)
    (smooth : Tendsto (fun n => density k (gridLength k n)/density k n) atTop (𝓝 1)) :
    Tendsto (ratio k) atTop (𝓝 1) := by
  let q := fun n : ℕ => ((Nat.log 2 n+1:ℕ):ℝ)
  have lim : Tendsto q atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (level_atTop (by decide : 1<2)))
  have first := (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_const_nhds.div_atTop (a:=costConstant k) lim)
  have second := ((tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds.div_atTop (a:=(4:ℝ)) lim)).mul smooth
  have upper := first.add second
  simp only [mul_zero,add_zero,one_mul,zero_add] at upper
  have h := every_length_inequality hk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (h.mono (fun _ b => b.1)) (h.mono (fun _ b => b.2))

#print axioms every_length_inequality
#print axioms smooth_implies_all_lengths
end Erdos142RepeatedGrids
