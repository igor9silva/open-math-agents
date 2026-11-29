import ModuloDeContinuidade
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Uniform almost-Lipschitz upper bounds, and the exact obstruction to a
Lipschitz bound. At k=3 the endpoint fails unconditionally by Mathlib's
Roth theorem. At general k it follows from the classical density-zero input. -/
namespace Erdos142Modulus
open Finset Filter Real Asymptotics Erdos142ScaleLoss ProgressionProduct
open scoped Topology
set_option maxHeartbeats 2300000

theorem exponential_bounds {k q : ℕ} (hk : 3≤k) (qp : 0<q) :
    1/(q:ℝ) ≤ modulus k q ∧ modulus k q ≤ 2*exp (4*sqrt (log (q:ℝ)))/(q:ℝ) := by
  have qq : 0<(q:ℝ) := by exact_mod_cast qp
  have rp : 0<(r k q:ℝ) := by exact_mod_cast positive hk qp
  obtain ⟨lo,up,half⟩ := sharp_modulus hk qp
  refine ⟨(one_div_le_one_div_of_le rp (by exact_mod_cast interval_cap k q)).trans lo,(up.trans half).trans ?_⟩
  have be := (le_div_iff₀ qq).mp (behrend_density hk q qp)
  have rewrite : (-4:ℝ)*sqrt (log (q:ℝ))= -(4*sqrt (log (q:ℝ))) := by ring
  rw [rewrite,exp_neg] at be
  have pos := exp_pos (4*sqrt (log (q:ℝ)))
  have b : (q:ℝ)≤(r k q:ℝ)*exp (4*sqrt (log (q:ℝ))) := (div_le_iff₀ pos).mp
    ((le_of_eq (by ring : (q:ℝ)/exp (4*sqrt (log (q:ℝ)))=(exp (4*sqrt (log (q:ℝ))))⁻¹*(q:ℝ))).trans be)
  apply (div_le_div_iff₀ rp qq).mpr
  nlinarith only [b]

/-- All exponents below one work uniformly even in the progression length. -/
theorem holder {k q : ℕ} (hk : 3≤k) (qp : 0<q) {ε : ℝ} (ep : 0<ε) :
    modulus k q ≤ 2*exp (4/ε)*(q:ℝ)^(ε-1) := by
  have qq : 0<(q:ℝ) := by exact_mod_cast qp
  have lq : 0≤log (q:ℝ) := log_nonneg (by exact_mod_cast qp)
  have square := sq_nonneg (ε*sqrt (log (q:ℝ))-2)
  have id := Real.sq_sqrt lq
  have eq := congrArg (fun z:ℝ => ε^2*z) id
  have cost : 4*sqrt (log (q:ℝ))≤ ε*log (q:ℝ)+4/ε := by
    have grow := (le_div_iff₀ ep).mpr (by nlinarith only [square,eq] :
      (4*sqrt (log (q:ℝ))-ε*log (q:ℝ))*ε≤4)
    linarith only [grow]
  have cap := (exponential_bounds hk qp).2
  have expcost := exp_le_exp.mpr cost
  rw [exp_add, mul_comm ε, ←rpow_def_of_pos qq] at expcost
  apply cap.trans
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left expcost (by norm_num : (0:ℝ)≤2)) qq.le
  apply h.trans_eq
  rw [rpow_sub qq,rpow_one]
  ring

theorem scaled_diverges {k : ℕ} (hk : 3≤k) (zero : Tendsto (density k) atTop (𝓝 0)) :
    Tendsto (fun q : ℕ => (q:ℝ)*modulus k q) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  let b := max C 1
  have bp : 0<b := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  filter_upwards [eventually_ge_atTop 1,zero.eventually_lt_const (one_div_pos.mpr bp)] with q qp sm
  have rp : 0<(r k q:ℝ) := by exact_mod_cast positive hk qp
  have qq : 0<(q:ℝ) := by exact_mod_cast qp
  have sm' := (div_lt_div_iff₀ qq bp).mp sm
  have inv : b<(q:ℝ)/(r k q:ℝ) := (lt_div_iff₀ rp).mpr (by nlinarith only [sm'])
  have prod := mul_le_mul_of_nonneg_left (sharp_modulus hk qp).1 qq.le
  exact (le_max_left C 1).trans (inv.le.trans (by simpa [div_eq_mul_inv] using prod))

theorem roth_upper (n : ℕ) : r 3 n ≤ rothNumberNat (n+1) := by
  obtain ⟨A,sub,free,sz⟩ := extremizer (k:=3) (by decide) n
  have no := no_positive_step (by decide : 1<3) free
  have forbid {a b c : ℕ} (ha : a∈A) (hb : b∈A) (hc : c∈A) (lt : a<c) (eq : a+c=b+b) : False := by
    apply no ⟨a,b-a,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using ha
    · simpa [show a+(b-a)=b by omega] using hb
    · simpa only [Finset.mem_coe,show a+2*(b-a)=c by omega] using hc
  have good : ThreeAPFree (A:Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact forbid ha hb hc lt eq
    · exact forbid hc hb ha gt (by omega)
  exact good.le_rothNumberNat A (fun x hx => by have h := (mem_Icc.mp (sub hx)).2; omega) sz

theorem roth_zero : Tendsto (density 3) atTop (𝓝 0) := by
  have raw := rothNumberNat_isLittleO_id.tendsto_div_nhds_zero
  have small := raw.comp (tendsto_add_atTop_nat 1)
  have van : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have full := small.mul ((tendsto_const_nhds (x:=(1:ℝ))).add van)
  simp only [zero_mul] at full
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds full
  · exact Eventually.of_forall (fun _ => by unfold density; positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nz : 0<(n:ℝ) := by exact_mod_cast hn
    have up := div_le_div_of_nonneg_right (by exact_mod_cast roth_upper n : (r 3 n:ℝ)≤rothNumberNat (n+1)) nz.le
    apply up.trans_eq
    change _= ((rothNumberNat (n+1):ℝ)/((n+1:ℕ):ℝ))*(1+1/(n:ℝ))
    push_cast; field_simp

theorem endpoint_three : Tendsto (fun q : ℕ => (q:ℝ)*modulus 3 q) atTop atTop :=
  scaled_diverges (by decide) roth_zero

#print axioms holder
#print axioms endpoint_three
end Erdos142Modulus
