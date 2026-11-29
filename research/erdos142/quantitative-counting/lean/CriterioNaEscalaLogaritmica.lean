import GradeDePrecisaoFixa
import RecipientesEmTodosIntervalos
import ReducaoDaContagemEmIntervalos

/-! A sufficient extremal condition at every interval length. The probe m
may be any positive integer sequence with m(log n)/n tending to zero.
The conclusion is about the genuine family of all progression-free subsets. -/
namespace Erdos142NearScale
open Filter Finset Real Erdos142Seven Erdos142ScaleLoss Erdos142Counting Erdos142CountingTransfer
  Erdos142ContainerFamilies Erdos142DyadicGrid Erdos142MovingWindows Erdos142LargePrimes
  Erdos142RepeatedGrids Erdos142AllLengthContainers
open scoped Topology
set_option maxHeartbeats 2500000

def levelPlus (n : ℕ) : ℕ := Nat.log 2 n+1

noncomputable def load (m : ℕ → ℕ) (n : ℕ) : ℝ := (levelPlus n:ℝ)*(m n:ℝ)/(n:ℝ)

/-- For each precision choose a constant once, independent of both lengths. -/
theorem finite_comparison {k : ℕ} (hk : 3≤k) {η : ℝ} (ep : 0<η) (eu : η≤1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ {n m : ℕ}, 0<n → 0 < m →
      C*(levelPlus n:ℝ)*m≤η*n →
      Budget k n (η*(r k n:ℝ)) ((1+4*η)*((n:ℝ)*density k m)) := by
  have small : Tendsto (fun t : ℕ => coefficient k*rate (4*t)) atTop (𝓝 0) := by
    have grow : Tendsto (fun t : ℕ => 4*t) atTop atTop := tendsto_atTop.mpr
      (fun b => (eventually_ge_atTop b).mono (fun _ h => by omega))
    have pow := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)).comp grow
    simpa [Function.comp_def,rate] using (tendsto_const_nhds (x:=coefficient k)).mul pow
  obtain ⟨t,ht,low⟩ := ((eventually_ge_atTop (128*k)).and (small.eventually_lt_const ep)).exists
  let p := rate (32*t)
  have pp : 0<p := by dsimp [p,rate]; positivity
  have pu : p≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  let K := max (4^8) (⌈8/(η*p^(k-1))⌉₊)
  have kp : 0<K := lt_of_lt_of_le (by decide : 0<4^8) (le_max_left ..)
  have large : 8≤(K:ℝ)*(η*p^(k-1)) := by
    have c : 8/(η*p^(k-1))≤(K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (4^8) ⌈8/(η*p^(k-1))⌉₊))
    exact (div_le_iff₀ (by positivity)).mp c
  refine ⟨4*(K:ℝ),by positivity,?_⟩
  intro n m hn hm fits
  let j := Nat.log 2 n
  let q := levelPlus n
  let a := gridExponent K n
  let D : ℝ := (2:ℝ)^(2*a)
  have da := grid_step_range (n:=n) kp
  have dlo : (K:ℝ)*q ≤ D := by dsimp [q,D,a,levelPlus]; exact_mod_cast da.1
  have dhi : D≤4*((K:ℝ)*q) := by dsimp [q,D,a,levelPlus]; exact_mod_cast da.2
  have jq : (j:ℝ)≤(q:ℝ) := by exact_mod_cast (show j≤q by dsimp [j,q,levelPlus]; omega)
  have gap : 8*(j:ℝ)≤η*D*p^(k-1) := by
    have h := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) q)
    have v := mul_le_mul_of_nonneg_right dlo (mul_nonneg ep.le (pow_nonneg pp.le (k-1)))
    nlinarith only [jq,h,v]
  have pad : D*m≤η*n := (mul_le_mul_of_nonneg_right dhi (Nat.cast_nonneg (α:=ℝ) m)).trans
    ((le_of_eq (by dsimp [q]; ring)).trans fits)
  have old := coarse_envelope hk hn (2*t) (by omega)
  have cov := refine_rate (by omega : 1<k) old (allowed_rate hk ht)
    (fun _ sub cheap => near_grid (by omega : 1<k) hn hm (exponent_large (le_max_left ..))
      pp pu ep eu gap pad sub cheap)
  apply enlarge cov _ le_rfl
  apply (combine_bill (by omega : 0<t)).trans
  exact mul_le_mul_of_nonneg_right low.le (Nat.cast_nonneg (α:=ℝ) (r k n))

theorem eventual_comparison {k : ℕ} (hk : 3≤k) (m : ℕ→ℕ)
    (pos : ∀ᶠ n in atTop, 0 < m n) (short : Tendsto (load m) atTop (𝓝 0))
    {η : ℝ} (ep : 0<η) (eu : η≤1/2) :
    ∀ᶠ n in atTop, 1≤ratio k n ∧ ratio k n ≤ 2*η+(1+4*η)*(density k (m n)/density k n) := by
  obtain ⟨C,cp,comparison⟩ := finite_comparison hk ep eu
  filter_upwards [pos,eventually_ge_atTop 1,short.eventually_lt_const (div_pos ep cp)] with n mp np fit
  have nn : 0<(n:ℝ) := by exact_mod_cast np
  have fit' := (div_lt_div_iff₀ nn cp).mp fit
  have cover := comparison np mp (by nlinarith only [fit'])
  exact count_from_budget hk np ep.le cover

theorem smooth_implies_sharp {k : ℕ} (hk : 3≤k) (m : ℕ→ℕ)
    (pos : ∀ᶠ n in atTop, 0 < m n) (short : Tendsto (load m) atTop (𝓝 0))
    (smooth : Tendsto (fun n => density k (m n)/density k n) atTop (𝓝 1)) :
    Tendsto (ratio k) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact (eventual_comparison hk m pos short (η:=1/2) (by norm_num) le_rfl).mono
      (fun _ h => hz.trans_le h.1)
  · intro z hz
    let η := min ((z-1)/16) (1/4)
    have ep : 0<η := lt_min (by linarith) (by norm_num)
    have eu : η≤1/2 := (min_le_right ..).trans (by norm_num)
    have s := smooth.eventually_lt_const (show (1:ℝ)<1+η by linarith)
    filter_upwards [eventual_comparison hk m pos short ep eu,s] with n bound dens
    have prod := mul_lt_mul_of_pos_left dens (by positivity : 0<1+4*η)
    have first : η≤(z-1)/16 := min_le_left .. 
    have second : η≤1/4 := min_le_right ..
    nlinarith only [bound.2,prod,first,mul_nonneg ep.le (sub_nonneg.mpr second),hz]

#print axioms finite_comparison
#print axioms smooth_implies_sharp
end Erdos142NearScale
