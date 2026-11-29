import PressaoDeConjuntos
import ContagemPorCardinalidade

/-! Uniform logarithmic approximation of every coefficient of the independence
polynomial by the corresponding coefficient of one largest independent set.
The estimate includes the endpoint counting the extremizers themselves. -/
namespace Erdos142SizeProfile
open Finset Filter Real Erdos142Seven Erdos142TwoRounds Erdos142MovingWindows
  Erdos142WeightedCounting Erdos142DyadicMass Erdos142LogDensity
open scoped Topology
set_option maxHeartbeats 2100000

noncomputable def profileError (k n : ℕ) : ℝ :=
  (entropyConstant k+2+8*log (phase n:ℝ))/(phase n:ℝ)

theorem limiting_error (k : ℕ) : Tendsto (profileError k) atTop (𝓝 0) := by
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp phase_atTop
  have simple := tendsto_const_nhds.div_atTop (a:=entropyConstant k+2) lim
  have little := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lim
  have h := simple.add ((tendsto_const_nhds (x:=(8:ℝ))).mul little)
  change Tendsto (fun n : ℕ => (entropyConstant k+2+8*log (phase n:ℝ))/(phase n:ℝ)) atTop (𝓝 0)
  simpa [Function.comp_def,add_div,mul_div_assoc] using h

theorem excess_binomial {q R N : ℕ} (large : 8≤q) (rN : R≤N)
    (cap : (N:ℝ) ≤ (1+8/(q:ℝ))*R) :
    log (N.choose R:ℝ) ≤ (R:ℝ)*((2+8*log (q:ℝ))/q) := by
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have eight : (8:ℝ)≤q := by exact_mod_cast large
  have lq : 0≤log (q:ℝ) := log_nonneg (by linarith)
  have hN : N-R ≤ N := Nat.sub_le _ _
  have bt := binomial_tilt hN (show 0<1/(q:ℝ) by positivity)
  rw [Nat.choose_symm rN] at bt
  rw [log_div (by norm_num) qp.ne',log_one,zero_sub,mul_neg,sub_neg_eq_add] at bt
  have l := log_le_sub_one_of_pos (show 0<1+1/(q:ℝ) by positivity)
  have l' : log (1+1/(q:ℝ)) ≤ 1/q := by linarith
  have bound : (N:ℝ) ≤ 2*R := cap.trans (mul_le_mul_of_nonneg_right
    (by linarith only [(div_le_one qp).mpr eight] : 1+8/(q:ℝ)≤2) (Nat.cast_nonneg R))
  have delta : ((N-R:ℕ):ℝ) ≤ (8/(q:ℝ))*R := by
    rw [Nat.cast_sub rN]; linarith only [cap]
  exact bt.trans (calc
    _ ≤ (N:ℝ)*(1/q)+((N-R:ℕ):ℝ)*log q :=
      add_le_add (mul_le_mul_of_nonneg_left l' (Nat.cast_nonneg _)) le_rfl
    _ ≤ (2*(R:ℝ))*(1/q)+(8/(q:ℝ)*R)*log q :=
      add_le_add (mul_le_mul_of_nonneg_right bound (by positivity)) (mul_le_mul_of_nonneg_right delta lq)
    _ = _ := by ring)

theorem simultaneous_layers {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n) :
    ∀ s ≤ r k n, 0 ≤ log ((layer k n s).card:ℝ)-log ((r k n).choose s:ℝ) ∧
      log ((layer k n s).card:ℝ)-log ((r k n).choose s:ℝ) ≤ (r k n:ℝ)*profileError k n := by
  obtain ⟨C,cov,sizes,small⟩ := typical_cover hk data good
  let R := r k n
  let q := phase n
  let N := ⌊(1+8/(q:ℝ))*(R:ℝ)⌋₊
  have large : 8≤q := data.large
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have base : (R:ℝ) ≤ (1+8/(q:ℝ))*(R:ℝ) := by
    have h := mul_nonneg (show 0≤8/(q:ℝ) by positivity) (Nat.cast_nonneg (α:=ℝ) R)
    linarith only [h]
  have rN : R≤N := Nat.le_floor base
  have cap : (N:ℝ)≤(1+8/(q:ℝ))*(R:ℝ) := Nat.floor_le (by positivity)
  have bin := excess_binomial large rN cap
  obtain ⟨A,ha,_⟩ := Erdos142Counting.extremizer (n:=n) (by omega : 1<k)
  obtain ⟨B,hB,_⟩ := cov A ha
  have cp : 0<(C.card:ℝ) := by exact_mod_cast card_pos.mpr (show C.Nonempty from ⟨B,hB⟩)
  intro s hs
  have pos : 0<(R.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hs
  have posN : 0<(N.choose R:ℝ) := by exact_mod_cast Nat.choose_pos rN
  have lower : (R.choose s:ℝ) ≤ (layer k n s).card := by exact_mod_cast layer_lower (by omega : 1<k) s
  have raw := (layer_upper (s:=s) cov (fun B hb => Nat.le_floor (sizes B hb).2)).trans
    (Nat.mul_le_mul_left C.card (choose_inflation hs rN))
  have upper : ((layer k n s).card:ℝ) ≤ (C.card:ℝ)*((N.choose R:ℝ)*(R.choose s:ℝ)) := by
    exact_mod_cast raw
  have logs := log_le_log (pos.trans_le lower) upper
  rw [log_mul cp.ne' (mul_pos posN pos).ne',log_mul posN.ne' pos.ne'] at logs
  have sm : log (C.card:ℝ) ≤ entropyConstant k*(1/(q:ℝ))*(R:ℝ) := small
  constructor
  · exact sub_nonneg.mpr (log_le_log pos lower)
  · change _ ≤ (R:ℝ)*((entropyConstant k+2+8*log (q:ℝ))/q)
    linarith only [logs,sm,bin,show entropyConstant k*(1/(q:ℝ))*(R:ℝ)+(R:ℝ)*((2+8*log (q:ℝ))/q)=
      (R:ℝ)*((entropyConstant k+2+8*log (q:ℝ))/q) by ring]

theorem uniform_profile {k : ℕ} (hk : 3≤k) :
    ∃ G : Set ℕ, Tendsto (fun X : ℕ => mass (fun n => n∉G) X/log (X:ℝ)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in (atTop ⊓ 𝓟 G), ∀ s ≤ r k n,
        0 ≤ log ((layer k n s).card:ℝ)-log ((r k n).choose s:ℝ) ∧
        log ((layer k n s).card:ℝ)-log ((r k n).choose s:ℝ) ≤ ε*(r k n:ℝ) := by
  refine ⟨{n | ¬bad k 4 n},?_,?_⟩
  · simpa only [Set.mem_ofPred_eq,not_not] using behrend_moving hk
  · intro ε e
    rw [eventually_inf_principal]
    filter_upwards [eventually_ready hk,(limiting_error k).eventually_lt_const e] with n data err good s hs
    obtain ⟨low,high⟩ := simultaneous_layers hk data good s hs
    exact ⟨low,high.trans ((mul_le_mul_of_nonneg_left err.le (Nat.cast_nonneg _)).trans_eq (mul_comm ..))⟩

#print axioms simultaneous_layers
#print axioms uniform_profile
end Erdos142SizeProfile
