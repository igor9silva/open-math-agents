import ExpoenteDaComparacao
import BlocosTransladados

/-! Bound the excess of the counting exponent by the change in dyadic
extremal density across a logarithmically short window of exponents.
This is the additive, rather than exceptional-set, form of Pollard's proof. -/
namespace Erdos142MeanLoss
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142Counting
  Erdos142CountingTransfer Erdos142ContainerFamilies Erdos142TwoRounds Erdos142DyadicGrid
  Erdos142RepeatedGrids Erdos142AllLengthContainers Erdos142NearScale Erdos142MovingBudget
open scoped Topology
set_option maxHeartbeats 2400000

noncomputable def excess (k n : ℕ) := ratio k n-1
def span (k s : ℕ) := 18+(128*k+1)*s
noncomputable def changeIn (k i h : ℕ) := log (D k 2 i)-log (D k 2 (i+h))

theorem bounded_excess {k : ℕ} (hk : 3≤k) : ∃ C : ℝ, 1≤C ∧ ∀ {n : ℕ}, 0<n → 0≤excess k n ∧ excess k n≤C := by
  obtain ⟨a,ap,est⟩ := all_lengths hk
  refine ⟨1+2*a,by linarith,?_⟩
  intro n hn
  have r₀ : 0<(r k n:ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hn : 0<(n:ℝ))).mp
    ((exp_pos _).trans_le (behrend_density hk n hn))
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have den := mul_pos r₀ lp
  have h := est n hn
  have ratio₀ : 1≤ratio k n := (le_div_iff₀ den).mpr (by simpa using h.1)
  have ratio₁ : ratio k n≤2*a := (div_le_iff₀ den).mpr (h.2.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left log_two_bounds.1 (mul_nonneg ap r₀.le)]))
  dsimp [excess]
  exact ⟨by linarith,by linarith⟩

theorem change_nonnegative {k : ℕ} (hk : 3≤k) (i h : ℕ) : 0≤changeIn k i h :=
  sub_nonneg.mpr (log_le_log (D_pos hk (by decide) _) (antitone hk (by decide) (by omega)))

theorem cap_by_change {k s i n : ℕ} (hk : 3≤k) (ready : threshold k 1≤ s)
    (level : Nat.log 2 n=i+span k s) (qsmall : levelPlus n≤2^s) (hn : 0<n) :
    ratio k n ≤ 4*rate (64*s)+(1+4*rate (64*s))*(1+rate (span k s))*exp (changeIn k i (2*span k s+1)) := by
  let h := span k s
  let m : ℕ := 2^i
  let j := i+h
  have bound : 2^(18+64*((k+1)*1+(k-1))*s)*levelPlus n*m≤n := calc
    _ ≤ 2^(18+64*((k+1)*1+(k-1))*s)*2^s*2^i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qsmall)
    _ = 2^j := by
      rw [←pow_add,←pow_add]
      congr 1
      dsimp [j,h,span]
      have eq : k+1+(k-1)=2*k := by omega
      simp only [Nat.mul_one,eq]
      ring
    _ ≤ n := by change 2^(i+span k s)≤n; rw [←level]; exact Nat.pow_log_le_self 2 hn.ne'
  have b := power_budget hk (L:=1) (by decide) ready hn (by dsimp [m]; positivity : 0 < m) bound
  have est := count_from_budget hk hn (by unfold rate; positivity : 0≤2*rate (64*1*s)) b
  simp only [Nat.mul_one] at est
  let N : ℕ := 2^(i+(2*h+1))
  have room : 2^h*n≤N := calc
    _ ≤ 2^h*2^(j+1) := Nat.mul_le_mul_left _ ((Nat.lt_pow_succ_log_self (by decide : 1<2) n).le.trans_eq (by rw [level]))
    _ = _ := by dsimp [N,j]; rw [←pow_add]; congr 1; omega
  have cmp := compare_density (by omega : 1<k) hn (by dsimp [N]; positivity) (Nat.two_pow_pos h) room
  have low : 0<density k n := (exp_pos _).trans_le (behrend_density hk n hn)
  have high : 0<D k 2 (i+(2*h+1)) := D_pos hk (by decide) _
  have mag := D_pos hk (by decide : 0<2) i
  have expid : exp (changeIn k i (2*h+1))=D k 2 i/D k 2 (i+(2*h+1)) := by
    rw [changeIn,exp_sub,exp_log mag,exp_log high]
  have ratioBound : density k m/density k n ≤ (1+rate h)*exp (changeIn k i (2*h+1)) := by
    rw [expid,←mul_div_assoc]
    apply (div_le_div_iff₀ low high).mpr
    have c : D k 2 (i+(2*h+1))≤(1+rate h)*density k n := by simpa [N,D,rate] using cmp
    have g := mul_le_mul_of_nonneg_left c mag.le
    change D k 2 i * _ ≤ _
    nlinarith only [g]
  have up := mul_le_mul_of_nonneg_left ratioBound (by dsimp [rate]; positivity : 0≤1+4*rate (64*s))
  exact est.2.trans (by dsimp [h] at up; linarith only [up])

theorem linear_cost {k s i n : ℕ} {C : ℝ} (hk : 3≤k) (one : 1≤C) (global : excess k n≤C)
    (ready : threshold k 1≤ s) (level : Nat.log 2 n=i+span k s) (qsmall : levelPlus n≤2^s) (hn : 0<n) :
    excess k n ≤ (C+20*exp 1)*(rate s+changeIn k i (2*span k s+1)) := by
  let B := changeIn k i (2*span k s+1)
  have bp : 0≤B := change_nonnegative hk _ _
  have rp : 0≤rate s := by dsimp [rate]; positivity
  have ru : rate s≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hs : s≤ span k s := by
    dsimp [span]
    have h : s≤(128*k+1)*s := by simpa using (Nat.mul_le_mul_right s (by omega : 1≤128*k+1))
    omega
  have d := rate_antitone (by omega : s≤64*s)
  have a := rate_antitone hs
  have ep : 1≤exp (1:ℝ) := one_le_exp (by norm_num)
  by_cases bad : 1<B
  · apply global.trans
    nlinarith only [rp,mul_le_mul_of_nonneg_left (by linarith : 1≤rate s+B) (by linarith : 0≤C),
      mul_nonneg (exp_pos 1).le (add_nonneg rp bp),one]
  · have b₁ : B≤1 := le_of_not_gt bad
    have slope : exp B-1≤exp 1*B := by
      have raw := add_one_le_exp (-B)
      rw [exp_neg] at raw
      have h := mul_le_mul_of_nonneg_right raw (exp_pos B).le
      rw [inv_mul_cancel₀ (exp_ne_zero B)] at h
      nlinarith only [h,mul_le_mul_of_nonneg_right (exp_le_exp.mpr b₁) bp]
    have scale : (1+4*rate (64*s))*(1+rate (span k s)) ≤ 1+9*rate s := calc
      _ ≤ (1+4*rate s)*(1+rate s) := mul_le_mul (by linarith) (by linarith) (by dsimp [rate]; positivity) (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ru rp]
    have est := cap_by_change hk ready level qsmall hn
    change ratio k n ≤ 4*rate (64*s)+_ * exp B at est
    have term := mul_le_mul_of_nonneg_right scale (exp_pos B).le
    have cross := mul_le_mul_of_nonneg_left (exp_le_exp.mpr b₁) rp
    have grow := mul_le_mul_of_nonneg_right ep rp
    dsimp [excess]
    change _≤(C+20*exp 1)*(rate s+B)
    nlinarith only [est,term,slope,cross,grow,d,rp,bp,mul_nonneg (by linarith : 0≤C) (add_nonneg rp bp),
      mul_nonneg (exp_pos 1).le bp]

#print axioms linear_cost
end Erdos142MeanLoss
