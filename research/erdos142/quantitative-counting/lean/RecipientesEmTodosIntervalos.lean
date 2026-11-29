import ReduzRecipienteModular
import EntropiaPeloPeso

/-! Low-entropy covers of the true progression-free subsets exist at every
interval length. The scale can be stopped at any t ≥ 128k. This gives a
fully formal version of the coarse envelope in Pollard and Codex, and hence
the all-length constant-factor counting theorem of Morris, Ortega and Rué. -/
namespace Erdos142AllLengthContainers
open Finset Filter Real Erdos142Seven Erdos142Counting Erdos142CountingTransfer Erdos142ContainerFamilies
  Erdos142DyadicGrid Erdos142TwoRounds Erdos142RepeatedGrids Erdos142ModularSampling
set_option maxHeartbeats 2200000

noncomputable def coefficient (k : ℕ) : ℝ := 64*(1+256*(k:ℝ)^2)
noncomputable def cap (k n t : ℕ) : ℝ := 32*(2:ℝ)^(8*t)*(r k n:ℝ)
noncomputable def bill (k n t : ℕ) : ℝ := coefficient k*rate (4*t)*(r k n:ℝ)

theorem allowed_rate {k t : ℕ} (hk : 3≤k) (large : 128*k≤t) :
    rate (32*t) ≤ 1/(8*(k:ℝ)^2) := by
  have pos : 0<t := by omega
  have a : k≤2^t := (by omega : k≤t).trans (Nat.lt_two_pow_self.le)
  have nat : 8*k^2≤2^(32*t) := calc
    _ ≤ 8*(2^t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2)
    _ = 2^(3+2*t) := by rw [pow_add,←pow_mul,Nat.mul_comm t 2]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  unfold rate
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<8*(k:ℝ)^2) (by exact_mod_cast nat)

theorem combine_bill {k n t : ℕ} (tp : 0<t) :
    bill k n (2*t)+cap k n (2*t)*rate (32*t)*(1+8*(k:ℝ)^2*(32*t:ℕ)) ≤ bill k n t := by
  let R : ℝ := r k n
  let c := 1+256*(k:ℝ)^2
  have c₀ : 0≤c := by dsimp [c]; positivity
  have r₀ : 0≤R := Nat.cast_nonneg _
  have half : 2*rate (8*t)≤rate (4*t) := by
    have id : (2:ℝ)^(4*t)*rate (8*t)=rate (4*t) := by rw [mul_comm,show 8*t=2*(4*t) by ring,rate_double]
    rw [←id]
    have hh : (2:ℝ)^1 ≤ (2:ℝ)^(4*t) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right (by simpa using hh) (by dsimp [rate]; positivity)
  have sq : rate (32*t)*(2:ℝ)^(16*t)=rate (16*t) := by rw [show 32*t=2*(16*t) by ring,rate_double]
  have ratio : (2:ℝ)^(12*t)*rate (16*t)=rate (4*t) := by
    rw [show 16*t=12*t+4*t by ring,rate,rate,pow_add]
    field_simp
  have bound : (t:ℝ)≤(2:ℝ)^(12*t) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le.trans (Nat.pow_le_pow_right (by decide) (by omega : t≤12*t))
  have unit : 1≤(2:ℝ)^(12*t) := one_le_pow₀ (by norm_num)
  have growth : 1+256*(k:ℝ)^2*t≤c*(2:ℝ)^(12*t) := by
    dsimp [c]; nlinarith only [unit,mul_le_mul_of_nonneg_left bound (by positivity : 0≤256*(k:ℝ)^2)]
  have delta : (1+256*(k:ℝ)^2*t)*rate (16*t) ≤ c*rate (4*t) :=
    (mul_le_mul_of_nonneg_right growth (by dsimp [rate]; positivity)).trans_eq (by rw [mul_assoc,ratio])
  have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left half c₀) r₀
  have h₁ := mul_le_mul_of_nonneg_right delta r₀
  change 64*c*rate (4*(2*t))*R+(32*(2:ℝ)^(8*(2*t))*R)*rate (32*t)*(1+8*(k:ℝ)^2*(32*t:ℕ)) ≤
    64*c*rate (4*t)*R
  rw [show 4*(2*t)=8*t by ring,show 8*(2*t)=16*t by ring]
  push_cast
  have repl : 32*(2:ℝ)^(16*t)*R*rate (32*t)=32*rate (16*t)*R := by rw [←sq]; ring
  rw [repl]
  nlinarith only [h₀,h₁]

theorem coarse_envelope {k n : ℕ} (hk : 3≤k) (hn : 0<n) (t : ℕ) (large : 128*k≤t) :
    Budget k n (bill k n t) (cap k n t) := by
  have tp : 0<t := by omega
  by_cases room : 128*k*t≤Nat.log 2 n
  · have prev := coarse_envelope hk hn (2*t) (by omega)
    have fresh := refine_rate (by omega : 1<k) prev (allowed_rate hk large)
      (fun _ inside cheap => modular_parent hk hn large room inside cheap)
    exact enlarge fresh (combine_bill tp) le_rfl
  · have bound := initial_parent hk hn large (by omega : Nat.log 2 n<128*k*t)
    apply enlarge (initial k n) (by dsimp [bill,coefficient,rate]; positivity)
    have posCap := mul_nonneg (by positivity : 0≤(2:ℝ)^(8*t)) (Nat.cast_nonneg (α:=ℝ) (r k n))
    exact bound.trans (by dsimp [cap]; nlinarith only [posCap])
termination_by Nat.log 2 n-t
decreasing_by
  have x := Nat.mul_le_mul_right t (show 2≤128*k by omega)
  omega

/-- The actual count has logarithm O_k(r_k(n)) on the whole positive axis. -/
theorem all_lengths {k : ℕ} (hk : 3≤k) : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 0<n →
    (r k n:ℝ)*log 2 ≤ log ((family k n).card:ℝ) ∧ log ((family k n).card:ℝ) ≤ C*(r k n:ℝ) := by
  let t := 128*k
  let C := coefficient k*rate (4*t)+32*(2:ℝ)^(8*t)*log 2
  refine ⟨C,by dsimp [C,coefficient,rate]; positivity,?_⟩
  intro n hn
  obtain ⟨D,cov,size,cnt⟩ := coarse_envelope hk hn t le_rfl
  have h := log_count_bounds (by omega : 1<k) cov _ (fun B hb => (size B hb).2)
  exact ⟨h.1,h.2.trans ((add_le_add cnt le_rfl).trans_eq (by dsimp [C,cap,bill]; ring))⟩

#print axioms coarse_envelope
#print axioms all_lengths
end Erdos142AllLengthContainers
