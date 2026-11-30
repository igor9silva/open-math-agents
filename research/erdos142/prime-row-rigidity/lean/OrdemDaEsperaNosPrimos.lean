import NumeroDeGruposAdaptativos
import EncaixeDosGruposAdaptativos
import MargemDoAgrupamentoAdaptativo
import EsperaDeOrdemPrimoSobreLog

/-! The unrestricted first increase has order p / ln p along primes.
The upper construction and the lower continuation strategy were proposed
by 555tery in research logs 9 and 11. All constants are absolute. -/
namespace Erdos142Adaptive
open Erdos142FirstHorizon Erdos142PrimePlateau Erdos142PrimeRigidity Erdos142Continuation
open Filter Asymptotics
set_option maxHeartbeats 2700000

/-- The adaptive divisibility cover and the incidence construction give
a single uniform bit-length bound for the unrestricted first increase. -/
theorem logarithmic_upper : ∃ C L₀ : ℕ, 1 ≤ C ∧ ∀ p : ℕ, p.Prime → L₀ ≤ bits p →
    (firstFailure p-p*(p-1))*bits p ≤ C*p := by
  obtain ⟨c,c1,few⟩:=count_groups
  refine ⟨32*c,max 8192 (64*c),by omega,?_⟩
  intro p prime high
  let L:=bits p
  let B:=16*c
  let R:=L/B
  have bpos : 0 < B := by dsimp only [B];omega
  have big : 8192 ≤ L := (le_max_left ..).trans high
  have lo : 64*c ≤ L := (le_max_right ..).trans high
  have R4 : 4 ≤ R := (Nat.le_div_iff_mul_le bpos).mpr (by dsimp only [B];omega)
  have maxR : R ≤ L := Nat.div_le_self ..
  have bit : L ≤ p := (Nat.log2_lt prime.ne_zero).mpr Nat.lt_two_pow_self
  have exponent : p ≤ 2^L := Nat.lt_log2_self.le
  let g:=adaptiveLabel p L
  have labels_ : L*(labels p g).card ≤ c*p := few p L big bit exponent
  have scale : R*B ≤ L := Nat.div_mul_le_self ..
  have count : 16*R*(labels p g).card ≤ p := by
    apply Nat.le_of_mul_le_mul_right (c:=c) _ (by omega)
    calc
      _ = R*B*(labels p g).card := by dsimp only [B];ring
      _ ≤ L*(labels p g).card := Nat.mul_le_mul_right _ scale
      _ ≤ c*p := labels_
      _ = _ := mul_comm ..
  have room:=stretch_allowance prime.pos big (by omega : 1 ≤ R) maxR
  have small : L/2048 < p := by omega
  have found := from_adaptive_counts prime (actual_grouping prime small) R4
    (by exact Nat.two_pow_pos _) room.1 room.2 count
  have start_ : start p=p*(p-1) := by simp [start,mul_comm]
  rw [start_] at found
  let D:=firstFailure p-p*(p-1)
  have step : D ≤ p/R := Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm] using found)
  have byR := (Nat.mul_le_mul_right R step).trans (Nat.div_mul_le_self p R)
  have two : L ≤ 2*B*R := double_floor bpos (by dsimp only [B];omega)
  calc
    D*L ≤ D*(2*B*R) := Nat.mul_le_mul_left _ two
    _ = (32*c)*(D*R) := by dsimp only [B];ring
    _ ≤ 32*c*p := Nat.mul_le_mul_left _ byR

/-- Both bounds with a common onset in p and with the natural logarithm. -/
theorem two_sided_wait : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    (p:ℝ) < 800*((firstFailure p-p*(p-1):ℕ):ℝ)*Real.log p ∧
    ((firstFailure p-p*(p-1):ℕ):ℝ)*Real.log p ≤ (C:ℝ)*p := by
  obtain ⟨C,L₀,C1,upper⟩:=logarithmic_upper
  let T:=max L₀ (2^40)
  refine ⟨C,2^T,C1,fun p large prime => ?_⟩
  have above : T ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr large
  have big : 192 ≤ p.log2 := by dsimp only [T] at above;omega
  have onset : 2^40 ≤ 66*bits p := by dsimp only [T] at above;dsimp only [bits];omega
  have old := natural_log_wait prime ((Nat.le_log2 prime.ne_zero).mp big) onset
  refine ⟨old,?_⟩
  have lp : L₀ ≤ bits p := by dsimp only [T] at above;dsimp only [bits];omega
  have raw := upper p prime lp
  let D:=firstFailure p-p*(p-1)
  have cast_ : (D:ℝ)*(bits p:ℝ) ≤ (C:ℝ)*p := by exact_mod_cast raw
  have exp : (p:ℝ) ≤ (2:ℝ)^(bits p) := by exact_mod_cast (Nat.lt_log2_self (n:=p)).le
  have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
  have logs := Real.log_le_log pp exp
  rw [Real.log_pow] at logs
  have two : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have lim := (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α:=ℝ) (bits p)))
  have cheap : Real.log p ≤ (bits p:ℝ) := by linarith only [logs,lim]
  exact (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg D)).trans cast_

/-- Standard mathlib Θ along the filter of primes tending to infinity. -/
theorem prime_wait_isTheta :
    (fun p : ℕ => ((firstFailure p-p*(p-1):ℕ):ℝ))
      =Θ[atTop ⊓ 𝓟 {p : ℕ | p.Prime}] (fun p : ℕ => (p:ℝ)/Real.log p) := by
  obtain ⟨C,P,_,bounds⟩:=two_sided_wait
  have both : ∀ᶠ p in (atTop ⊓ 𝓟 {p : ℕ | p.Prime}),
      ‖((firstFailure p-p*(p-1):ℕ):ℝ)‖ ≤ C*‖(p:ℝ)/Real.log p‖ ∧
      ‖(p:ℝ)/Real.log p‖ ≤ 800*‖((firstFailure p-p*(p-1):ℕ):ℝ)‖ := by
    apply eventually_inf_principal.mpr
    refine eventually_atTop.mpr ⟨P,fun p hP prime => ?_⟩
    change p.Prime at prime
    have logPos : 0 < Real.log p := Real.log_pos (by exact_mod_cast prime.one_lt)
    have pair := bounds p hP prime
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (firstFailure p-p*(p-1))),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) logPos.le)]
    constructor
    · rw [←mul_div_assoc]
      exact (le_div_iff₀ logPos).mpr pair.2
    · exact (div_le_iff₀ logPos).mpr pair.1.le
  exact ⟨isBigO_iff.mpr ⟨C,both.mono (fun _ h => h.1)⟩,
    isBigO_iff.mpr ⟨800,both.mono (fun _ h => h.2)⟩⟩

#print axioms logarithmic_upper
#print axioms two_sided_wait
#print axioms prime_wait_isTheta
end Erdos142Adaptive
