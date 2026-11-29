import FormulaDoPrimeiroHorizonte
import CrivoHarmonicoFatorial

/-! The first incompatible horizon is exactly the parity-corrected formula
outside a set of progression lengths of natural density zero. -/
namespace Erdos142TypicalHorizon
open Finset Filter Erdos142FirstHorizon Erdos142HorizonFormula Erdos142DivisorLoss Erdos142FactorialSieve
open scoped Topology
set_option maxHeartbeats 1800000

noncomputable def exceptions (N : ℕ) : Finset ℕ := (range N).filter
  (fun k => 3 ≤ k ∧ firstFailure k≠predicted k)

theorem exception_count (Q N : ℕ) :
    (exceptions N).card ≤ (Q+1)*Q.factorial+2*(Q.factorial.totient*(N/Q.factorial+1)) := by
  let B := (Q+1)*Q.factorial
  let U := (range N).filter (fun x => Q.factorial.Coprime x)
  have inc : exceptions N ⊆ range B ∪ (U ∪ U.image (·+1)) := by
    intro k h
    obtain ⟨kr,hk,miss⟩ := mem_filter.mp h
    by_cases small : k < B
    · exact mem_union_left _ (mem_range.mpr small)
    have cop : Q.factorial.Coprime (oddSide k) := by
      by_contra bad
      obtain ⟨p,pr,pF,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have low : index k ≤ p := Nat.minFac_le_of_dvd pr.two_le pm
      have qQ := low.trans (pr.dvd_factorial.mp pF)
      have fac := Nat.le_of_dvd Q.factorial_pos (Nat.factorial_dvd_factorial qQ)
      have fits := Nat.mul_le_mul (Nat.succ_le_succ qQ) fac
      exact miss (exact_after_factorial hk (fits.trans (le_of_not_gt small)))
    apply mem_union_right
    by_cases even : k%2=0
    · have prior : k-1∈U := mem_filter.mpr ⟨mem_range.mpr (by have z := mem_range.mp kr; omega),by simpa [oddSide,even] using cop⟩
      exact mem_union_right _ (mem_image.mpr ⟨k-1,prior,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨kr,by simpa [oddSide,even] using cop⟩)
  have finite := card_le_card inc
  have bound := card_union_le (range B) (U∪U.image (·+1))
  have pair := card_union_le U (U.image (·+1))
  have image : (U.image (·+1)).card ≤ U.card := card_image_le
  have sieve : U.card ≤ Q.factorial.totient*(N/Q.factorial+1) := by
    simpa [U] using Nat.Ico_filter_coprime_le (a:=Q.factorial) 0 N Q.factorial_pos.ne'
  rw [card_range] at bound
  change (exceptions N).card ≤ B+2*(Q.factorial.totient*(N/Q.factorial+1))
  omega

theorem exact_density_one : Tendsto (fun N : ℕ => ((exceptions N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨Q,_,sparse⟩ := small_fraction (δ:=ε/4) (by positivity)
  let F := Q.factorial
  let B := (Q+1)*F
  have fp : 0 < (F:ℝ) := by exact_mod_cast Q.factorial_pos
  have small := (div_lt_iff₀ fp).mp sparse
  have coeff : 2*(F.totient:ℝ) ≤ (ε/2)*F := by
    change (F.totient:ℝ)<ε/4*F at small
    linarith only [small]
  obtain ⟨T,hT⟩ := exists_nat_gt (2*((B:ℝ)+2*F.totient)/ε)
  refine ⟨max T 1,fun N hn => ?_⟩
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have initial : 2*((B:ℝ)+2*F.totient) < ε*N := by
    have first := (div_lt_iff₀ pos).mp hT
    have more := mul_le_mul_of_nonneg_left (show (T:ℝ) ≤ N by exact_mod_cast (show T ≤ N by omega)) pos.le
    linarith only [first,more]
  have raw : ((exceptions N).card:ℝ) ≤ (B:ℝ)+2*((F.totient:ℝ)*((N/F:ℕ)+1)) := by exact_mod_cast exception_count Q N
  have division : ((N/F:ℕ):ℝ)*(F:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N F
  have weight := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (N/F))
  have scale := mul_le_mul_of_nonneg_left division (show (0:ℝ) ≤ ε/2 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ np).mpr
  nlinarith only [raw,initial,weight,scale]

#print axioms exception_count
#print axioms exact_density_one
end Erdos142TypicalHorizon
