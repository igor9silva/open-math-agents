import ObstrucaoPorDivisores
import CrivoHarmonicoFatorial

/-! Except for a set of lengths of arbitrarily small upper density, the optimum loses at least c/k. -/
namespace Erdos142DensityLoss
open Finset Filter Erdos142PrefixCompactness Erdos142DivisorLoss Erdos142FactorialSieve
open scoped Topology
set_option maxHeartbeats 2400000

noncomputable def subcritical (Q N : ℕ) : Finset ℕ :=
  (range N).filter (fun k => bestFactor k < 1+1/((Q:ℝ)*k))

noncomputable def exactLengths (N : ℕ) : Finset ℕ :=
  (range N).filter (fun k => 3≤k ∧ bestFactor k=1)

private theorem must_be_coprime {Q k : ℕ} (hQ : 3≤Q) (large : (Q+1)*Q.factorial≤k)
    (bad : bestFactor k < 1+1/((Q:ℝ)*k)) : Q.factorial.Coprime (oddSide k) := by
  by_contra notcop
  obtain ⟨p,prime,raw,div⟩ := Nat.Prime.not_coprime_iff_dvd.mp notcop
  have pQ := prime.dvd_factorial.mp raw
  have qk : Q<k := lt_of_lt_of_le (by nlinarith [Nat.factorial_pos Q] : Q<(Q+1)*Q.factorial) large
  have odd : oddSide k%2=1 := by unfold oddSide; split_ifs <;> omega
  have p3 : 3≤p := by
    have lp := prime.two_le
    by_contra! small
    have eq : p=2 := by omega
    have even := Nat.mod_eq_zero_of_dvd (eq ▸ div : 2∣oddSide k)
    omega
  have fac := Nat.le_of_dvd Q.factorial_pos (Nat.factorial_dvd_factorial pQ)
  have lower := divisor_loss p3 ((Nat.mul_le_mul (Nat.succ_le_succ pQ) fac).trans large) div
  have pp : (0:ℝ)<(p:ℝ)*k := mul_pos
    (by exact_mod_cast prime.pos) (by exact_mod_cast (show 0<k by omega))
  have pQ' : (p:ℝ)≤Q := by exact_mod_cast pQ
  have order := one_div_le_one_div_of_le pp (mul_le_mul_of_nonneg_right pQ' (Nat.cast_nonneg k))
  linarith only [bad,lower,order]

theorem count_subcritical (Q N : ℕ) (hQ : 3≤Q) :
    (subcritical Q N).card ≤ (Q+1)*Q.factorial+2*(Q.factorial.totient*(N/Q.factorial+1)) := by
  let B := (Q+1)*Q.factorial
  let U := (range N).filter (fun x => Q.factorial.Coprime x)
  have sub : subcritical Q N ⊆ range B ∪ (U ∪ U.image (·+1)) := by
    intro k mem
    obtain ⟨kr,bad⟩ := mem_filter.mp mem
    by_cases small : k<B
    · exact mem_union_left _ (mem_range.mpr small)
    apply mem_union_right
    have cop := must_be_coprime hQ (le_of_not_gt small) bad
    have nonzero : 0<k := (Nat.mul_pos (by omega : 0<Q+1) Q.factorial_pos).trans_le (le_of_not_gt small)
    by_cases even : k%2=0
    · have pair : k-1∈U := mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp kr; omega),by simpa [oddSide,even] using cop⟩
      exact mem_union_right _ (mem_image.mpr ⟨k-1,pair,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨kr,by simpa [oddSide,even] using cop⟩)
  have cost := card_le_card sub
  have card₁ := card_union_le (range B) (U ∪ U.image (·+1))
  have card₂ := card_union_le U (U.image (·+1))
  have card₃ : (U.image (·+1)).card≤U.card := card_image_le
  have rough : U.card ≤ Q.factorial.totient*(N/Q.factorial+1) := by
    simpa [U] using Nat.Ico_filter_coprime_le (a:=Q.factorial) 0 N Q.factorial_pos.ne'
  rw [card_range] at card₁
  change (subcritical Q N).card ≤ B+2*(Q.factorial.totient*(N/Q.factorial+1))
  omega

theorem inverse_rate_off_small_set {ε : ℝ} (hε : 0<ε) :
    ∃ Q : ℕ,3≤Q ∧ ∀ᶠ N : ℕ in atTop, ((subcritical Q N).card:ℝ) ≤ ε*N := by
  obtain ⟨Q,hQ,small⟩ := small_fraction (δ:=ε/4) (by positivity)
  let F := Q.factorial
  let B := (Q+1)*F
  have Fp : 0<(F:ℝ) := by exact_mod_cast Q.factorial_pos
  have frac := (div_lt_iff₀ Fp).mp small
  have coeff : 2*(F.totient:ℝ) ≤ (ε/2)*F := by
    change (F.totient:ℝ)<ε/4*F at frac
    linarith only [frac]
  obtain ⟨T,big⟩ := exists_nat_gt (2*((B:ℝ)+2*F.totient)/ε)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [eventually_ge_atTop T] with N TN
  have large : 2*((B:ℝ)+2*F.totient)<ε*N := by
    have init := (div_lt_iff₀ hε).mp big
    have bigger := mul_le_mul_of_nonneg_left (show (T:ℝ)≤N by exact_mod_cast TN) hε.le
    linarith only [init,bigger]
  have num := count_subcritical Q N hQ
  have real : ((subcritical Q N).card:ℝ) ≤ (B:ℝ)+2*((F.totient:ℝ)*((N/F:ℕ)+1)) := by exact_mod_cast num
  have floorBound : ((N/F:ℕ):ℝ)*(F:ℝ)≤N := by exact_mod_cast Nat.div_mul_le_self N F
  have prod := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (N/F))
  have floorScaled := mul_le_mul_of_nonneg_left floorBound (show (0:ℝ)≤ε/2 by positivity)
  nlinarith only [real,large,prod,floorScaled]

theorem exact_has_density_zero :
    Tendsto (fun N : ℕ => ((exactLengths N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨Q,hQ,almost⟩ := inverse_rate_off_small_set (ε:=ε/2) (by positivity)
  obtain ⟨T,after⟩ := eventually_atTop.mp almost
  refine ⟨max T 1,fun N hn => ?_⟩
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have sub : exactLengths N ⊆ subcritical Q N := by
    intro k mem
    obtain ⟨kr,hk,eq⟩ := mem_filter.mp mem
    apply mem_filter.mpr
    refine ⟨kr,?_⟩
    rw [eq]
    have gain : (0:ℝ)<1/((Q:ℝ)*k) := by positivity
    linarith
  have le : ((exactLengths N).card:ℝ) ≤ (ε/2)*N := (by exact_mod_cast card_le_card sub : ((exactLengths N).card:ℝ) ≤ (subcritical Q N).card).trans (after N (by omega))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have lim := (div_le_iff₀ hp).mpr le
  linarith only [lim,hε]

#print axioms inverse_rate_off_small_set
#print axioms exact_has_density_zero
end Erdos142DensityLoss
