import MelhorFatorDePrefixos

namespace Erdos142PrefixCompactness
open Finset Erdos142Seven Erdos142TernaryAssembly Filter
open scoped Topology

theorem shorten {k H L : ℕ} (hl : H≤L) : finiteFactors k L ⊆ finiteFactors k H := by
  rintro c ⟨S,_,free,bound⟩
  let T := prefixSet (S:Set ℕ) H
  have inside : (T:Set ℕ)⊆S := fun _ hx => (in_prefix.mp hx).2
  refine ⟨T,fun _ hx => mem_Icc.mpr (in_prefix.mp hx).1,fun t sub hp => free t (sub.trans inside) hp,?_⟩
  intro n hn
  have eq : prefixSet (T:Set ℕ) n=prefixSet (S:Set ℕ) n := by
    ext x; simp only [in_prefix,mem_coe,T]
    constructor
    · rintro ⟨loc,_,mem⟩; exact ⟨loc,mem⟩
    · rintro ⟨loc,mem⟩; exact ⟨loc,⟨loc.1,loc.2.trans hn⟩,mem⟩
  simpa only [count,eq] using bound n (hn.trans hl)

theorem weaken {k H : ℕ} {c d : ℝ} (order : c≤d) (hc : c∈finiteFactors k H) : d∈finiteFactors k H := by
  obtain ⟨S,loc,safe,bound⟩ := hc
  exact ⟨S,loc,safe,fun n hn => (bound n hn).trans (mul_le_mul_of_nonneg_right order (Nat.cast_nonneg _))⟩

noncomputable def horizonFactor (k h : ℕ) : ℝ := sInf (finiteFactors k (h+1))

theorem horizon_minimum {k : ℕ} (hk : 3≤k) (h : ℕ) :
    IsLeast (finiteFactors k (h+1)) (horizonFactor k h) := by
  have nonempty : (finiteFactors k (h+1)).Nonempty :=
    ⟨4,(uniform_factor_iff hk 4).mp (four_attainable hk) (h+1)⟩
  have lower : BddBelow (finiteFactors k (h+1)) := by
    refine ⟨0,?_⟩
    rintro c ⟨S,_,_,bound⟩
    have pos : 1 ≤ r k 1 := ProgressionProduct.full_short (by omega) (by omega)
    have positive : (1:ℝ) ≤ c*count (S:Set ℕ) 1 :=
      (by exact_mod_cast pos : (1:ℝ) ≤ r k 1).trans (bound 1 (by omega))
    by_contra! neg
    have bad := mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg (count (S:Set ℕ) 1) : (0:ℝ)≤_)
    linarith
  exact ⟨(closed_finite k (h+1)).csInf_mem nonempty lower,fun _ mem => csInf_le lower mem⟩

theorem horizon_mono {k : ℕ} (hk : 3≤k) : Monotone (horizonFactor k) := by
  intro h j order
  exact (horizon_minimum hk h).2 (shorten (by omega) (horizon_minimum hk j).1)

theorem horizons_converge {k : ℕ} (hk : 3≤k) :
    Tendsto (horizonFactor k) atTop (𝓝 (bestFactor k)) := by
  let c := bestFactor k
  have each (h : ℕ) : horizonFactor k h ≤ c :=
    (horizon_minimum hk h).2 ((uniform_factor_iff hk c).mp (best_is_attained hk).1 (h+1))
  have bounded : BddAbove (Set.range (horizonFactor k)) := ⟨c,by rintro _ ⟨h,rfl⟩; exact each h⟩
  let u := ⨆ h,horizonFactor k h
  have feasible : u∈attainable k := by
    apply (uniform_factor_iff hk u).mpr
    intro H
    exact shorten (Nat.le_succ _) (weaken (le_ciSup bounded H) (horizon_minimum hk H).1)
  have eq : u=c := le_antisymm (ciSup_le each) ((best_is_attained hk).2 feasible)
  change Tendsto (horizonFactor k) atTop (𝓝 c)
  rw [←eq]
  exact tendsto_atTop_ciSup (horizon_mono hk) bounded

#print axioms horizons_converge
end Erdos142PrefixCompactness
