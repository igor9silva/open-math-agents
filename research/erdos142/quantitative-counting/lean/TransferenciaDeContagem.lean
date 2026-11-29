import ContagemDeSubconjuntos
import EntropiaDeRankin

/-! Conditional counting theorem. The two inputs are the one-dimensional
specializations of the container and supersaturation statements. The remaining
finite counting, analytic estimates and logarithmic density are proved here. -/
namespace Erdos142CountingTransfer
open Finset Filter Real Erdos142Seven Erdos142Counting Erdos142Rankin
  Erdos142FingerprintEntropy Erdos142MorrisThreshold Erdos142TypicalSmoothness
  Erdos142DyadicMass
open scoped Topology BigOperators
set_option maxHeartbeats 2000000

noncomputable def delta (n : ℕ) : ℝ := 8/log (log (n:ℝ))

/-- A cover of the progression hypergraph on B, with no singleton edges. -/
def Cheap (k : ℕ) (p : ℝ) (B : Finset ℕ) : Prop :=
  ∃ G : Finset (Finset ℕ),
    (∀ E ∈ G, E ⊆ B ∧ 2 ≤ E.card) ∧
    (∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A) ∧
    (∑ E ∈ G, p^E.card) ≤ p*(B.card:ℝ)

/-- The needed conclusions of Morris--Ortega--Rué Theorem 3.6. -/
def ContainersAt (k n : ℕ) : Prop :=
  let p := probability k n
  ∃ T : Finset (Finset ℕ), ∃ f : Finset ℕ → Finset ℕ,
    Covers k n (T.image f) ∧
    ∀ U ∈ T, U ⊆ Icc 1 n ∧ (U.card:ℝ) ≤ 8*(k:ℝ)^2*p*n ∧
      f U ⊆ Icc 1 n ∧ Cheap k p (f U)

/-- The needed conclusion of Proposition 4.1 at a smooth pair of lengths. -/
def SupersaturationAt (k n : ℕ) : Prop :=
  ∀ B ⊆ Icc 1 n, (1+delta n)*(r k n:ℝ) ≤ B.card → ¬ Cheap k (probability k n) B

noncomputable def ratio (k n : ℕ) : ℝ := log ((family k n).card:ℝ)/((r k n:ℝ)*log 2)

private theorem log_fingerprints {n : ℕ} {T : Finset (Finset ℕ)} (ne : T.Nonempty)
    (K : ℝ) (K₀ : 0 ≤ K) (sub : ∀ S ∈ T, S ⊆ Icc 1 n) (size : ∀ S ∈ T, (S.card:ℝ) ≤ K) :
    log (T.card:ℝ) ≤ (K+1)*log ((n:ℝ)+1) := by
  let M := ⌊K⌋₊
  have cnt := fingerprint_count sub (fun S hS => (Nat.le_floor (size S hS) : S.card ≤ M))
  have bound : (T.card:ℝ) ≤ ((n:ℝ)+1)^(min n M+1) := by exact_mod_cast cnt
  have hn : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have h := log_le_log hn bound
  rw [log_pow] at h
  have ord : ((min n M:ℕ):ℝ) ≤ M := by exact_mod_cast min_le_right n M
  have boundM : (M:ℝ) ≤ K := Nat.floor_le K₀
  have coeff : ((min n M+1:ℕ):ℝ) ≤ K+1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (ord.trans boundM) le_rfl
  have nonneg : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  exact h.trans (mul_le_mul_of_nonneg_right coeff nonneg)

theorem pointwise {k n : ℕ} (hk : 1 < k) (containers : ContainersAt k n)
    (supersat : SupersaturationAt k n) :
    (r k n:ℝ)*log 2 ≤ log ((family k n).card:ℝ) ∧
    log ((family k n).card:ℝ) ≤
      (8*(k:ℝ)^2*probability k n*n+1)*log ((n:ℝ)+1)+(1+delta n)*(r k n:ℝ)*log 2 := by
  obtain ⟨T,f,cover,spec⟩ := containers
  obtain ⟨A,hA,_⟩ := extremizer hk n
  obtain ⟨B,hB,_⟩ := cover A hA
  obtain ⟨U,hU,_⟩ := mem_image.mp hB
  have entropy := log_fingerprints ⟨U,hU⟩ _ (by
    have p : 0 < probability k n := exp_pos _
    positivity) (fun S hs => (spec S hs).1) (fun S hs => (spec S hs).2.1)
  have cap (B : Finset ℕ) (b : B ∈ T.image f) : (B.card:ℝ) ≤ (1+delta n)*(r k n:ℝ) := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp b
    exact (lt_of_not_ge (fun big => supersat _ (spec S hs).2.2.1 big (spec S hs).2.2.2)).le
  obtain ⟨lo,hi⟩ := log_count_bounds hk cover _ cap
  have imageP : 0 < ((T.image f).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨B,hB⟩
  have imageLe : ((T.image f).card:ℝ) ≤ T.card := by exact_mod_cast card_image_le (s:=T) (f:=f)
  exact ⟨lo,hi.trans (add_le_add ((log_le_log imageP imageLe).trans entropy) le_rfl)⟩

theorem along_good {k : ℕ} (hk : 5 ≤ k)
    (containers : ∀ᶠ n : ℕ in atTop, ContainersAt k n)
    (supersaturation : ∀ᶠ n : ℕ in atTop, ¬ fails k n → SupersaturationAt k n) :
    Tendsto (ratio k) ((atTop : Filter ℕ) ⊓ 𝓟 {n | ¬ fails k n}) (𝓝 1) := by
  let F := (atTop : Filter ℕ) ⊓ 𝓟 {n | ¬ fails k n}
  have restrict : F ≤ atTop := inf_le_left
  have good : ∀ᶠ n in F, ¬ fails k n := (show F ≤ 𝓟 {n | ¬ fails k n} from inf_le_right)
    (by simp : ∀ᶠ n in 𝓟 {n | ¬ fails k n}, ¬ fails k n)
  let b := (8*(k:ℝ)^2+1)/log 2
  let err (n : ℕ) := delta n + b*(probability k n*(n:ℝ)*log ((n:ℝ)+1)/(r k n:ℝ))
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have dl : Tendsto delta atTop (𝓝 0) := tendsto_const_nhds.div_atTop ll
  have zero : Tendsto err F (𝓝 0) := by
    have h := dl.add ((tendsto_const_nhds (x:=b)).mul (entropy_zero hk))
    simpa only [mul_zero,add_zero] using h.mono_left restrict
  have upperLim : Tendsto (fun n => 1+err n) F (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=1)).add zero
  have bounds : ∀ᶠ n in F, 1 ≤ ratio k n ∧ ratio k n ≤ 1+err n := by
    filter_upwards [containers.filter_mono restrict,supersaturation.filter_mono restrict,good,
      (eventually_ge_atTop 2).filter_mono restrict,(expected_nontrivial (by omega : 1 ≤ k)).filter_mono restrict]
      with n cont sup valid hn large
    obtain ⟨lo,hi⟩ := pointwise (by omega : 1 < k) cont (sup valid)
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have rr : 0 < (r k n:ℝ) := (mul_pos nn (exp_pos _)).trans_le (explicit_rankin hk hn)
    have ln₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
    have den := mul_pos rr ln₂
    have gn := log_nonneg (by linarith only [nn] : 1 ≤ (n:ℝ)+1)
    have relax : 8*(k:ℝ)^2*probability k n*n+1 ≤ (8*(k:ℝ)^2+1)*(probability k n*n) := by
      nlinarith only [large]
    refine ⟨(le_div_iff₀ den).mpr (by simpa using lo),(div_le_iff₀ den).mpr ?_⟩
    apply hi.trans
    calc
      _ ≤ ((8*(k:ℝ)^2+1)*(probability k n*n))*log ((n:ℝ)+1)+(1+delta n)*(r k n:ℝ)*log 2 :=
        add_le_add (mul_le_mul_of_nonneg_right relax gn) le_rfl
      _ = (1+err n)*((r k n:ℝ)*log 2) := by
        dsimp [err,b]; field_simp; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upperLim
    (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))

/-- The exceptional lengths have logarithmic density zero for every fixed error. -/
theorem typical_count {k : ℕ} (hk : 5 ≤ k)
    (containers : ∀ᶠ n : ℕ in atTop, ContainersAt k n)
    (supersaturation : ∀ᶠ n : ℕ in atTop, ¬ fails k n → SupersaturationAt k n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => mass (fun n => ε ≤ |ratio k n-1|) X/log (X:ℝ)) atTop (𝓝 0) := by
  have lim := along_good hk containers supersaturation
  have narrow := (Metric.tendsto_nhds.mp lim) ε hε
  rw [eventually_inf_principal] at narrow
  apply transfer (Q:=fails k) _ (typical hk)
  filter_upwards [narrow] with n h bad
  by_contra good
  have small := h good
  rw [Real.dist_eq] at small
  exact (not_lt_of_ge bad) small

#print axioms pointwise
#print axioms along_good
#print axioms typical_count
end Erdos142CountingTransfer
