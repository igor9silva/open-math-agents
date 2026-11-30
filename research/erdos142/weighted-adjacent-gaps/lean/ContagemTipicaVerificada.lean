import SupersaturacaoComGrades
import RecipientesDeCamposSamotij

/-! Sharp counting of progression-free subsets for logarithmically almost
every interval length, for each fixed k ≥ 5. Jordan Pollard states a
stronger all-k estimate in his 27 November 2026 manuscript
https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d .
This proof uses the longer Morris--Ortega--Rué scale, a single application of
the Campos--Samotij container theorem, and Pollard's prime-grid inequality. -/
namespace Erdos142VerifiedCounting
open Finset Filter Real CamposSamotij Erdos142Counting Erdos142CountingTransfer
  Erdos142FingerprintEntropy Erdos142GridSupersaturation Erdos142DyadicMass
open scoped Topology
set_option maxHeartbeats 1500000

/-- Containers on an arbitrary finite set of integer positions. -/
theorem finite_containers {k : ℕ} (hk : 1 < k) (V : Finset ℕ) {p : ℝ}
    (hp : 0 < p) (small : p ≤ 1/(8*(k:ℝ)^2)) :
    ∃ T : Finset (Finset ℕ), ∃ f : Finset ℕ → Finset ℕ,
      (∀ I ⊆ V, (I : Set ℕ).IsAPOfLengthFree k → ∃ S ∈ T, S ⊆ I ∧ I ⊆ f S) ∧
      ∀ S ∈ T, S ⊆ V ∧ (S.card:ℝ) ≤ 8*(k:ℝ)^2*p*V.card ∧ f S ⊆ V ∧ Cheap k p (f S) := by
  classical
  let H := V.powerset.filter (fun A : Finset ℕ => (A : Set ℕ).IsAPOfLength k)
  have inside : On V H := fun _ ha => mem_powerset.mp (mem_filter.mp ha).1
  have uniform : Uniform k H := by
    intro E he
    obtain ⟨a,d,card,_⟩ := (mem_filter.mp he).2
    change (E : Set ℕ).encard=(k:ℕ∞) at card
    rw [Set.encard_coe_eq_coe_finsetCard] at card
    exact_mod_cast card
  obtain ⟨T,f,cover,spec⟩ := theorem_A (by omega : 0 < k) inside uniform hp small
  refine ⟨T,f,?_,?_⟩
  · intro I sub free
    apply cover I sub
    intro A ha inc
    obtain ⟨_,ap⟩ := mem_filter.mp ha
    have bad := free (A : Set ℕ) (by exact_mod_cast inc) ap
    have imp : 1 < (k:ℕ∞) := by exact_mod_cast hk
    exact (not_le_of_gt imp) bad
  · intro S hs
    obtain ⟨sv,weight,sub,cheap⟩ := spec S hs
    obtain ⟨G,edges,covered,cost⟩ := cheap
    refine ⟨sv,weight,sub,G,edges,?_,cost⟩
    intro A inc ap
    exact covered A (mem_filter.mpr ⟨mem_powerset.mpr (inc.trans sub),ap⟩) inc

theorem containers {k : ℕ} (hk : 1 < k) : ∀ᶠ n : ℕ in atTop, ContainersAt k n := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have tend := Erdos142CountingParameters.probability_small (by omega : 1 ≤ k)
  filter_upwards [tend.eventually_lt_const (by positivity : 0 < 1/(8*(k:ℝ)^2))] with n small
  obtain ⟨T,f,cover,spec⟩ := finite_containers (p:=probability k n) hk (Icc 1 n) (exp_pos _) small.le
  refine ⟨T,f,?_,?_⟩
  · intro A hA
    obtain ⟨sub,free⟩ := mem_family.mp hA
    obtain ⟨S,hs,_,inc⟩ := cover A sub free
    exact ⟨f S,mem_image_of_mem _ hs,inc⟩
  · intro S hs
    simpa [probability] using spec S hs

/-- The normalized logarithm of the actual number of AP-free subsets tends
to one along the explicit good set of logarithmic density one. -/
theorem along_smooth_lengths {k : ℕ} (hk : 5 ≤ k) :
    Tendsto (ratio k) ((atTop : Filter ℕ) ⊓ 𝓟 {n | ¬ Erdos142MorrisThreshold.fails k n}) (𝓝 1) :=
  along_good hk (containers (by omega)) (supersaturation (by omega))

/-- For every fixed positive relative error, the exceptional harmonic mass
up to X is o(log X). All hypergraph, analytic and combinatorial inputs are proved. -/
theorem density_one {k : ℕ} (hk : 5 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => mass (fun n => ε ≤ |ratio k n-1|) X/log (X:ℝ)) atTop (𝓝 0) :=
  count_from_containers hk (containers (by omega)) hε

#print axioms finite_containers
#print axioms along_smooth_lengths
#print axioms density_one
end Erdos142VerifiedCounting
