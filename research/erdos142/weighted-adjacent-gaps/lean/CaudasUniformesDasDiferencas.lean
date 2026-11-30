import PesoDasDiferencasPequenas
import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniformly vanishing tails and inheritance by every divergent weighted
subseries. Index i corresponds to the point B+i and has weight w(i+1). -/
namespace Erdos142AdjacentWeights
open Filter Finset Erdos142Seven Erdos142TernaryAssembly
open scoped Topology

theorem shifted_majorant {A : Set ℕ} {w : ℕ→ℝ} (pos : ∀ n,0≤w n) (down : Antitone w)
    (T i : ℕ) : 0≤term A (fun n => w (T+n)) i ∧ term A (fun n => w (T+n)) i≤term A w i := by
  classical
  by_cases m : i+1∈A
  · simpa [term,m] using And.intro (pos (T+(i+1))) (down (show i+1 ≤ T+(i+1) by omega))
  · simp [term,m]

theorem shifted_envelope {A : Set ℕ} {w : ℕ→ℝ} (pos : ∀ n,0≤w n) (down : Antitone w)
    (zero : Tendsto w atTop (𝓝 0)) (sum : Summable (term A w)) :
    Tendsto (fun T : ℕ => ∑' i,term A (fun n => w (T+n)) i) atTop (𝓝 0) := by
  classical
  have lim (i : ℕ) : Tendsto (fun T : ℕ => term A (fun n => w (T+n)) i) atTop (𝓝 0) := by
    by_cases m : i+1∈A
    · simpa [term,m,Function.comp_def] using zero.comp (tendsto_add_atTop_nat (i+1))
    · simp [term,m]
  have dom : ∀ᶠ T : ℕ in atTop,∀ i,‖term A (fun n => w (T+n)) i‖≤term A w i := by
    apply Filter.Eventually.of_forall;intro T i
    obtain ⟨p,q⟩:=shifted_majorant (A:=A) pos down T i
    simpa only [Real.norm_eq_abs,abs_of_nonneg p] using q
  simpa using (tendsto_tsum_of_dominated_convergence (g:=fun _ : ℕ => (0:ℝ)) sum lim dom)

theorem uniform_weighted_tails {k : ℕ} (hk : 3≤k) (M : ℕ) {w : ℕ→ℝ}
    (pos : ∀ n,0≤w n) (down : Antitone w) (zero : Tendsto w atTop (𝓝 0))
    (input : ∀ S : Set ℕ,S.IsAPOfLengthFree k → Summable (term S w))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ T : ℕ in atTop,∀ B a : ℕ,
      (∑' i,term (shortLengths k M (B+T)) (fun n => w (T+n)) i)<ε ∧
      (∑' i,term (shortColors k M (B+T) a) (fun n => w (T+n)) i)<ε := by
  obtain ⟨A,_,safe,_,_,all_⟩:=series_test hk
  have sum:=((all_ w pos down).1).mp (input A safe)
  let t:=3^M
  have tail : M≤r (k+1) t := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower (by omega) M)
  let C:ℝ:=(4*t*k:ℕ)
  have C0 : 0≤C := by dsimp [C];positivity
  have lim:=((shifted_envelope (A:=jumps k) pos down zero sum).const_mul C)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds ep)] with T small
  intro B a
  let v (i : ℕ):=w (T+i)
  have nonneg : ∀ i,0≤v i := fun i => pos _
  have dec : Antitone v := fun x y h => down (Nat.add_le_add_left h _)
  have sh : Summable (term (jumps k) v) := Summable.of_nonneg_of_le
    (fun i => (shifted_majorant pos down T i).1) (fun i => (shifted_majorant pos down T i).2) sum
  have h₁:=weighted_series_bound C0 nonneg (fun n => (weighted_windows hk tail nonneg dec (B+T) a n).1) sh
  have h₂:=weighted_series_bound C0 nonneg (fun n => (weighted_windows hk tail nonneg dec (B+T) a n).2) sh
  exact ⟨h₁.2.trans_lt small,h₂.2.trans_lt small⟩

/-- Both gaps are simultaneously large on a subseries of every divergent
weighted sample; the result allows any initial point and any color shift. -/
theorem divergent_simultaneously {k : ℕ} (hk : 3≤k) (M B a : ℕ) {w : ℕ→ℝ}
    (pos : ∀ n,0≤w n) (down : Antitone w)
    (input : ∀ S : Set ℕ,S.IsAPOfLengthFree k → Summable (term S w)) {W : Set ℕ}
    (div : ¬Summable (term W w)) :
    ¬Summable (term (W\(shortLengths k M B ∪ shortColors k M B a)) w) := by
  classical
  obtain ⟨_,bound⟩:=weighted_exceptional_series hk M pos down input
  obtain ⟨⟨l,_⟩,c,_⟩:=bound B a
  intro good
  apply div
  apply Summable.of_nonneg_of_le (fun i => term_nonneg pos i) _ ((good.add l).add c)
  intro i
  by_cases w' : i+1∈W <;> by_cases l' : i+1∈shortLengths k M B <;> by_cases c' : i+1∈shortColors k M B a <;>
    simp [term,w',l',c',pos]

#print axioms uniform_weighted_tails
#print axioms divergent_simultaneously
end Erdos142AdjacentWeights
