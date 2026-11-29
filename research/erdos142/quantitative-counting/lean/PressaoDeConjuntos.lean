import ContagemTipicaTodos
import FamiliasDeRecipientes
import ContagemComPesos

/-! The partition function of actual progression-free subsets at typical
lengths. One good set and one family of containers work for every activity. -/
namespace Erdos142WeightedCounting
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142DyadicGrid Erdos142CountingTransfer
  Erdos142MovingWindows Erdos142Counting Erdos142DyadicMass Erdos142LogDensity
  Erdos142TwoRounds Erdos142ContainerFamilies
open scoped Topology
set_option maxHeartbeats 2000000

/-- A common family with a small logarithmic count and small maximal size. -/
theorem typical_cover {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n) :
    Budget k n (entropyConstant k*(1/(phase n:ℝ))*(r k n:ℝ))
      ((1+8/(phase n:ℝ))*(r k n:ℝ)) := by
  let q := phase n
  let A := 16*(2:ℝ)^(lossIndex k q)*(r k n:ℝ)
  let U := (1+8/(q:ℝ))*(r k n:ℝ)
  have q₄ : 4≤q := by have := data.large; change 8≤q at this; omega
  have first := refine_cover (by omega : 1<k) (initial k n)
    (by dsimp [rate]; positivity) data.small₀ (U:=A)
    (fun _ inside cheap => coarse_size hk data.pos (by omega) data.room₀ data.primes₀ data.err₀ inside cheap)
  have second := refine_cover (by omega : 1<k) first
    (by dsimp [rate]; positivity) data.small₁ (U:=U)
    (fun _ inside cheap => fine_size hk data.pos (Nat.log 2 n) q rfl rfl q₄ good
      data.room₁ data.window data.primes₁ data.err₁ data.pad inside cheap)
  apply enlarge second _ le_rfl
  apply le_trans _ (entropy_payment data)
  dsimp only [A,q]
  ring_nf
  exact le_rfl

noncomputable def pressure (k n : ℕ) (w : ℝ) : ℝ := log (partition k n w)/(r k n:ℝ)

theorem positive_size {k n : ℕ} (hk : 3≤k) (hn : 0<n) : 0<(r k n:ℝ) :=
  (div_pos_iff_of_pos_right (by exact_mod_cast hn : 0<(n:ℝ))).mp
    ((exp_pos _).trans_le (behrend_density hk n hn))

theorem pointwise_weight {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n)
    {w : ℝ} (hw : 0≤w) :
    log (1+w) ≤ pressure k n w ∧ pressure k n w ≤
      log (1+w)+(entropyConstant k+8*log (1+w))*(1/(phase n:ℝ)) := by
  obtain ⟨C,cov,size,cnt⟩ := typical_cover hk data good
  have h := log_partition_bounds (by omega : 1<k) cov (fun B hb => (size B hb).2) hw
  have rp := positive_size hk data.pos
  refine ⟨(le_div_iff₀ rp).mpr (by simpa only [mul_comm] using h.1),(div_le_iff₀ rp).mpr ?_⟩
  exact h.2.trans ((add_le_add cnt le_rfl).trans_eq (by ring))

theorem along_good_weight {k : ℕ} (hk : 3≤k) {w : ℝ} (hw : 0≤w) :
    Tendsto (fun n => pressure k n w) ((atTop : Filter ℕ) ⊓ 𝓟 {n | ¬bad k 4 n})
      (𝓝 (log (1+w))) := by
  let F := (atTop : Filter ℕ) ⊓ 𝓟 {n | ¬bad k 4 n}
  have restr : F ≤ atTop := inf_le_left
  have valid : ∀ᶠ n in F, ¬ bad k 4 n := (show F ≤ 𝓟 {n | ¬bad k 4 n} from inf_le_right)
    (by simp : ∀ᶠ n in 𝓟 {n | ¬bad k 4 n}, ¬bad k 4 n)
  have inv : Tendsto (fun n : ℕ => 1/(phase n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp phase_atTop)
  have upper := (tendsto_const_nhds (x:=log (1+w)) (f:=F)).add
    ((tendsto_const_nhds (x:=entropyConstant k+8*log (1+w))).mul (inv.mono_left restr))
  rw [mul_zero,add_zero] at upper
  have bounds := ((eventually_ready hk).filter_mono restr).and valid |>.mono
    (fun _ ⟨d,g⟩ => pointwise_weight hk d g hw)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))

/-- The typical-length set is simultaneous for all nonnegative real activities. -/
theorem all_activities {k : ℕ} (hk : 3≤k) :
    ∃ G : Set ℕ, Tendsto (fun X : ℕ => mass (fun n => n∉G) X/log (X:ℝ)) atTop (𝓝 0) ∧
      ∀ w : ℝ, 0≤w → Tendsto (fun n => pressure k n w) ((atTop : Filter ℕ) ⊓ 𝓟 G)
        (𝓝 (log (1+w))) := by
  refine ⟨{n | ¬bad k 4 n},?_,fun _ hw => along_good_weight hk hw⟩
  simpa only [Set.mem_ofPred_eq,not_not] using behrend_moving hk

#print axioms typical_cover
#print axioms pointwise_weight
#print axioms all_activities
end Erdos142WeightedCounting
