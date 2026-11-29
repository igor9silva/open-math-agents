import ContagemDeSubconjuntos

/-! A finite partition-function estimate and exponential tilting for the actual
family of progression-free subsets. The same finite cover works for every weight. -/
namespace Erdos142WeightedCounting
open Finset Real Erdos142Counting Erdos142Seven
set_option maxHeartbeats 1700000

noncomputable def partition (k n : ℕ) (w : ℝ) : ℝ :=
  ∑ S ∈ family k n, w^S.card

theorem weights_powerset (V : Finset ℕ) (w : ℝ) :
    ∑ S ∈ V.powerset, w^S.card = (1+w)^V.card := by
  simpa using (prod_one_add (f:=fun _ : ℕ => w) V).symm

theorem partition_lower {k n : ℕ} (hk : 1<k) {w : ℝ} (hw : 0≤w) :
    (1+w)^(r k n) ≤ partition k n w := by
  obtain ⟨A,ha,size⟩ := extremizer hk n
  obtain ⟨inside,free⟩ := mem_family.mp ha
  have sub : A.powerset ⊆ family k n := by
    intro B hb
    have inc := mem_powerset.mp hb
    exact mem_family.mpr ⟨inc.trans inside, fun t h => free t (h.trans (by exact_mod_cast inc))⟩
  rw [←size,←weights_powerset]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg hw _)

theorem partition_upper {k n : ℕ} {C : Finset (Finset ℕ)} (cov : Covers k n C)
    {w : ℝ} (hw : 0≤w) : partition k n w ≤ ∑ B ∈ C, (1+w)^B.card := by
  classical
  let F := family k n
  let f := fun (s B : Finset ℕ) => if s ⊆ B then w^s.card else 0
  calc
    _ ≤ ∑ s ∈ F, ∑ B ∈ C, f s B := by
      apply sum_le_sum
      intro s hs
      obtain ⟨B,hB,inc⟩ := cov s hs
      have v := single_le_sum (s:=C) (f:=f s) (fun i _ => by dsimp [f]; split <;> positivity) hB
      simpa only [f,if_pos inc] using v
    _ = ∑ B ∈ C, ∑ s ∈ F, f s B := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro B _
      rw [←weights_powerset]
      have eq : ∑ s ∈ F, f s B = ∑ s ∈ F.filter (fun s => s ⊆ B), w^s.card := by
        rw [sum_filter]
      rw [eq]
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact mem_powerset.mpr (mem_filter.mp hs).2
      · exact fun s _ _ => pow_nonneg hw _

theorem log_partition_bounds {k n : ℕ} (hk : 1<k) {C : Finset (Finset ℕ)}
    (cov : Covers k n C) {U w : ℝ} (cap : ∀ B ∈ C, (B.card:ℝ) ≤ U) (hw : 0 ≤ w) :
    (r k n:ℝ)*log (1+w) ≤ log (partition k n w) ∧
    log (partition k n w) ≤ log (C.card:ℝ)+U*log (1+w) := by
  have wp : 0 < 1+w := by linarith
  have wl : 0 ≤ log (1+w) := log_nonneg (by linarith)
  have low := partition_lower (n:=n) hk hw
  have pos := (pow_pos wp _).trans_le low
  have raw := partition_upper cov hw
  have ub : partition k n w ≤ (C.card:ℝ)*exp (U*log (1+w)) := calc
    _ ≤ _ := raw
    _ ≤ ∑ _B ∈ C, exp (U*log (1+w)) := by
      apply sum_le_sum
      intro B hb
      rw [←exp_log (pow_pos wp B.card),log_pow]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (cap _ hb) wl)
    _ = _ := by simp
  have cp := (mul_pos_iff_of_pos_right (exp_pos _)).mp (pos.trans_le ub)
  have a := log_le_log (pow_pos wp _) low
  have b := log_le_log pos ub
  rw [log_pow] at a
  rw [log_mul cp.ne' (exp_pos _).ne',log_exp] at b
  exact ⟨a,b⟩

#print axioms partition_upper
#print axioms log_partition_bounds
end Erdos142WeightedCounting
