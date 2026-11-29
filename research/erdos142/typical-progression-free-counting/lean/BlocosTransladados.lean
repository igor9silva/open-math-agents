import OrcamentoMovel
import RankinWindows

/-! Extend witeg4's translated geometric-grid bound to arbitrary pairs of
integer lengths within each block. Inputs are RankinWindows.window_bound
at aed882cb97868ecb75d96d20947875422bd67ee2 and the interval padding lemma. -/
namespace Erdos142TranslatedBlocks
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142MovingBudget
open scoped Topology BigOperators
set_option maxHeartbeats 1900000

noncomputable def caught (k b H start J : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (range J).filter (fun j => Uneven k b H c (start+j))

theorem identity {k b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) (j : ℕ) :
    budget k b j=RankinWindows.deficiency k b j := by
  have den : 0 < ((b^j:ℕ):ℝ) := by exact_mod_cast pow_pos hb j
  have positive := D_pos hk hb j
  change 0 < (r k (b^j):ℝ)/((b^j:ℕ):ℝ) at positive
  have num := (div_pos_iff_of_pos_right den).mp positive
  unfold budget D density RankinWindows.deficiency
  rw [log_div num.ne' den.ne',Nat.cast_pow,log_pow]
  ring

/-- Uniformity in start is inherited from the product estimate. The lengths
whose densities witness a bad block may be any integers in that block. -/
theorem any_start {k b t : ℕ} (hk : 3 ≤ k) (ht : 2^t < k) (hb : 2 ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (start J L H : ℕ) (c s : ℝ), 0 ≤ c → 0 ≤ s →
    (1+1/(b:ℝ)^L)^2*c ≤ exp (-s) →
    s*(caught k b H start J c).card ≤ s*L+((L+L+H:ℕ):ℝ)*(A+B*(J:ℝ)^(1/((t:ℝ)+1))) := by
  classical
  obtain ⟨A,B,pa,pb,win⟩ := RankinWindows.window_bound hk ht hb
  refine ⟨A,B,pa,pb,?_⟩
  intro start J L H c s hc hs margin
  let w := L+L+H
  let a (j : ℕ) := log (D k b (start+j))
  let P (j : ℕ) := Uneven k b H c (start+j)
  have nonzero : 0 < b := by omega
  have price (j : ℕ) : (if P (j+L) then s else 0) ≤ a j-a (j+w) := by
    split_ifs with bad
    · have hit : Uneven k b H c (start+j+L) := by simpa only [P,Nat.add_assoc] using bad
      simpa only [a,w,Nat.add_assoc] using endpoint_loss hk nonzero hc margin hit
    · exact sub_nonneg.mpr (log_le_log (D_pos hk nonzero _) (antitone hk nonzero (by omega)))
  have ends (i : ℕ) (_ : i∈range w) : a i-a (J+i) ≤ A+B*(J:ℝ)^(1/((t:ℝ)+1)) := by
    have rate := win (start+i) J
    rw [←identity hk nonzero,←identity hk nonzero,show start+i+J=start+(J+i) by omega] at rate
    change -a (J+i)- -a i ≤ _ at rate
    linarith
  have left := sum_le_sum (s:=range J) (fun j _ => price j)
  rw [weighted_telescope] at left
  have bound := left.trans (sum_le_sum ends)
  simp only [←sum_filter,sum_const,nsmul_eq_mul,card_range] at bound
  have raw := shift_cover P (fun j => P (j+L)) J L (fun _ _ yes => yes)
  have cv : ((caught k b H start J c).card:ℝ) ≤ L+(((range J).filter (fun j => P (j+L))).card:ℝ) := by
    exact_mod_cast raw
  have mul := mul_le_mul_of_nonneg_left cv hs
  change _ ≤ s*L+(w:ℝ)*(A+B*(J:ℝ)^(1/((t:ℝ)+1)))
  nlinarith only [mul,bound]

#print axioms any_start
end Erdos142TranslatedBlocks
