import BlocosDeEscalas

/-! Quantitative count of blocks containing any two lengths with a fixed
relative fall in progression-free density. -/
namespace Erdos142ScaleBlocks
open Finset Real Filter Erdos142ScaleLoss Erdos142Seven
open scoped BigOperators Topology
set_option maxHeartbeats 2200000

theorem padded_count {k b L H : ℕ} {c s : ℝ} (hk : 3≤k) (hb : 0<b) (hc : 0≤c)
    (margin : (1+1/(b:ℝ)^L)^2*c≤exp (-s)) (J : ℕ) :
    s*((range J).filter (fun j => @decide (Uneven k b H c (j+L)) (Classical.propDecidable _))).card ≤
      ((L+L+H : ℕ):ℝ)*(4*sqrt (((J+(L+L+H) : ℕ) : ℝ)*log (b:ℝ))) := by
  classical
  let w := L+L+H
  let a (i : ℕ) := log (D k b i)
  let P (j : ℕ) := Uneven k b H c (j+L)
  have nonneg (j : ℕ) : 0≤a j-a (j+w) := by
    apply sub_nonneg.mpr (log_le_log (D_pos hk hb _) _)
    exact density_le_of_dvd (by omega) (pow_pos hb _) (pow_pos hb _) ⟨b^w,pow_add b j w⟩
  have first (j : ℕ) : (if P j then s else 0)≤a j-a (j+w) := by
    split_ifs with bad
    · exact endpoint_loss hk hb hc margin bad
    · exact nonneg j
  have entry (i : ℕ) (hi : i∈range w) :
      a i-a (J+i)≤4*sqrt (((J+w:ℕ):ℝ)*log (b:ℝ)) := by
    have start : a i≤0 := log_nonpos (D_pos hk hb _).le (D_le_one hb _)
    have lower := log_le_log (exp_pos _) (behrend_density hk (b^(J+i)) (pow_pos hb _))
    rw [log_exp,Nat.cast_pow,log_pow] at lower
    change -4*sqrt (((J+i : ℕ):ℝ)*log (b:ℝ))≤a (J+i) at lower
    have logb : 0≤log (b:ℝ) := log_nonneg (by exact_mod_cast (show 1≤b by omega))
    have indices : (J+i : ℕ)≤J+w := Nat.add_le_add_left (mem_range.mp hi).le J
    have order := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast indices :
      ((J+i:ℕ):ℝ)≤((J+w:ℕ):ℝ)) logb)
    linarith
  have small := sum_le_sum (s:=range J) (fun j _ => first j)
  rw [weighted_telescope] at small
  have result := small.trans (sum_le_sum entry)
  simp only [←sum_filter,sum_const,nsmul_eq_mul,card_range] at result
  simpa only [decide_eq_true_eq,P,w,mul_comm s] using result

private theorem shift_bound (P : ℕ → Prop) [DecidablePred P] (J L : ℕ) :
    ((range J).filter P).card≤L+((range J).filter (fun j => P (j+L))).card := by
  let U := (range J).filter (fun j => P (j+L))
  have sub : (range J).filter P⊆range L ∪ U.image (·+L) := by
    intro j hj
    obtain ⟨low,mem⟩ := mem_filter.mp hj
    by_cases early : j<L
    · exact mem_union_left _ (mem_range.mpr early)
    · have eq : j-L+L=j := by omega
      have smaller := mem_range.mp low
      exact mem_union_right _ (mem_image.mpr ⟨j-L,
        mem_filter.mpr ⟨mem_range.mpr (by omega),eq.symm ▸ mem⟩,eq⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (range L).card+(U.image (·+L)).card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_image_le _

theorem block_count {k b L H : ℕ} {c s : ℝ} (hk : 3≤k) (hb : 0<b) (hc : 0≤c) (hs : 0 ≤ s)
    (margin : (1+1/(b:ℝ)^L)^2*c≤exp (-s)) (J : ℕ) :
    s*(blocks k b H c J).card ≤ s*L+
      ((L+L+H : ℕ):ℝ)*(4*sqrt (((J+(L+L+H) : ℕ) : ℝ)*log (b:ℝ))) := by
  classical
  have bound := padded_count (H:=H) hk hb hc margin J
  simp only [decide_eq_true_eq] at bound
  have cnt := shift_bound (Uneven k b H c) J L
  have realCnt : ((blocks k b H c J).card : ℝ)≤L+
      (((range J).filter (fun j => Uneven k b H c (j+L))).card : ℝ) := by
    exact_mod_cast cnt
  have := mul_le_mul_of_nonneg_left realCnt hs
  linarith

#print axioms block_count
end Erdos142ScaleBlocks
