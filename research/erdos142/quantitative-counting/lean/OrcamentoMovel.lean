import DensidadeLogaritmica

/-! An endpoint-sensitive version of the block estimate. Keeping the true
terminal log-density allows Rankin-type lower bounds and moving windows. -/
namespace Erdos142MovingBudget
open Finset Real Filter Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142DyadicMass
open scoped Topology BigOperators
set_option maxHeartbeats 1800000

noncomputable def budget (k b j : ℕ) := -log (D k b j)

theorem antitone {k b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) : Antitone (D k b) := by
  intro i j le
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  exact density_le_of_dvd (by omega) (pow_pos hb _) (pow_pos hb _) ⟨b^h,pow_add _ _ _⟩

theorem budget_mono {k b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) : Monotone (budget k b) := by
  intro i j ord
  exact neg_le_neg (log_le_log (D_pos hk hb _) (antitone hk hb ord))

noncomputable def shifted (k b L H : ℕ) (c : ℝ) (J : ℕ) : Finset ℕ := by
  classical
  exact (range J).filter (fun j => Uneven k b H c (j+L))

theorem endpoint_count {k b L H : ℕ} {c s : ℝ} (hk : 3 ≤ k) (hb : 0 < b) (hc : 0 ≤ c)
    (margin : (1+1/(b:ℝ)^L)^2*c ≤ exp (-s)) (J : ℕ) :
    s*(shifted k b L H c J).card ≤ ((L+L+H:ℕ):ℝ)*budget k b (J+(L+L+H)) := by
  classical
  let w := L+L+H
  let a (j : ℕ) := log (D k b j)
  let P (j : ℕ) := Uneven k b H c (j+L)
  have first (j : ℕ) : (if P j then s else 0) ≤ a j-a (j+w) := by
    split_ifs with bad
    · exact endpoint_loss hk hb hc margin bad
    · exact sub_nonneg.mpr (log_le_log (D_pos hk hb _) (antitone hk hb (by omega)))
  have ends (i : ℕ) (mem : i∈range w) : a i-a (J+i) ≤ budget k b (J+w) := by
    have begin : a i ≤ 0 := log_nonpos (D_pos hk hb _).le (D_le_one hb _)
    have chain : -a (J+i) ≤ budget k b (J+w) :=
      budget_mono hk hb (Nat.add_le_add_left (mem_range.mp mem).le J)
    linarith
  have left := sum_le_sum (s:=range J) (fun j _ => first j)
  rw [weighted_telescope] at left
  have bound := left.trans (sum_le_sum ends)
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,card_range,mul_comm s,P,w,shifted] using bound

def Occupied (P : ℕ → Prop) (j : ℕ) : Prop := ∃ n, 2^j ≤ n ∧ n < 2^(j+1) ∧ P n

/-- The first e exponents are unrestricted. Later occupied shells inject into
padded bad blocks with the corresponding exponent shift. -/
theorem shift_cover (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (J e : ℕ)
    (after : ∀ j, j+e < J → P (j+e) → Q j) :
    ((range J).filter P).card ≤ e+((range J).filter Q).card := by
  let U := (range J).filter Q
  have sub : (range J).filter P ⊆ range e ∪ U.image (·+e) := by
    intro j hj
    obtain ⟨lo,yes⟩ := mem_filter.mp hj
    have high := mem_range.mp lo
    by_cases early : j < e
    · exact mem_union_left _ (mem_range.mpr early)
    · have eq : j-e+e=j := by omega
      have covers : Q (j-e) := after (j-e) (by omega) (eq.symm ▸ yes)
      exact mem_union_right _ (mem_image.mpr ⟨j-e,mem_filter.mpr ⟨mem_range.mpr (by omega),covers⟩,eq⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (range e).card+(U.image (·+e)).card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_image_le _

theorem moving_mass {k L H J e : ℕ} {c s : ℝ} (hk : 3 ≤ k) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (margin : (1+1/(2:ℝ)^L)^2*c ≤ exp (-s)) (P : ℕ → Prop)
    (detect : ∀ j, j+e < J → Occupied P (j+e) → Uneven k 2 H c (j+L)) :
    s*mass P (2^J) ≤ s*e+((L+L+H:ℕ):ℝ)*budget k 2 (J+(L+L+H)) := by
  classical
  have first := dyadic P (Occupied P) (fun _ n lo hi mem => ⟨n,lo,hi,mem⟩) J
  have count := shift_cover (Occupied P) (fun j => Uneven k 2 H c (j+L)) J e detect
  have second : (((range J).filter (Occupied P)).card:ℝ) ≤ e+(shifted k 2 L H c J).card := by
    exact_mod_cast count
  have mul := mul_le_mul_of_nonneg_left (first.trans second) hs
  have bound := endpoint_count (H:=H) hk (by decide) hc margin J
  linarith only [mul,bound]

#print axioms endpoint_count
#print axioms moving_mass
end Erdos142MovingBudget
