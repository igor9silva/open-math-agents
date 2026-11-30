import TranslacoesDaColunaRegular
import PerfilIntegralAteDiagonal

/-! Classification and census for the short interval preceding any
regular mixed threshold. Each translate gives precisely one optimizer. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142MixedPlateau Erdos142Seven Erdos142Composite
set_option maxHeartbeats 1900000

noncomputable def coversOfBudget (k n c : ℕ) : Finset (Finset ℕ) := by
  classical exact (Icc 1 n).powerset.filter (fun H => hits k n H ∧ H.card < c)

theorem mem_coversOfBudget {k n c : ℕ} {H : Finset ℕ} :
    H∈coversOfBudget k n c ↔ H⊆Icc 1 n ∧ hits k n H ∧ H.card < c := by
  classical simp [coversOfBudget]

theorem translated_census_of_hits {p m d c n w : ℕ} (pp : 0 < p) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < c) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+(w-2*m) ≤ p+m) (price : m*(2*d+w+1)+(w-2*m) ≤ p+m)
    (wp : w ≤ p) (w1 : 0 < w) (room : w+2 ≤ c) (edge : n+w=c*p+2*m)
    (met : ∀ b,b < w → hits (p+m) n (shiftedSites p m c b)) :
    coversOfBudget (p+m) n c=(range w).image (shiftedSites p m c) ∧
    (coversOfBudget (p+m) n c).card=w ∧ r (p+m) n=n-(c-1) := by
  classical
  have hk : 1 < p+m := by omega
  have prior:=Nat.mul_le_mul_right p (show c-1+1 ≤ c by omega)
  rw [Nat.succ_mul] at prior
  have cmin:=Nat.le_mul_of_pos_right (c-1) pp
  have cn : c-1 ≤ n := by omega
  have full {F : Finset ℕ} (box : F⊆Icc 1 n) (hit : hits (p+m) n F) (sz : F.card=c-1) :
      ∃ b,b < w ∧ F=shiftedSites p m c b := by
    obtain ⟨y,ord⟩:=ordered_exists (by omega) box sz
    obtain ⟨b,bnd,fix⟩:=one_phase ord hk.le hit d2 dc cover cost price (by omega) w1 room (by omega)
    exact ⟨b,by omega,phase_to_set ord fix⟩
  have fixed {F : Finset ℕ} (box : F⊆Icc 1 n) (hit : hits (p+m) n F) (few : F.card < c) :
      F.card=c-1 := by
    apply full_budget cn (by omega) box hit few
    intro T ft th ts
    obtain ⟨b,bw,rfl⟩:=full ft th ts
    exact (shifted_data pp (by omega) (by omega) bw wp edge).2.2
  have fam : coversOfBudget (p+m) n c=(range w).image (shiftedSites p m c) := by
    ext F
    rw [mem_coversOfBudget]
    constructor
    · rintro ⟨box,hit,few⟩
      obtain ⟨b,bw,rfl⟩:=full box hit (fixed box hit few)
      exact mem_image.mpr ⟨b,mem_range.mpr bw,rfl⟩
    · intro mem
      obtain ⟨b,bw,rfl⟩:=mem_image.mp mem
      have small:=mem_range.mp bw
      obtain ⟨fit,sz,_⟩:=shifted_data pp (by omega) (by omega) small wp edge
      exact ⟨fit,met b small,by omega⟩
  refine ⟨fam,by rw [fam,card_image_of_injOn (shifted_injective (by omega) wp),card_range],?_⟩
  apply Erdos142NearDiagonal.threshold_plateau (c:=c-1) hk
  · apply mixed_le_of_no_hit hk cn
    intro F fit hit few
    have sz:=fixed fit hit (by omega)
    omega
  · rw [Nat.sub_add_cancel (show 1 ≤ c by omega)]
    obtain ⟨fit,sz,_⟩:=shifted_data (p:=p) pp (by omega) (by omega) (b:=0) w1 wp edge
    exact mixed_gt_of_hit hk fit (met 0 w1) (by omega)

theorem translated_census {p m d c n w : ℕ} (pp : 0 < p) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < c) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+(w-2*m) ≤ p+m) (price : m*(2*d+w+1)+(w-2*m) ≤ p+m)
    (wp : w ≤ p) (w1 : 0 < w) (room : w+2 ≤ c) (edge : n+w=c*p+2*m)
    (met : hits (p+m) (c*p+2*m-1) (regularSites p m c)) :
    coversOfBudget (p+m) n c=(range w).image (shiftedSites p m c) ∧
    (coversOfBudget (p+m) n c).card=w ∧ r (p+m) n=n-(c-1) :=
  translated_census_of_hits pp m2 d2 dc cover cost price wp w1 room edge
    (fun _ bw => shifted_hits bw edge met)

theorem prime_translation_census {p m d c n w : ℕ} (pr : p.Prime) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < c) (last_ : c+2 ≤ p+m) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+(w-2*m) ≤ p+m) (price : m*(2*d+w+1)+(w-2*m) ≤ p+m)
    (wp : w ≤ p) (w1 : 0 < w) (room : w+2 ≤ c) (edge : n+w=c*p+2*m) :
    coversOfBudget (p+m) n c=(range w).image (shiftedSites p m c) ∧
    (coversOfBudget (p+m) n c).card=w ∧ r (p+m) n=n-(c-1) := by
  have more:=Nat.mul_le_mul_left m (show 3 ≤ 3*d+1 by omega)
  have mp : 2*m ≤ p+1 := by omega
  apply translated_census pr.pos m2 d2 dc cover cost price wp w1 room edge
  apply (regular_valid_for_steps (s:=p) (c:=c) m2 (by omega) (by omega) _).2.2
  intro e ep _ fits
  exact (Nat.coprime_of_lt_prime ep.ne' (large_steps_do_not_fit mp m2 last_ fits) pr).symm

#print axioms translated_census
#print axioms prime_translation_census
end Erdos142OrderedSites
