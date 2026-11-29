import Seven
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Quantitative losses of progression-free density along divisible scales.
The input is Behrend's classical construction in Mathlib, together with
interval subadditivity. -/
namespace Erdos142ScaleLoss
open Finset Real Erdos142Seven
open scoped BigOperators
set_option maxHeartbeats 1600000

theorem interval_cap (k n : ℕ) : r k n≤n := by
  apply csSup_le'
  rintro _ ⟨S,room,_,rfl⟩
  simpa using card_le_card room

/-- Move Mathlib's zero-based Roth witness into the project's interval
and use its first three positions to rule out longer progressions. -/
theorem roth_le {k : ℕ} (hk : 3≤k) (n : ℕ) : rothNumberNat n≤r k n := by
  obtain ⟨T,room,size,free⟩ := rothNumberNat_spec n
  let S := T.image (·+1)
  have roomS : S⊆Icc 1 n := by
    rintro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := mem_range.mp (room hy)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have good : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff (by omega : 1<k) _).mpr
    intro a d hd run
    obtain ⟨x,hx,ex⟩ := mem_image.mp (run 0 (by omega))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (run 1 (by omega))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (run 2 (by omega))
    have eq : x+z=y+y := by omega
    have := threeAPFree_iff_eq_right.mp free (mem_coe.mpr hx) (mem_coe.mpr hy) (mem_coe.mpr hz) eq
    omega
  have count : S.card=rothNumberNat n := (card_image_of_injective _ (add_left_injective 1)).trans size
  rw [←count]
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,roomS,good,rfl⟩
  refine ⟨n,?_⟩
  rintro z ⟨U,h,_,rfl⟩
  simpa using card_le_card h

noncomputable def density (k n : ℕ) : ℝ := (r k n : ℝ)/n

theorem behrend_density {k : ℕ} (hk : 3≤k) (n : ℕ) (hn : 0<n) :
    exp (-4*sqrt (log (n:ℝ)))≤density k n := by
  apply (le_div_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
  rw [mul_comm]
  exact Behrend.roth_lower_bound.trans (by exact_mod_cast roth_le hk n)

private theorem pos {k n : ℕ} (hk : 3≤k) (hn : 0<n) : 0<density k n :=
  (exp_pos _).trans_le (behrend_density hk n hn)

private theorem cap {k n : ℕ} (hn : 0<n) : density k n≤1 := by
  apply (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr
  exact_mod_cast interval_cap k n

theorem multiple_upper (k b n : ℕ) (hk : 1<k) : r k (b*n)≤b*r k n := by
  induction b with
  | zero => simpa using interval_cap k 0
  | succ b ih =>
    simp only [Nat.succ_mul]
    exact (subadditive k _ _ hk).trans (Nat.add_le_add_right ih _)

theorem density_le_of_dvd {k m n : ℕ} (hk : 1 < k) (hm : 0 < m) (hn : 0 < n) (divides : m∣n) :
    density k n≤density k m := by
  obtain ⟨b,eq⟩ := divides
  have mul := multiple_upper k b m hk
  have same : n=b*m := eq.trans (Nat.mul_comm m b)
  rw [←same] at mul
  have h : (r k n : ℝ)≤(b:ℝ)*r k m := by exact_mod_cast mul
  apply (div_le_div_iff₀ (by exact_mod_cast hn : 0<(n:ℝ)) (by exact_mod_cast hm : 0<(m:ℝ))).mpr
  calc
    _ ≤ ((b:ℝ)*r k m)*m := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [same,Nat.cast_mul]; ring

private theorem telescopes (d : ℕ → ℝ) (J : ℕ) :
    (∑ j∈range J, (log (d j)-log (d (j+1))))=log (d 0)-log (d J) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ,ih]; ring

/-- Total logarithmic loss is bounded by the construction at the last scale. -/
theorem loss_budget {k : ℕ} (hk : 3≤k) (N : ℕ → ℕ) (positive : ∀ j, 0<N j) (J : ℕ) :
    (∑ j∈range J, (log (density k (N j))-log (density k (N (j+1)))))≤
      4*sqrt (log (N J : ℝ)) := by
  rw [telescopes]
  have first := log_nonpos (pos hk (positive 0)).le (cap (k:=k) (positive 0))
  have last := log_le_log (exp_pos _) (behrend_density hk (N J) (positive J))
  rw [log_exp] at last
  linarith

/-- The total relative deficit also has a square-root bound. -/
theorem sum_deficits {k : ℕ} (hk : 3≤k) (N : ℕ → ℕ) (positive : ∀ j, 0<N j) (J : ℕ) :
    (∑ j∈range J, (1-density k (N (j+1))/density k (N j)))≤4*sqrt (log (N J : ℝ)) := by
  apply le_trans (Finset.sum_le_sum (g:=fun j => log (density k (N j))-log (density k (N (j+1)))) ?_)
    (loss_budget hk N positive J)
  intro j _
  have before := pos hk (positive j)
  have after := pos hk (positive (j+1))
  have h := log_le_sub_one_of_pos (div_pos after before)
  rw [log_div after.ne' before.ne'] at h
  linarith

noncomputable def slow (k : ℕ) (N : ℕ → ℕ) (s : ℝ) (J : ℕ) : Finset ℕ :=
  (range J).filter (fun j => density k (N (j+1))≤exp (-s)*density k (N j))

theorem slow_count {k : ℕ} (hk : 3≤k) (N : ℕ → ℕ) (positive : ∀ j, 0<N j)
    (nested : ∀ j, N j∣N (j+1)) (s : ℝ) (J : ℕ) :
    s*(slow k N s J).card≤4*sqrt (log (N J : ℝ)) := by
  classical
  let d (j : ℕ) := density k (N j)
  have each (j : ℕ) : (if d (j+1)≤exp (-s)*d j then s else 0)≤log (d j)-log (d (j+1)) := by
    have before : 0<d j := pos hk (positive j)
    have after : 0<d (j+1) := pos hk (positive (j+1))
    split_ifs with h
    · have t := log_le_log after h
      rw [log_mul (exp_ne_zero _) before.ne',log_exp] at t
      linarith
    · exact sub_nonneg.mpr (log_le_log after (density_le_of_dvd (by omega) (positive j) (positive _) (nested j)))
  have bound := (sum_le_sum (s:=range J) (fun j _ => each j)).trans (loss_budget hk N positive J)
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,mul_comm s,slow,d] using bound

#print axioms slow_count
#print axioms sum_deficits
end Erdos142ScaleLoss
