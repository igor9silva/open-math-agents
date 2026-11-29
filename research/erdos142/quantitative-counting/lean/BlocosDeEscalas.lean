import EscalasGeometricas

/-! Uniform control of the density on whole multiplicative blocks. A long
interval is covered by complete copies of a shorter interval and one
remainder. Close densities at well-separated endpoints therefore constrain
every intermediate length that is suitably far from both endpoints. -/
namespace Erdos142ScaleBlocks
open Finset Real Erdos142Seven Erdos142ScaleLoss
open scoped BigOperators
set_option maxHeartbeats 2100000

theorem interval_mono (k : ℕ) {m n : ℕ} (h : m≤n) : r k m≤r k n := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S,room,free,rfl⟩
  refine le_csSup ?_ ⟨S,room.trans (Icc_subset_Icc_right h),free,rfl⟩
  refine ⟨n,?_⟩
  rintro z ⟨U,hU,_,rfl⟩
  simpa using card_le_card hU

theorem cover_remainder {k n : ℕ} (hk : 1<k) (hn : 0<n) (m : ℕ) :
    r k m≤(m/n+1)*r k n := by
  have eq := Nat.div_add_mod m n
  calc
    _ = r k (n*(m/n)+m%n) := congrArg (r k) eq.symm
    _ ≤ r k (n*(m/n))+r k (m%n) := subadditive k _ _ hk
    _ ≤ (m/n)*r k n+r k n := by
      rw [Nat.mul_comm n (m/n)]
      exact Nat.add_le_add (multiple_upper k (m/n) n hk) (interval_mono _ (Nat.mod_lt _ hn).le)
    _ = _ := (Nat.succ_mul _ _).symm

theorem compare_density {k n m t : ℕ} (hk : 1 < k) (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (gap : t*n ≤ m) :
    density k m≤(1+1/(t:ℝ))*density k n := by
  have bound : r k m*n≤(m+n)*r k n := calc
    _ ≤ ((m/n+1)*r k n)*n := Nat.mul_le_mul_right n (cover_remainder hk hn m)
    _ = ((m/n)*n+n)*r k n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self m n) n)
  have positives : 0<(n:ℝ) ∧ 0<(m:ℝ) ∧ 0<(t:ℝ) := by exact_mod_cast (show _ ∧ _ ∧ _ from ⟨hn,hm,ht⟩)
  obtain ⟨n₀,m₀,t₀⟩ := positives
  have real_bound : (r k m : ℝ)*n≤((m:ℝ)+n)*r k n := by exact_mod_cast bound
  have any : density k m≤(1+(n:ℝ)/m)*density k n := by
    unfold density
    field_simp
    nlinarith only [real_bound]
  apply any.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold density; positivity)
  apply add_le_add (le_refl (1:ℝ))
  apply (div_le_div_iff₀ m₀ t₀).mpr
  have hcast : (t:ℝ)*n ≤ m := by exact_mod_cast gap
  linarith only [hcast,mul_comm (t:ℝ) n]

noncomputable def D (k b j : ℕ) := density k (b^j)

theorem D_pos {k b : ℕ} (hk : 3≤k) (hb : 0<b) (j : ℕ) : 0<D k b j :=
  (exp_pos _).trans_le (behrend_density hk _ (pow_pos hb j))

theorem D_le_one {k b : ℕ} (hb : 0<b) (j : ℕ) : D k b j≤1 := by
  apply (div_le_one (by exact_mod_cast pow_pos hb j : 0<((b^j:ℕ):ℝ))).mpr
  exact_mod_cast interval_cap k (b^j)

theorem weighted_telescope (a : ℕ → ℝ) (J w : ℕ) :
    (∑ j∈range J, (a j-a (j+w)))=∑ i∈range w, (a i-a (J+i)) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have shift : (∑ j∈range J, (a (j+w)-a (j+w+1)))=a w-a (J+w) := by
      clear ih
      induction J with
      | zero => simp
      | succ J h => rw [sum_range_succ,h,show J+1+w=J+w+1 by omega]; ring
    calc
      _ = ∑ j∈range J, ((a j-a (j+w))+(a (j+w)-a (j+w+1))) := by
        apply sum_congr rfl
        intro j _
        rw [show j+(w+1)=j+w+1 by omega]
        ring
      _ = _ := by rw [sum_add_distrib,ih,shift,sum_range_succ]

def Uneven (k b H : ℕ) (c : ℝ) (j : ℕ) : Prop :=
  ∃ n∈Icc (b^j) (b^(j+H)), ∃ m∈Icc (b^j) (b^(j+H)), density k m≤c*density k n

noncomputable def blocks (k b H : ℕ) (c : ℝ) (J : ℕ) : Finset ℕ := by
  classical
  exact (range J).filter (fun j => Uneven k b H c j)

theorem endpoint_loss {k b L H j : ℕ} {c s : ℝ} (hk : 3≤k) (hb : 0<b)
    (hc : 0≤c) (margin : (1+1/(b:ℝ)^L)^2*c≤exp (-s)) (uneven : Uneven k b H c (j+L)) :
    s≤log (D k b j)-log (D k b (j+(L+L+H))) := by
  obtain ⟨n,hn,m,hm,bad⟩ := uneven
  obtain ⟨nlow,_⟩ := mem_Icc.mp hn
  obtain ⟨mlow,mhigh⟩ := mem_Icc.mp hm
  let a : ℝ := 1+1/(b:ℝ)^L
  have base := pow_pos hb j
  have pad := pow_pos hb L
  have ngap : b^L*b^j≤n := by simpa [pow_add,mul_comm] using nlow
  have mgap : b^L*m≤b^(j+(L+L+H)) := by
    calc
      _ ≤ b^L*b^(j+L+H) := Nat.mul_le_mul_left _ mhigh
      _ = _ := by rw [←pow_add]; congr 1; omega
  have lower : density k n≤a*D k b j := by
    simpa [a,D,Nat.cast_pow] using compare_density (by omega : 1<k) base ((pow_pos hb _).trans_le nlow) pad ngap
  have upper : D k b (j+(L+L+H))≤a*density k m := by
    simpa [a,D,Nat.cast_pow] using compare_density (by omega : 1<k) ((pow_pos hb _).trans_le mlow) (pow_pos hb _) pad mgap
  have a₀ : 0≤a := by dsimp [a]; positivity
  have combined : D k b (j+(L+L+H))≤exp (-s)*D k b j := calc
    _ ≤ a*(c*(a*D k b j)) := upper.trans (mul_le_mul_of_nonneg_left
      (bad.trans (mul_le_mul_of_nonneg_left lower hc)) a₀)
    _ = (a^2*c)*D k b j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right margin (D_pos hk hb j).le
  have last := log_le_log (D_pos hk hb _) combined
  rw [log_mul (exp_ne_zero _) (D_pos hk hb j).ne',log_exp] at last
  linarith

end Erdos142ScaleBlocks
