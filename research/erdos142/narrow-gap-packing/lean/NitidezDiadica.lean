import FatorTresInfinito
import CrescimentoDasPotencias

/-! The factor three is sharp for the dyadic witness at each fixed k ≥ 4. -/
namespace Erdos142DyadicAssembly
open Real Erdos142Seven
set_option maxHeartbeats 2400000

theorem near_three {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (cz : 0 ≤ c) (ct : c < 3) (J : ℕ) :
    ∃ j ≥ J,c*(baseCount k j:ℝ) < (r k (3*2^j):ℝ) := by
  by_contra! cap
  let b := 2-(3-c)/8
  have half : (3:ℝ)/2 ≤ b := by dsimp [b]; linarith
  have bt : b < 2 := by dsimp [b]; linarith
  have bp : 1 ≤ b := by linarith
  have cost : c ≤ (b-1)*(b^2-1) := by
    have sq : b^2 ≤ 4 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ 2-b) (by linarith : 0 ≤ 2+b)]
    have factor : b^2+b+1 ≤ 7 := by linarith
    have short := mul_le_mul_of_nonneg_left factor (show 0 ≤ 2-b by linarith)
    have id : c=3-8*(2-b) := by dsimp [b]; ring
    nlinarith only [short,bt,id]
  let u (j : ℕ) : ℝ := r k (2^j)
  let B (j : ℕ) : ℝ := baseCount k j
  have up j : 0 ≤ u j := Nat.cast_nonneg _
  have bpos j : 0 ≤ B j := Nat.cast_nonneg _
  have bstep (j : ℕ) : B (j+1)=B j+u j := by simp [B,baseCount,u]
  have step j (hj : J ≤ j) : u (j+2) ≤ u j+c*B j := by
    have h := ProgressionProduct.maxCard_add_le k (3*2^j) (2^j)
    rw [show 3*2^j+2^j=2^(j+2) by rw [pow_add]; ring] at h
    have h' : u (j+2) ≤ (r k (3*2^j):ℝ)+u j := by dsimp [u]; exact_mod_cast h
    have h'' := cap j hj
    change (r k (3*2^j):ℝ) ≤ c*B j at h''
    linarith
  let C := 2*(B J+u J+u (J+1)+1)
  have cp : 0 < C := by dsimp [C]; linarith only [bpos J,up J,up (J+1)]
  have Cb : C/2 ≤ C*(b-1) := by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr half)]
  have startB : B J ≤ C := by dsimp [C]; linarith only [bpos J,up J,up (J+1)]
  have startU : u J ≤ C/2 := by dsimp [C]; linarith only [bpos J,up (J+1)]
  have startV : u (J+1) ≤ C/2 := by dsimp [C]; linarith only [bpos J,up J]
  have poscoef : 0 ≤ C*(b-1) := mul_nonneg cp.le (sub_nonneg.mpr bp)
  have iterate (m : ℕ) : B (J+m) ≤ C*b^m ∧ u (J+m) ≤ C*(b-1)*b^m ∧
      u (J+m+1) ≤ C*(b-1)*b^(m+1) := by
    induction m with
    | zero =>
      simp only [Nat.add_zero,pow_zero,mul_one,Nat.zero_add,pow_one]
      exact ⟨startB,startU.trans Cb,startV.trans (Cb.trans (le_mul_of_one_le_right poscoef bp))⟩
    | succ m ih =>
      obtain ⟨hB,hU,hV⟩ := ih
      have powp : 0 ≤ b^m := pow_nonneg (by linarith) _
      have cg := mul_le_mul_of_nonneg_left hB cz
      have cst := mul_le_mul_of_nonneg_right cost (mul_nonneg cp.le powp)
      have recurStep := step (J+m) (by omega)
      refine ⟨?_,hV,?_⟩
      · change B ((J+m)+1) ≤ _
        rw [bstep,pow_succ]
        nlinarith only [hB,hU]
      · change u (J+m+2) ≤ C*(b-1)*b^(m+2)
        rw [pow_add]
        nlinarith only [recurStep,hU,cg,cst]
  apply Erdos142ScaleGrowth.no_smaller_base (a:=2) (by decide) (by omega : 3 ≤ k) (b:=b) (C:=C*(b-1))
    (by linarith) (by exact_mod_cast bt) (mul_pos cp (by linarith)) J
  intro j hj
  have h := (iterate (j-J)).2.1
  rw [Nat.add_sub_of_le hj] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bp (Nat.sub_le j J)) poscoef)

#print axioms near_three
end Erdos142DyadicAssembly
