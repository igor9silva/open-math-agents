import ExcessoNasJanelas

namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2000000

/-- If the shift is far from both ends, produce J+1 distinct collisions
between the two constant portions of the row block. -/
theorem arc_pairs {d L e α J : ℕ} (isLeft : e+J < L) (isRight : e+J < d-L)
    (ht : e+J < α) (back : e+J < d-α) :
    ∃ z,∀ i,i ≤ J → z+i < L ∧ z+i < α ∧ L+e ≤ d+(z+i)-α ∧ d+(z+i)-α < d ∧
      (d+(z+i)-α)+α=d+(z+i) := by
  refine ⟨L+e+α-d,?_⟩
  intro i hi
  omega

theorem short_shift {p N R start d L e α J b g : ℕ} {H : Finset ℕ}
    (pp : 0 < p) (dp : 0 < d) (ad : start+d ≤ R)
    (Nroom : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+J)
    (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p)
    (isLeft : e+J < L) (isRight : e+J < d-L) (αd : α < d)
    (relation : α*p+b ≡ g [MOD d])
    (left : ∀ r,r < L → (start+r)*p+b∈H)
    (right : ∀ t,L+e ≤ t → t < d → (start+t)*p+g∈H) :
    α ≤ e+J ∨ d-α ≤ e+J := by
  classical
  by_contra! far
  obtain ⟨z,choose⟩ := arc_pairs isLeft isRight far.1 far.2
  let a (i : ℕ) := z+i
  let v (i : ℕ) := d+a i-α
  let sl (i : ℕ) := (start+a i)*p+b
  let sr (i : ℕ) := (start+v i)*p+g
  let S := (range (J+1)).image sr
  let W := window p start d H
  have arL (i : ℕ) : row p (sl i)=start+a i := by
    apply (row_iff pp (by dsimp [sl]; omega)).mpr
    dsimp only [sl]; rw [Nat.succ_mul]; omega
  have arR (i : ℕ) : row p (sr i)=start+v i := by
    apply (row_iff pp (by dsimp [sr]; omega)).mpr
    dsimp only [sr]; rw [Nat.succ_mul]; omega
  have pay {i : ℕ} (hi : i∈range (J+1)) : sr i∈W := by
    obtain ⟨_,_,rl,ru,_⟩ := choose i (by have := mem_range.mp hi; omega)
    have ys := right _ rl ru
    apply (window_iff pp (show 1 ≤ sr i by dsimp [sr]; omega)).mpr
    rw [arR]; exact ⟨ys,by omega,by dsimp [v,a]; omega⟩
  have inj : Set.InjOn sr (range (J+1):Set ℕ) := by
    intro i hi j hj eq
    have rowEq := congrArg (row p) eq
    rw [arR,arR] at rowEq
    have c₁ := (choose i (by have := mem_range.mp hi; omega)).2.2.2.2
    have c₂ := (choose j (by have := mem_range.mp hj; omega)).2.2.2.2
    dsimp [v,a] at rowEq
    omega
  have sub : S ⊆ W := by intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact pay hi
  have duplicate : ∀ x∈S,∃ y∈W \ S,y%d=x%d := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨lh,_,rh,ru,mix⟩ := choose i (by have := mem_range.mp hi; omega)
    have membership : sl i∈W := by
      apply (window_iff pp (show 1 ≤ sl i by dsimp [sl]; omega)).mpr
      rw [arL]; exact ⟨left _ lh,by omega,by dsimp [a]; omega⟩
    have no : sl i∉S := by
      intro inside
      obtain ⟨j,hj,eq⟩ := mem_image.mp inside
      have rowEq := congrArg (row p) eq
      rw [arR,arL] at rowEq
      have rj := (choose j (by have := mem_range.mp hj; omega)).2.2.1
      change L+e ≤ v j at rj
      change a i < L at lh
      omega
    refine ⟨sl i,mem_sdiff.mpr ⟨membership,no⟩,?_⟩
    have moved := relation.add_left ((start+v i)*p)
    have equal : (start+v i)*p+(α*p+b) = d*p+sl i := by
      change v i+α=d+a i at mix
      have sum := congrArg (·*p) mix
      simp only [Nat.add_mul] at sum
      dsimp [sl]; rw [Nat.add_mul,Nat.add_mul]; omega
    rw [equal] at moved
    change (d*p+sl i)%d=(sr i)%d at moved
    simpa [Nat.add_mod] using moved
  have lower := duplicate_cost pp dp ((Nat.mul_le_mul_right p ad).trans Nroom) hit sub duplicate
  have cap := window_budget pp Nroom ad hit budget
  have size : S.card=J+1 := by dsimp only [S]; rw [card_image_of_injOn inj,card_range]
  omega

#print axioms short_shift
end Erdos142PrimeRigidity
