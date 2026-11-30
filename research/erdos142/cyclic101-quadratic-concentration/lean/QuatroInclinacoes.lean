import OrbitaDosQuinze

/-! Four slope representatives for the affine fourth powers. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
private def axes : Array (ℕ×ℕ) := #[(1,0),(1,0),(2,0),(2,17),(4,0),(1,6),(4,17),(2,2),(8,0),(4,9),(2,6),(2,3),(8,17),(4,16),(4,2),(2,23),(1,1),(4,7),(8,9),(1,24),(4,6),(4,19),(4,3),(4,21),(1,18),(1,12),(8,16),(8,1),(8,2),(8,22),(4,23),(1,21),(2,1),(4,20),(8,7),(2,8),(1,10),(1,14),(2,24),(8,8),(8,6),(2,11),(8,19),(4,10),(8,3),(4,15),(8,21),(4,14),(2,18),(4,4),(2,12),(8,24),(1,17),(8,5),(1,2),(2,9),(1,3),(2,16),(1,23),(2,7),(8,23),(2,19),(2,21),(8,11),(4,1),(4,22),(8,20),(2,20),(1,8),(8,13),(4,8),(1,11),(2,10),(2,15),(2,14),(2,4),(4,24),(4,5),(1,9),(1,16),(1,7),(1,19),(4,11),(2,22),(1,20),(4,13),(8,10),(1,15),(1,4),(2,5),(8,15),(8,18),(1,22),(2,13),(8,14),(1,5),(4,18),(1,13),(8,4),(8,12),(4,12)]
private def slopeCoordinates (u : K) := axes[u.val]?.getD (1,0)
private theorem representation : ∀ u : K,u≠0 →
    u=((slopeCoordinates u).1:K)*(16:K)^(slopeCoordinates u).2 ∧
    ((slopeCoordinates u).1=1 ∨ (slopeCoordinates u).1=2 ∨ (slopeCoordinates u).1=4 ∨ (slopeCoordinates u).1=8) := by decide +kernel
private theorem composed (S : Finset K) (a b : K) : dilate (a*b) S=dilate a (dilate b S) := by
  simp [dilate,image_image,Function.comp_def,mul_assoc]
private theorem period (h : ℕ) : dilate ((16:K)^h) quarter=quarter := by
  induction h with
  | zero => simp [dilate]
  | succ h ih =>
    rw [pow_succ,composed,show dilate 16 quarter=quarter by decide +kernel,ih]

theorem quartic_cosets (u : K) (nz : u≠0) :
    dilate u quarter=dilate 1 quarter ∨ dilate u quarter=dilate 2 quarter ∨
    dilate u quarter=dilate 4 quarter ∨ dilate u quarter=dilate 8 quarter := by
  obtain ⟨rep,cases_⟩:=representation u nz
  have id : dilate u quarter=dilate ((slopeCoordinates u).1:K) quarter := by
    conv_lhs => rw [rep]
    rw [composed,period]
  rcases cases_ with h|h|h|h <;> rw [h] at id
  · exact Or.inl id
  · exact Or.inr (Or.inl id)
  · exact Or.inr (Or.inr (Or.inl id))
  · exact Or.inr (Or.inr (Or.inr id))
#print axioms quartic_cosets
end Erdos142QuarterAtlas
