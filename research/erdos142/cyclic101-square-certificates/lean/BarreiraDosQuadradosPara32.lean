import ClassificaVinteEDoisQuadrados

/-! A free set of at least 32 points has a two-sided restriction on its
intersection with both classes of the Paley partition, in every affine
coordinate system. The finite forest hypothesis is that of exact_slice. -/
namespace Erdos142SquareOrbits
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142Streaming
open Erdos142TwentyTwoSquares Erdos142QuarticRigidity Erdos142QuarterAtlas
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0

private theorem cap {acc : Ledger 30 21} (checked : covers acc otherRequired=true)
    {A : Finset G} (safe : Free A) (large : 32≤A.card) : (half∩A).card≤21 := by
  by_contra! many
  have mem:=(exact_slice acc checked A).mp ⟨safe,by omega,many⟩
  have card:=(candidate_facts mem).2.1
  omega

private def other : Finset G := moved half 2 0
private theorem partition : ∀ x : G, x∈half ∨ x∈other ∨ x=0 := by decide +kernel
private theorem scale_other : moved other (2:G)⁻¹ 0=half :=
  by rw [other,moved_comp,inv_mul_cancel₀ (by decide : (2:G)≠0)]; simp [moved_at_identity]

theorem affine_range_for_32 {acc : Ledger 30 21} (checked : covers acc otherRequired=true)
    {A : Finset G} (safe : Free A) (large : 32≤A.card) (u v : G) (nz : u≠0) :
    let B:=moved A u v
    (half∩B).card≤21 ∧ A.card≤(half∩B).card+21+(if (0:G)∈B then 1 else 0) := by
  let B:=moved A u v
  change (half∩B).card≤21 ∧ A.card≤(half∩B).card+21+(if (0:G)∈B then 1 else 0)
  have sB : Free B:=moved_free safe u v nz
  have nB : B.card=A.card:=moved_size A u v nz
  have bcap:=cap checked sB (show 32≤B.card by omega)
  have ni : (2:G)⁻¹≠0:=inv_ne_zero (by decide)
  have ssize:=moved_size B (2:G)⁻¹ 0 ni
  have tcap:=cap checked (moved_free sB _ 0 ni) (show 32≤(moved B (2:G)⁻¹ 0).card by omega)
  have movedEq:=moved_inter other B (2:G)⁻¹ 0 ni
  rw [scale_other] at movedEq
  have subset : B ⊆ (half∩B)∪(other∩B)∪(({0} : Finset G)∩B) := by
    intro x hx
    rcases partition x with h|h|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h,hx⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h,hx⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton_self _,hx⟩)
  have z : (({0} : Finset G)∩B).card=(if (0:G)∈B then 1 else 0) := by
    by_cases m : (0:G)∈B
    · simp [singleton_inter_of_mem m,m]
    · simp [singleton_inter_of_notMem m,m]
  have c0:=card_le_card subset
  have c1:=card_union_le ((half∩B)∪(other∩B)) (({0} : Finset G)∩B)
  have c2:=card_union_le (half∩B) (other∩B)
  exact ⟨bcap,by omega⟩

#print axioms affine_range_for_32
end Erdos142SquareOrbits
