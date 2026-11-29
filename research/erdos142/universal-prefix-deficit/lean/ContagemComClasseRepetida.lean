import RigidezDeUmPrefixoGuloso

/-! Count forced omissions together with disjoint progression classes outside them. -/
namespace Erdos142MissingResidues
open Finset Erdos142Seven Erdos142TernaryAssembly
set_option maxHeartbeats 1600000

def residue (q x : ℕ) := (x-1)%q

theorem count_with_forced {k H q : ℕ} (hk : 1<k) (hq : 0<q) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    {M B : Finset ℕ} (fits : M⊆Icc 1 H) (forced : ∀ x∈M,x∉A)
    (rays : ∀ b∈B,b<q ∧ b+1+(k-1)*q≤H) (other : ∀ b∈B,∀ x∈M,residue q x≠b) :
    count A H+M.card+B.card≤H := by
  classical
  let full := Icc 1 H
  let left := full \ prefixSet A H
  have seen : prefixSet A H⊆full := fun _ h => mem_Icc.mpr (in_prefix.mp h).1
  have part := card_sdiff_add_card_eq_card seen
  have total : left.card+count A H=H := by simpa [left,full,count] using part
  have sub : M⊆left := fun x hx => mem_sdiff.mpr ⟨fits hx,fun h => forced x hx (in_prefix.mp h).2⟩
  have distinct := card_sdiff_add_card_eq_card sub
  have all : B⊆(left\M).image (residue q) := by
    intro b hb
    obtain ⟨bq,room⟩ := rays b hb
    have hit := (free_iff hk _).mp free (b+1) q hq
    push Not at hit
    obtain ⟨i,ik,absent⟩ := hit
    let x := b+1+i*q
    have eq : residue q x=b := by
      unfold residue x
      rw [show b+1+i*q-1=b+i*q by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bq]
    have le := Nat.mul_le_mul_right q (show i≤k-1 by omega)
    have incl : x∈left := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩,
      fun h => absent (in_prefix.mp h).2⟩
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨incl,fun h => other b hb x h eq⟩,eq⟩
  have cost := (card_le_card all).trans card_image_le
  omega

#print axioms count_with_forced
end Erdos142MissingResidues
