import RepresentanteAfimDeMaiorIntersecao
import FamiliaFechada101

/-! Classifying just the physical canonical 31-sets implies both the global
31-point bound and completeness of the sixteen known affine classes. -/
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142ClassOrbits Erdos142ClosedFamily
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

theorem rotation_cut {B : Finset G} (best : Canonical B) (h : Fin 25) :
    quarterWord B ≤ rotate25 (quarterWord B) h.val := by
  let r : Fin 25:=⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
  have nz : (16:G)^r.val≠0 := pow_ne_zero _ (by decide)
  let C:=pull B ((16:G)^r.val) 0 nz
  have stable : ∀ j : Fin 25,dilate ((16:G)^j.val) half=half ∧
      dilate ((16:G)^j.val) quarter=quarter := by decide +kernel
  have same : score C=score B := by
    simp only [C,score,qCount,hCount,overlap_dilate,(stable r).1,(stable r).2]
  have label : quarterWord C=rotate25 (quarterWord B) h.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<25
    · rw [rotated_bit (word_bounded B) h.isLt hi,Bool.eq_iff_iff,word_bit,word_bit]
      have loc : (i+25-h.val)%25=(i+r.val)%25 := by dsimp [r];omega
      rw [loc,mem_pull,add_zero,←rotation_facts.2.1 r ⟨i,hi⟩]
      simp [hi,Nat.mod_lt _ (by decide : 0<25)]
    · have high : 2^25≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bounded C).trans_le high),
        Nat.testBit_lt_two_pow ((rotation_bounded (word_bounded B) _).trans_le high)]
  rw [←label]
  exact (best C (pull_in_orbit B _ _ nz)).2.1 same

def NormalClassification : Prop := ∀ B : Finset G, B.card=31 → Free B → Canonical B →
  18≤qCount B → 9≤hCount B → qCount B≤2*hCount B →
  (∀ h : Fin 25,quarterWord B≤rotate25 (quarterWord B) h.val) → B∈family univ

theorem transport_family {A B : Finset G} {I : Finset (Fin 16)}
    (member : A∈family I) (transform : B∈orbitOf A) : B∈family I := by
  obtain ⟨i,hi,u,v,nu,rfl⟩:=mem_family.mp member
  obtain ⟨s,t,ns,rfl⟩:=in_orbit.mp transform
  exact mem_family.mpr ⟨i,hi,s*u,s*v+t,mul_ne_zero ns nu,(moved_comp _ _ _ _ _).symm⟩

theorem normal_iff_complete : NormalClassification ↔
    ∀ A : Finset G, A.card=31 → Free A → A∈family univ := by
  constructor
  · intro classify A sz safe
    obtain ⟨B,⟨member,best⟩,_⟩:=unique_normal A
    obtain ⟨u,v,nz,eq⟩:=in_orbit.mp member
    have bs : B.card=31 := eq ▸ (moved_size A u v nz).trans sz
    have bf : Free B := eq ▸ moved_free safe u v nz
    obtain ⟨q,h⟩:=size31_counts best bs
    exact transport_family (classify B bs bf best q h (denser_quarter best) (rotation_cut best))
      (orbit_symm member)
  · intro classify B sz safe _ _ _ _ _
    exact classify B sz safe

theorem large_sets_of_normal_classification (classify : NormalClassification) {A : Finset G}
    (safe : Free A) (large : 31≤A.card) : A.card=31 ∧ A∈family univ := by
  have all31:=normal_iff_complete.mp classify
  have exactCount:=le_antisymm (upper_of_classification all31 safe) large
  exact ⟨exactCount,all31 A exactCount safe⟩

#print axioms rotation_cut
#print axioms normal_iff_complete
#print axioms large_sets_of_normal_classification
end Erdos142AffineNormal
