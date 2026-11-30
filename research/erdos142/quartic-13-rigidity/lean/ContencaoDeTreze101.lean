import MaximoQuatorzeEmCentoEUm

namespace Erdos142QuarticRigidity
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction

private theorem word_depends_on_intersection {A B : Finset G}
    (same : quarter∩A=quarter∩B) : quarterWord A=quarterWord B := by
  have coords : ∀ i : Fin 25,point i.val∈quarter := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,word_bit,word_bit]
  constructor
  · rintro ⟨hi,ha⟩
    exact ⟨hi,(mem_inter.mp (same ▸ mem_inter.mpr ⟨coords ⟨i,hi⟩,ha⟩)).2⟩
  · rintro ⟨hi,hb⟩
    exact ⟨hi,(mem_inter.mp (same.symm ▸ mem_inter.mpr ⟨coords ⟨i,hi⟩,hb⟩)).2⟩

theorem word_of_containment {w : ℕ} (correct : quarterWord (core w)=w)
    (inQuarter : core w⊆quarter) (thirteen : (core w).card=13)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) (sub : core w⊆A) :
    quarterWord A=w := by
  have cap : (quarter∩A).card≤13 := by
    by_contra! h
    have := Erdos142PackedCatalog.dense_fourteen A safe (by omega)
    omega
  have eq : core w=quarter∩A :=
    Finset.eq_of_subset_of_card_le (fun _ h => mem_inter.mpr ⟨inQuarter h,sub h⟩) (by omega)
  apply (word_depends_on_intersection (B:=core w) _).trans correct
  rw [←eq,inter_eq_right.mpr inQuarter]

#print axioms word_of_containment
end Erdos142QuarticRigidity
