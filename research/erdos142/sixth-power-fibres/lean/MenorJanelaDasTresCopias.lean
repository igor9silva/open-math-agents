import EscolhasDasTresCopias
import ProdutoDasSextasPotencias

namespace ThreeLayerChoices
open Finset Erdos142CyclicWords Erdos142Periodic Erdos142Transfer
set_option maxRecDepth 500000
set_option maxHeartbeats 0

/-- Fix the first two quotient digits above every low residue. -/
def firstTwo : Choice := fun _ => ⟨{0,1},by decide⟩

private theorem copied_bits : ∀ x : Fin 3206, SextasPotencias3259.word.testBit x.val=true →
    ProdutoDasSextasPotencias.word.testBit x.val=true ∧
    ProdutoDasSextasPotencias.word.testBit (x.val+3259)=true := by decide +kernel

theorem concrete : pack firstTwo = ProdutoDasSextasPotencias.S := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨r,_,mem⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    obtain ⟨hr,bit⟩ := mem_filter.mp r.property
    have small := mem_range.mp hr
    have both := copied_bits ⟨r.val,small⟩ bit
    rcases (show i=0 ∨ i=1 by simpa [firstTwo] using hi) with h|h
    · subst i
      exact mem_filter.mpr ⟨mem_range.mpr (by change r.val+3259*0<6465; omega),
        by simpa [code] using both.1⟩
    · subst i
      exact mem_filter.mpr ⟨mem_range.mpr (by change r.val+3259*1<6465; omega),
        by simpa [code] using both.2⟩
  · rw [ProdutoDasSextasPotencias.size,size]

private theorem last_digit : 3205 ∈ SextasPotencias3259.S := by decide +kernel

/-- For this oriented support, 6465 is the exact least initial interval
length for a full-cardinality lift. -/
theorem minimum_initial_width (W : ℕ) :
    (∃ U∈family, U ⊆ range W) ↔ 6465≤W := by
  constructor
  · rintro ⟨U,member,fit⟩
    obtain ⟨c,_,rfl⟩ := mem_image.mp member
    let r : Low := ⟨3205,last_digit⟩
    by_contra! small
    have onlyZero : (c r).val ⊆ {0} := by
      intro i hi
      have inCell : code r i ∈ cell c r := mem_image.mpr ⟨i,hi,rfl⟩
      have inPack : code r i ∈ pack c :=
        mem_biUnion.mpr ⟨r,Finset.mem_attach _ _,inCell⟩
      have bound := mem_range.mp (fit inPack)
      change 3205+3259*i.val<W at bound
      apply mem_singleton.mpr
      exact Fin.ext (by change i.val=0; omega)
    have le := card_le_card onlyZero
    rw [(c r).property,card_singleton] at le
    omega
  · intro enough
    refine ⟨pack firstTwo,mem_image.mpr ⟨firstTwo,mem_univ _,rfl⟩,?_⟩
    rw [concrete]
    exact (filter_subset _ _).trans (range_mono enough)

#print axioms concrete
#print axioms minimum_initial_width
end ThreeLayerChoices
