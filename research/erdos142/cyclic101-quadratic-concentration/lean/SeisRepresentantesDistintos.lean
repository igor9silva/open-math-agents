import CatalogoDoQuarto
import ExemplosEmPalavras101
namespace Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareExamples Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 50000

private theorem good0 : (core 1829327).card=15 ∧ Free (core 1829327) := by
  have same : core 1829327=decoded 158634644243347555334146293794 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

private theorem good1 : (core 3353535).card=15 ∧ Free (core 3353535) := by
  have same : core 3353535=decoded 198401352385206070928933453826 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

private theorem good2 : (core 3930521).card=15 ∧ Free (core 3930521) := by
  have same : core 3930521=decoded 158944129253150886006542565378 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

private theorem good3 : (core 5603123).card=15 ∧ Free (core 5603123) := by
  have same : core 5603123=decoded 203351903616433402011241742338 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

private theorem good4 : (core 5733171).card=15 ∧ Free (core 5733171) := by
  have same : core 5733171=decoded 203351903616437905542149636098 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

private theorem good5 : (core 6711159).card=15 ∧ Free (core 6711159) := by
  have same : core 6711159=decoded 203331953979249037195287265314 := by decide +kernel
  rw [same]
  exact ⟨by decide +kernel,decode_free (by decide +kernel)⟩

theorem all_six_real (m : ℕ) (hm : m∈masks15) : (core m).card=15 ∧ Free (core m) := by
  simp only [masks15,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5

theorem all_rotations_distinct : (orbitWords masks15).length=150 ∧ (orbitWords masks15).Nodup := by decide +kernel

#print axioms all_six_real
#print axioms all_rotations_distinct
end Erdos142QuarterAtlas
