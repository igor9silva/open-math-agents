import MetadeDensaModulo101

/-! A 31-point set meeting 8H only at 66 and a 30-point set disjoint from 8H. -/
namespace Erdos142EmptyQuartic
open Finset Erdos142DenseHalves Erdos142Reduction
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def word : ℕ := 0x100299d0c701040062c08a4ac5
private def choice (x : K) : Bool := word.testBit x.val
def full : Finset K := univ.filter (fun x=>choice x=true)
def avoiding := full.erase 66

private theorem clean : ∀ a d : K, d≠0 →
    ¬(choice a=true ∧ choice (a+d)=true ∧ choice (a+2*d)=true ∧ choice (a+3*d)=true) := by
  decide +kernel

theorem full_free : Free full := by
  simpa only [Free,full,mem_filter,mem_univ,true_and] using clean

theorem full_shape : full.card=31 ∧ full∩dilate 8 quarter={66} := by decide +kernel

theorem witness : avoiding.card=30 ∧ Free avoiding ∧ Disjoint avoiding (dilate 8 quarter) := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  rintro a d nz ⟨m₀,m₁,m₂,m₃⟩
  exact full_free a d nz ⟨(mem_erase.mp m₀).2,(mem_erase.mp m₁).2,
    (mem_erase.mp m₂).2,(mem_erase.mp m₃).2⟩

#print axioms full_shape
#print axioms full_free
#print axioms witness
end Erdos142EmptyQuartic
