import CertificadosDePassos

/-! Upper limits for a constant singleton band in the finite cases. -/
namespace Erdos142PrimeRigidity
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem eleven : searchCover 17 3 [1,2,3,4,5,6,7,8,9,10,11]=false := by decide +kernel
private theorem twelve : searchCover 23 3 [1,2,3,4,5,6,7,8,9,10,11,12]=false := by decide +kernel

theorem no_eleven_cover {p : ℕ} (hp : p ≤ 17) : ¬StepCover p 11 3 := by
  apply cover_test hp _ eleven
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem no_twelve_cover {p : ℕ} (hp : p ≤ 23) : ¬StepCover p 12 3 := by
  apply cover_test hp _ twelve
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

#print axioms no_eleven_cover
#print axioms no_twelve_cover
end Erdos142PrimeRigidity
