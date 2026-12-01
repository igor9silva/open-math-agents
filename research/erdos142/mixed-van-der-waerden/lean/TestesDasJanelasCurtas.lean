import PlanuraDosTracosCurtos

/-! Small, independently kernel-reduced trace and divisor tests for
the exceptional prime rows below 41. -/
namespace Erdos142DomainProof
open Finset Erdos142PrimeRigidity
set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem flat13 : flatGate 13 8=true := by decide +kernel
theorem flat17 : flatGate 17 8=true := by decide +kernel
theorem flat19 : flatGate 19 8=true := by decide +kernel
theorem flat23 : flatGate 23 8=true := by decide +kernel
theorem flat29 : flatGate 29 9=true := by decide +kernel
theorem flat31 : flatGate 31 9=true := by decide +kernel
theorem flat37 : flatGate 37 10=true := by decide +kernel

private theorem check8 : searchCover 23 2 [1,2,3,4,5,6,7,8]=false := by decide +kernel

theorem no_two_8 {p : ℕ} (hp : p ≤ 23) : ¬StepCover p 8 2 := by
  apply cover_test hp _ check8
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem check9 : searchCover 31 2 [1,2,3,4,5,6,7,8,9]=false := by decide +kernel

theorem no_two_9 {p : ℕ} (hp : p ≤ 31) : ¬StepCover p 9 2 := by
  apply cover_test hp _ check9
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem check10 : searchCover 37 2 [1,2,3,4,5,6,7,8,9,10]=false := by decide +kernel

theorem no_two_10 {p : ℕ} (hp : p ≤ 37) : ¬StepCover p 10 2 := by
  apply cover_test hp _ check10
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

#print axioms flat37
#print axioms no_two_10
end Erdos142DomainProof
