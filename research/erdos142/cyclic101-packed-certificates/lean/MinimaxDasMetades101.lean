import VariosCentrosQuadraticos101

/-! Nineteen is the exact best universal half-template bound based on
cardinality alone. A 32-site witness attains it at 36 centers. -/
namespace Erdos142Centers
open Finset Erdos142DenseHalves Erdos142Reduction
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

def symmetricSet : Finset K :=
  {1,10,13,16,17,23,25,27,28,29,32,33,42,45,46,48,53,55,56,59,68,69,72,73,74,76,78,84,85,88,91,100}

private theorem size : symmetricSet.card=32 := by decide +kernel
private theorem digit : ∀x : K,indicator half x=
    if (0x1391b7f0d30552a832c3fb6272:ℕ).testBit x.val then (1:ℤ) else 0 := by decide +kernel
private def count (t : K) : ℤ := ∑a∈symmetricSet,
  if (0x1391b7f0d30552a832c3fb6272:ℕ).testBit (t-a).val then 1 else 0
private def cached (t : K) := (#[
  16,16,19,19,19,17,16,16,19,17,16,17,18,19,17,18,17,19,18,18,19,19,18,19,17,19,
  18,18,19,19,19,16,19,18,18,18,18,18,17,17,19,16,17,18,18,19,19,18,19,18,17,17,
  18,19,18,19,19,18,18,17,16,19,17,17,18,18,18,18,18,19,16,19,19,19,18,18,19,17,
  19,18,19,19,18,18,19,17,18,17,19,18,17,16,17,19,16,16,17,19,19,19,16] : Array ℤ)[t.val]?.getD 0
private theorem table : ∀t : K,max (count t) (32-indicator symmetricSet t-count t)=cached t := by
  decide +kernel
private theorem reading (t : K) : peak symmetricSet t=cached t := by
  have pos : positive symmetricSet t=count t:=by simp only [positive,count,digit]
  have sz:=sizes symmetricSet t
  rw [size,pos] at sz
  have neg : negative symmetricSet t=32-indicator symmetricSet t-count t:=by omega
  simpa only [peak,pos,neg] using table t
private def knownCenters := (univ : Finset K).filter fun t => 19≤cached t
private theorem locations : dense symmetricSet=knownCenters := by
  ext t
  simp [dense,knownCenters,reading]

theorem example_check : symmetricSet.card=32 ∧ (∀ t,peak symmetricSet t≤19) ∧
    (dense symmetricSet).card=36 ∧ (dense symmetricSet∩symmetricSet).card=20 := by
  simp only [locations,reading]
  exact ⟨size,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem example_contains_progression : ¬Free symmetricSet := by
  intro safe
  exact safe 1 58 (by decide) (by decide +kernel)

theorem minimum_of_caps : IsLeast
    {k : ℤ | ∃ A : Finset K,A.card=32 ∧ ∀t,peak A t≤k} 19 := by
  refine ⟨⟨symmetricSet,example_check.1,example_check.2.1⟩,?_⟩
  rintro k ⟨A,hsize,cap⟩
  by_contra! small
  have ht (t : K) : peak A t≤18:=by have :=cap t;omega
  have impossible:=many_centers A hsize 18 ht
  norm_num at impossible

#print axioms minimum_of_caps
#print axioms example_contains_progression
end Erdos142Centers
