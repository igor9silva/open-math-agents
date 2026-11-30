import PalavraDasSextas3259
import ParesDeOrbitas3259
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Two colours of the sixth powers (including zero) attain the invariant bound.
The bit mask is certified by closure under a primitive root and a normalized
progression check, independently of the upper-bound obstruction table. -/
namespace Erdos142OrbitPairs
open Finset Polynomial ThreeColourException ThreeColourException.FieldProgression
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private instance : Fact (Nat.Prime 3259) := ⟨by decide +kernel⟩

private theorem primitive : IsPrimitiveRoot (729:F) 543 := by
  have order : orderOf (729:F)=543 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
    intro p prime divides
    have ds : p∣3 ∨ p∣181 := prime.dvd_mul.mp (show p∣3*181 from divides)
    rcases ds with d | d
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp d
      decide +kernel
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 181)).mp d
      decide +kernel
  exact order ▸ IsPrimitiveRoot.orderOf (729:F)

noncomputable def sixthBase : Finset F := insert 0 (nthRootsFinset 543 (1:F))
private theorem base_mem {z:F} : z∈sixthBase ↔ z=0 ∨ z^543=1 := by
  rw [sixthBase,mem_insert,mem_nthRootsFinset (by decide : 0<543)]

theorem base_card : sixthBase.card=544 := by
  have zero : (0:F)∉nthRootsFinset 543 (1:F) := by
    rw [mem_nthRootsFinset (by decide : 0<543)];norm_num
  rw [sixthBase,card_insert_of_notMem zero,primitive.card_nthRootsFinset]

private def included (z:F) := sixthMask.testBit z.val
private def closed (n:ℕ) := decide (included (n:F)=true → included (729*(n:F))=true)
private def noLine (n:ℕ) := let q:F:=(n:F);decide (q≠0 →
  ¬(included (1+q)=true ∧ included (1+2*q)=true ∧ included (1+3*q)=true))

private theorem mask_check : (List.range 3259).all closed=true ∧ (List.range 3259).all noLine=true :=
  by decide +kernel

private theorem inside {z:F} (hit : z∈sixthBase) : included z=true := by
  rcases base_mem.mp hit with rfl | h
  · decide +kernel
  have powers (i : ℕ) : included ((729:F)^i)=true := by
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      let a:F:=(729:F)^i
      have step := of_decide_eq_true (List.all_eq_true.mp mask_check.1 a.val (List.mem_range.mpr (ZMod.val_lt a)))
      rw [ZMod.natCast_zmod_val] at step
      simpa only [pow_succ'] using step ih
  obtain ⟨i,_,rfl⟩ := primitive.eq_pow_of_pow_eq_one h
  exact powers i

theorem base_free : LowFree (sixthBase : Set F) := by
  intro a q nz m₀ m₁ m₂ m₃
  by_cases origin : a=0
  · subst a
    simp only [zero_add] at m₁ m₂
    have q1 := (base_mem.mp m₁).resolve_left nz
    have q2 := (base_mem.mp m₂).resolve_left (mul_ne_zero (by decide : (2:F)≠0) nz)
    rw [mul_pow,q1,mul_one] at q2
    exact (by decide +kernel : (2:F)^543≠1) q2
  have unit := (base_mem.mp m₀).resolve_left origin
  have member {z:F} (h : z∈sixthBase) : included (z/a)=true := by
    apply inside;apply base_mem.mpr
    rcases base_mem.mp h with rfl | power
    · exact Or.inl (zero_div _)
    · exact Or.inr (by rw [div_pow,power,unit,div_one])
  let step:=q/a
  have check := of_decide_eq_true (List.all_eq_true.mp mask_check.2 step.val (List.mem_range.mpr (ZMod.val_lt step)))
  rw [ZMod.natCast_zmod_val] at check
  apply check (div_ne_zero nz origin)
  exact ⟨by simpa only [step,add_div,div_self origin] using member m₁,
    by simpa only [step,add_div,div_self origin,mul_div_assoc] using member m₂,
    by simpa only [step,add_div,div_self origin,mul_div_assoc] using member m₃⟩

noncomputable def twoLayers := sixthBase ×ˢ ({0,1}:Finset C)

theorem twoLayers_size : twoLayers.card=1088 := by
  rw [twoLayers,card_product,base_card,show ({0,1}:Finset C).card=2 by decide]

theorem twoLayers_invariant : Invariant (fun z c=>(z,c)∈twoLayers) := by
  intro c x y hx same
  obtain ⟨low,high⟩ := mem_product.mp hx
  apply mem_product.mpr
  refine ⟨base_mem.mpr ?_,high⟩
  rcases base_mem.mp low with rfl | h
  · left
    by_contra ny
    exact (pow_ne_zero 181 ny) (by simpa using same)
  · right
    change (y^(181*3))=1
    rw [pow_mul,same,←pow_mul]
    exact h

private theorem twoColours : ∀ c t : C, t≠0 →
    ¬(c∈({0,1}:Finset C) ∧ c+t∈({0,1}:Finset C) ∧ c+2*t∈({0,1}:Finset C)) :=
  by decide +kernel

theorem twoLayers_free : LiftFree (fun z c=>(z,c)∈twoLayers) := by
  rintro a q c t live ⟨h₀,h₁,h₂,h₃⟩
  rcases live with nq | nt
  · exact base_free a q nq (mem_product.mp h₀).1 (mem_product.mp h₁).1
      (mem_product.mp h₂).1 (mem_product.mp h₃).1
  · exact twoColours c t nt ⟨(mem_product.mp h₀).2,(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩

#print axioms base_free
#print axioms twoLayers_size
#print axioms twoLayers_invariant
#print axioms twoLayers_free
end Erdos142OrbitPairs
