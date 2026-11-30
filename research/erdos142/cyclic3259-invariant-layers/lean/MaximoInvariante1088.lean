import ParesConcretos3259
import LeisDasOrbitas3259
import TestemunhaInvariante1088

/-! Upper bound for every four-term-free subset of the three-layer product
whose nonzero fibres are unions of multiplicative order-181 orbits. -/
namespace Erdos142OrbitPairs
open ThreeColourException ThreeColourException.FieldProgression
set_option maxRecDepth 60000
set_option maxHeartbeats 1800000
private instance : Fact (Nat.Prime 3259) := ⟨by decide +kernel⟩

theorem invariant_upper (A : Finset (F×C)) (inv : Invariant (fun z c=>(z,c)∈A))
    (safe : LiftFree (fun z c=>(z,c)∈A)) : A.card≤1088 :=
  capacity_of_certificate concrete_pairs A inv safe

theorem invariant_maximum :
    IsGreatest {n : ℕ | ∃ A : Finset (F×C), Invariant (fun z c=>(z,c)∈A) ∧
      LiftFree (fun z c=>(z,c)∈A) ∧ A.card=n} 1088 := by
  refine ⟨⟨twoLayers,twoLayers_invariant,twoLayers_free,twoLayers_size⟩,?_⟩
  rintro n ⟨A,inv,safe,rfl⟩
  exact invariant_upper A inv safe

private theorem reaches : ∀ v t : C, t≠0 → ∀ c:C, c=v ∨ c=v+t ∨ c=v+2*t := by decide +kernel
private theorem colors : ∀ c:C, c=0 ∨ c=1 ∨ c=2 := by decide +kernel

/-- For these three exact layers, the obstruction criterion is necessary and sufficient. -/
theorem site_free_iff (i j : ℕ) (hi : i<18) (hj : j<18) : LiftFree (Site i j) ↔ Good i j := by
  constructor
  · intro safe
    have row := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp concrete_pairs i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
    rcases row with yes | bad
    · exact yes
    let w:=entry i j
    let c:C:=((w/3259/3259:ℕ):C)
    let a:F:=((w/3259%3259:ℕ):F)
    let d:F:=((w%3259:ℕ):F)
    exact False.elim (safe a d c 1 (Or.inr one_ne_zero) bad)
  · rintro ⟨left,right,distinct⟩ a q v t live ⟨m₀,m₁,m₂,m₃⟩
    by_cases vertical : q=0
    · subst q
      have nt := live.resolve_left (fun h=>h rfl)
      simp only [mul_zero,add_zero] at m₁ m₂
      have yes (c:C) : Site i j a c := by
        rcases reaches v t nt c with h | h | h <;> rw [h] <;> assumption
      have ti : a^181=label i := by simpa [Site,show (1:C)≠0 by decide] using yes 1
      have tj : a^181=label j := by simpa [Site,show (2:C)≠0 by decide,show (2:C)≠1 by decide] using yes 2
      exact distinct (ti.symm.trans tj)
    have low (x:F) (c:C) (mem : Site i j x c) : x∈sixthBase := by
      apply Finset.mem_insert.mpr
      apply Or.inr
      apply (Polynomial.mem_nthRootsFinset (by decide : 0<543) (1:F)).mpr
      rcases colors c with rfl | rfl | rfl
      · simpa [Site] using mem
      · have h : x^181=label i := by simpa [Site,show (1:C)≠0 by decide] using mem
        change x^(181*3)=1
        rw [pow_mul,h,left]
      · have h : x^181=label j := by simpa [Site,show (2:C)≠0 by decide,show (2:C)≠1 by decide] using mem
        change x^(181*3)=1
        rw [pow_mul,h,right]
    exact base_free a q vertical (low _ _ m₀) (low _ _ m₁) (low _ _ m₂) (low _ _ m₃)

theorem six_pairs : (((List.range 18).flatMap (fun i=>(List.range 18).map (fun j=>(i,j)))).filter
    (fun p=>decide (Good p.1 p.2))).length=6 := by decide +kernel

#print axioms invariant_upper
#print axioms invariant_maximum
#print axioms site_free_iff
#print axioms six_pairs
end Erdos142OrbitPairs
