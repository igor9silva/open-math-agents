import AtribuicaoDosPassos
import PosicaoPelaColuna

/-! A finite numerical criterion for beating the prime plateau with one
missing point in each complete column. The criterion can be checked at any scale. -/
namespace Erdos142GroupedConstruction
open Finset Erdos142ColumnMatching Erdos142ColumnSites Erdos142StepAssignment Erdos142PrimePlateau
open Erdos142GroupedSteps Erdos142UnmatchedSteps Erdos142FirstHorizon
set_option maxHeartbeats 2200000

theorem finite_criterion {p Q j h E : ℕ} (prime : p.Prime) (Q1 : 0 < Q) (Qp : Q < p)
    (pj : j+2 ≤ p) (hp : h < p) (room : 2*h*Q ≤ p/2)
    (space : 2*(2+(groups p Q).card+E*Q) < j) (mix : p^3 < (E+1)*(j/2)*h^2) :
    firstFailure p ≤ start p+j := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨S,f,g,sub,injF,setF,injG,setG⟩ := two_passes prime Q1 Qp (by omega) hp space mix
  let T := missed p Q S
  let a (u : ℕ) := if hu : u∈S then (setF u hu).2.choose else 0
  let l (d : ℕ) := if hd : d∈T then (setG d hd).2.choose else 0
  have groupCoef (u : ℕ) (hu : u∈S) : 1 ≤ a u ∧ a u ≤ 2*h ∧
      (f u:ZMod p) = -((a u:ZMod p)*Q*u) := by
    simpa only [a,dif_pos hu] using (setF u hu).2.choose_spec
  have singleCoef (d : ℕ) (hd : d∈T) : 1 ≤ l d ∧ l d ≤ p-1-j/d ∧
      (g d:ZMod p) = -((l d:ZMod p)*d) := by
    simpa only [l,dif_pos hd] using (setG d hd).2.choose_spec
  let col : ℕ ⊕ ℕ → ℕ := Sum.elim f g
  let dist : ℕ ⊕ ℕ → ℕ := Sum.elim (fun u => a u*Q*u) (fun d => l d*d)
  have separated {u d : ℕ} (hu : u∈S) (hd : d∈T) : f u≠g d := by
    intro eq
    exact (mem_sdiff.mp (setG d hd).1).2 (mem_image.mpr ⟨u,hu,eq⟩)
  have inj : Set.InjOn col (S.disjSum T:Set (ℕ ⊕ ℕ)) := by
    intro x hx y hy eq
    cases x with
    | inl u =>
      have hu := inl_mem_disjSum.mp hx
      cases y with
      | inl v => exact congrArg Sum.inl (injF hu (inl_mem_disjSum.mp hy) eq)
      | inr d => exact False.elim (separated hu (inr_mem_disjSum.mp hy) eq)
    | inr d =>
      have hd := inr_mem_disjSum.mp hx
      cases y with
      | inl v => exact False.elim (separated (inl_mem_disjSum.mp hy) hd eq.symm)
      | inr e => exact congrArg Sum.inr (injG hd (inr_mem_disjSum.mp hy) eq)
  have fit {x z : ℕ} (cx : x ≤ p-1) (cz : z < p) : x*z < start p := by
    exact (Nat.mul_le_mul_right z cx).trans_lt (Nat.mul_lt_mul_of_pos_left cz (by omega))
  apply mapped_exchange prime pj (by omega) (S.disjSum T) col dist inj
  · intro v hv
    cases v with
    | inl u =>
      have hu := inl_mem_disjSum.mp hv
      obtain ⟨d,hd,repr⟩ := mem_image.mp (sub hu)
      have low := mem_Icc.mp hd
      have up := (representative_small (Q:=Q) low.1 (show d < p by omega)).2
      have lim := Nat.mul_le_mul_right Q (groupCoef u hu).2.1
      have loc := mem_Icc.mp (setF u hu).1
      refine ⟨loc.1,loc.2,fit (by omega) (by omega),?_⟩
      change (f u:ZMod p) = -((a u*Q*u:ℕ):ZMod p)
      simpa only [Nat.cast_mul] using (groupCoef u hu).2.2
    | inr d =>
      have hd := inr_mem_disjSum.mp hv
      have de := mem_Icc.mp (mem_filter.mp hd).1
      have loc := mem_Icc.mp (mem_sdiff.mp (setG d hd).1).1
      have cap := (singleCoef d hd).2.1
      have ld : l d ≤ p-1 := cap.trans (Nat.sub_le _ _)
      refine ⟨loc.1,loc.2,fit ld (by omega),?_⟩
      change (g d:ZMod p) = -((l d*d:ℕ):ZMod p)
      simpa only [Nat.cast_mul] using (singleCoef d hd).2.2
  · intro d d1 dp
    let u := rep d Q
    by_cases belongs : u∈S
    · obtain ⟨z,zlim,zd⟩ := shared_offset (u:=u) d1 dp pj rfl (groupCoef u belongs).2.1 room
      exact ⟨Sum.inl u,inl_mem_disjSum.mpr belongs,z,zlim,zd⟩
    · have here : d∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨d1,by omega⟩,belongs⟩
      exact ⟨Sum.inr d,inr_mem_disjSum.mpr here,l d,(singleCoef d here).2.1,rfl⟩

#print axioms finite_criterion
end Erdos142GroupedConstruction
