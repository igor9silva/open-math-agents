import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Singer's cyclic difference construction in a cubic extension of finite fields.
Projective points are nonzero field elements modulo nonzero base-field scalars. -/
namespace ParallelTriples.Singer
open Module
open scoped LinearAlgebra.Projectivization
variable (F K : Type*) [Field F] [Field K] [Algebra F K]

abbrev scalarUnits : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
abbrev scalarGroup : Subgroup Kˣ := (scalarUnits F K).range
abbrev Circle := Kˣ ⧸ scalarGroup F K

private theorem class_iff (u v : Kˣ) :
    (QuotientGroup.mk' (scalarGroup F K) u = QuotientGroup.mk' (scalarGroup F K) v) ↔
    ∃ c : Fˣ, (c : F) • (v : K) = (u : K) := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hu := (eq_div_iff_mul_eq').mp hc
    exact (Algebra.smul_def _ _).trans (congrArg (fun z : Kˣ => (z : K)) hu)
  · rintro ⟨c, hc⟩
    refine ⟨c, eq_div_iff_mul_eq'.mpr (Units.ext ?_)⟩
    exact (Algebra.smul_def _ _).symm.trans hc

noncomputable def pointClass : ℙ F K → Circle F K :=
  Projectivization.lift (fun x => QuotientGroup.mk' (scalarGroup F K) (Units.mk0 x.val x.property))
    (by
      intro a b c h
      have nc : c ≠ 0 := by
        rintro rfl
        exact a.property (by simpa using h)
      exact (class_iff F K _ _).mpr ⟨Units.mk0 c nc, h.symm⟩)

theorem pointClass_mk (u : Kˣ) :
    pointClass F K (Projectivization.mk F (u : K) u.ne_zero) =
      QuotientGroup.mk' (scalarGroup F K) u := by
  change QuotientGroup.mk' _ (Units.mk0 (u : K) _) = _
  rw [Units.mk0_val]

noncomputable def pointEquiv : ℙ F K ≃ Circle F K :=
  Equiv.ofBijective (pointClass F K) (by
    constructor
    · intro a b hab
      rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b] at hab ⊢
      let u := Units.mk0 a.rep a.rep_nonzero
      let v := Units.mk0 b.rep b.rep_nonzero
      obtain ⟨c, hc⟩ := (class_iff F K u v).mp hab
      exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨c, hc⟩
    · intro h
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (scalarGroup F K) h
      exact ⟨Projectivization.mk F (u : K) u.ne_zero, pointClass_mk F K u⟩)

theorem cubic_circle_card [Finite F] (cubic : finrank F K = 3) :
    Nat.card (Circle F K) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [← Nat.card_congr (pointEquiv F K), Projectivization.card_of_finrank F K cubic]
  simp [Finset.sum_range_succ]
  ring

theorem exists_plane [FiniteDimensional F K] (cubic : finrank F K = 3) :
    ∃ V : Submodule F K, finrank F V = 2 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F (one_ne_zero : (1 : K) ≠ 0)
  have nonzero : f ≠ 0 := fun h => hf (by rw [h]; rfl)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  exact ⟨f.ker, by omega⟩

/-- Two planes in three-space meet in a nonzero vector. Express the result
using a field unit so its projective class can later be added in the circle. -/
theorem plane_meets_multiple [FiniteDimensional F K] (cubic : finrank F K = 3)
    {V : Submodule F K} (plane : finrank F V = 2) (u : Kˣ) :
    ∃ x : Kˣ, (x : K) ∈ V ∧ ((u*x : Kˣ) : K) ∈ V := by
  let e := Units.mulLeftLinearEquiv F K u
  let W := V.map e.toLinearMap
  have rankW : finrank F W = 2 := (e.finrank_map_eq V).trans plane
  have ranks := V.finrank_sup_add_finrank_inf_eq W
  have cap := (V ⊔ W).finrank_le
  have meet : V ⊓ W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at ranks
    omega
  obtain ⟨y, hy, nz⟩ := (V ⊓ W).ne_bot_iff.mp meet
  obtain ⟨x, hx, ex⟩ := hy.2
  have xn : x ≠ 0 := by
    rintro rfl
    apply nz
    simpa using ex.symm
  exact ⟨Units.mk0 x xn, hx, show e x ∈ V from ex ▸ hy.1⟩

#print axioms cubic_circle_card
#print axioms plane_meets_multiple
end ParallelTriples.Singer
