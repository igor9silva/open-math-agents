import SingerGeometry
import SingerCounting
import Mathlib.FieldTheory.Finite.Extension

/-! A projective line in a cubic finite field extension gives a perfect cyclic
difference set. This is Singer's classical theorem, here used as an input to
the integer displacement-cover construction. -/
namespace ParallelTriples.Singer
open Module Finset ParallelTriples.Patterns
open scoped LinearAlgebra.Projectivization

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite F] [Finite K]

noncomputable abbrev period (F : Type*) := Nat.card F ^ 2 + Nat.card F + 1

noncomputable def coordinates (cubic : finrank F K = 3) :
    Additive (Circle F K) ≃+ ZMod (period F) :=
  (zmodAddCyclicAddEquiv (G := Additive (Circle F K)) inferInstance).symm.trans
    (ZMod.ringEquivCongr (cubic_circle_card F K cubic)).toAddEquiv

theorem cubic_perfect_set [FiniteDimensional F K] (cubic : finrank F K = 3) :
    ∃ P : Finset (ZMod (period F)), P.card = Nat.card F + 1 ∧ Perfect P := by
  classical
  have : NeZero (period F) := ⟨by unfold period; omega⟩
  obtain ⟨V, plane⟩ := exists_plane F K cubic
  let : Fintype (ℙ F V) := Fintype.ofFinite _
  let incl : ℙ F V → ℙ F K := Projectivization.map V.subtype V.subtype_injective
  let e := coordinates F K cubic
  let position : ℙ F V → ZMod (period F) :=
    fun a => e (Additive.ofMul (pointEquiv F K (incl a)))
  let P := univ.image position
  have inj : Function.Injective position :=
    e.injective.comp (Additive.ofMul.injective.comp ((pointEquiv F K).injective.comp
      (Projectivization.map_injective V.subtype V.subtype_injective)))
  have size : P.card = Nat.card F + 1 := by
    rw [show P.card = _ from card_image_of_injective _ inj, card_univ,
      Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V plane]
    simp [Finset.sum_range_succ, Nat.add_comm]
  let π := QuotientGroup.mk' (scalarGroup F K)
  have pres (x : Kˣ) (hx : (x : K) ∈ V) : e (Additive.ofMul (π x)) ∈ P := by
    let a : V := ⟨(x : K), hx⟩
    have nz : a ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
    refine mem_image.mpr ⟨Projectivization.mk F a nz, mem_univ _, ?_⟩
    change e (Additive.ofMul (pointClass F K (Projectivization.mk F (x : K) _))) = _
    rw [pointClass_mk]
  refine ⟨P, size, perfect_of_tight_cover ?_ ?_⟩
  · intro d _
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (scalarGroup F K) (e.symm d).toMul
    obtain ⟨x, hx, hux⟩ := plane_meets_multiple F K cubic plane u
    refine ⟨e (Additive.ofMul (π x)), pres x hx, ?_⟩
    have coord : e (Additive.ofMul (π u)) = d := by
      change e (Additive.ofMul (QuotientGroup.mk' _ u)) = d
      rw [hu]
      exact e.apply_symm_apply d
    rw [← coord, ← map_add]
    change e (Additive.ofMul (π x * π u)) ∈ P
    rw [← map_mul, mul_comm x u]
    exact pres (u*x) hux
  · rw [size]
    simp [period, pow_two, Nat.add_mul, Nat.add_comm]

/-- Singer's theorem for a plane of prime order. -/
theorem prime_perfect_set (p : ℕ) [Fact p.Prime] :
    ∃ P : Finset (ZMod (p^2+p+1)), P.card = p+1 ∧ Perfect P := by
  have cubic := GaloisField.finrank p (show (3:ℕ) ≠ 0 by decide)
  have h := cubic_perfect_set (ZMod p) (GaloisField p 3) cubic
  have modulus : period (ZMod p) = p^2+p+1 := by rw [period, Nat.card_zmod]
  rw [modulus, Nat.card_zmod] at h
  exact h

/-- Singer's theorem for every prime-power order. -/
theorem prime_power_perfect_set (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ∃ P : Finset (ZMod ((p^n)^2+p^n+1)), P.card = p^n+1 ∧ Perfect P := by
  let F := GaloisField p n
  let K := FiniteField.Extension F p 3
  have cubic : finrank F K = 3 := FiniteField.finrank_extension F p 3
  have h := cubic_perfect_set F K cubic
  have q : Nat.card F = p^n := GaloisField.card p n hn
  have modulus : period F = (p^n)^2+p^n+1 := by rw [period, q]
  rw [modulus, q] at h
  exact h

#print axioms prime_power_perfect_set
#print axioms cubic_perfect_set
#print axioms prime_perfect_set
end ParallelTriples.Singer
