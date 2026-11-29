import EmparelhamentoDeAusencias
import Mathlib.NumberTheory.Chebyshev

/-! The simultaneous matching gives divisibility of every coefficient of
an integer polynomial remainder by lcm(1,...,A). -/
namespace Erdos142PrimeRigidity
open Finset Polynomial Erdos142MissingSites
set_option maxHeartbeats 1800000

noncomputable def sitePoly (S : Finset ℕ) : ℤ[X] := ∏ z∈S,(X-C (z:ℤ))
noncomputable def siteRemainder (S V : Finset ℕ) : ℤ[X] := sitePoly V %ₘ sitePoly S

theorem sitePoly_monic (S : Finset ℕ) : (sitePoly S).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem sitePoly_map (S : Finset ℕ) (d : ℕ) : (sitePoly S).map (Int.castRingHom (ZMod d))=
    ∏ z∈S,(X-C (z:ZMod d)) := by simp [sitePoly,Polynomial.map_prod]

theorem matched_coeff {S V : Finset ℕ} {d : ℕ} {f : ℕ → ℕ} (inj : Set.InjOn f (S:Set ℕ))
    (match_ : ∀ x∈S,f x∈V ∧ f x ≡ x [MOD d]) (i : ℕ) : d ∣ ((siteRemainder S V).coeff i).natAbs := by
  classical
  by_cases one : d=1
  · simp [one]
  let incl : S.image f ⊆ V := by intro z hz;obtain ⟨x,hx,rfl⟩ := mem_image.mp hz;exact (match_ x hx).1
  have same : ∏ x∈S,(X-C (x:ZMod d))=∏ z∈S.image f,(X-C (z:ZMod d)) := by
    rw [Finset.prod_image inj];apply prod_congr rfl;intro x hx
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (match_ x hx).2]
  have div : (sitePoly S).map (Int.castRingHom (ZMod d)) ∣ (sitePoly V).map (Int.castRingHom (ZMod d)) := by
    rw [sitePoly_map,sitePoly_map,same];exact Finset.prod_dvd_prod_of_subset _ _ _ incl
  have zero : (siteRemainder S V).map (Int.castRingHom (ZMod d))=0 := by
    rw [siteRemainder,map_modByMonic _ (sitePoly_monic S)]
    exact (modByMonic_eq_zero_iff_dvd ((sitePoly_monic S).map _)).mpr div
  have e := congrArg (fun f : (ZMod d)[X] => f.coeff i) zero
  simp only [coeff_map,coeff_zero,Int.coe_castRingHom] at e
  have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp e
  exact_mod_cast (Int.natAbs_dvd_natAbs.mpr divides)

theorem band_lcm_remainder {p N c u A : ℕ} {H : Finset ℕ} (prime : p.Prime) (Ap : A < p)
    (fit : H ⊆ Icc 1 N) (hit : hits p N H) (band : ∀ i,i < A → (u+i)*p+c∈H) (i : ℕ) :
    Nat.lcmUpto A ∣ ((siteRemainder (retained p c N H) (away p c H)).coeff i).natAbs := by
  apply Finset.lcm_dvd
  intro d hd;obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  obtain ⟨f,inj,spec⟩ := band_matching prime lo (hi.trans_lt Ap) hi fit hit band
  exact matched_coeff inj spec i

#print axioms band_lcm_remainder
end Erdos142PrimeRigidity
