import ContinuacaoDeUmPrefixo
import LacunaNoConjuntoDeValores

/-! The missing residues of a polynomial prefix are bounded by the row
surplus. Wan's value-set gap therefore supplies the new prime modulus
at each successful continuation step in 555tery's log 11. -/
namespace Erdos142Continuation
open Finset Polynomial Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142ValueSets
set_option maxHeartbeats 2600000

def reflectsResidues (f : ℕ → ℤ) (d : ℕ) :=
  ∀ i j,(f i:ZMod d)=(f j:ZMod d) → i ≡ j [MOD d]

theorem missing_le_surplus {p N v ell : ℕ} [Fact ell.Prime] {H : Finset ℕ} {f : ℕ → ℤ}
    (pp : 0 < p) (room : (v+ell)*p ≤ N) (hit : hits p N H)
    (tr : matched p v ell H f) (P : (ZMod ell)[X])
    (model_ : ∀ i,i < ell → P.eval (i:ZMod ell)=(f i:ZMod ell)) :
    ell-(univ.image P.eval).card ≤ rowSurplus p v ell H := by
  classical
  let W:=window p v ell H
  let U:=W.image (fun y : ℕ => (y:ℤ)) \ (range ell).image f
  let Y:=univ.image P.eval
  have sub : (range ell).image f⊆W.image (fun y : ℕ => (y:ℤ)) := by
    intro z hz;obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := tr.2 i (mem_range.mp hi)
    have inc := window_mono p v (a:=i+1) (b:=ell) (mem_range.mp hi) H hy
    exact mem_image.mpr ⟨y,inc,eq.symm⟩
  have size := card_sdiff_add_card_eq_card sub
  change U.card+((range ell).image f).card=_ at size
  rw [card_image_of_injOn tr.1,card_range] at size
  have whole := (card_image_le (f:=fun y : ℕ => (y:ℤ)) (s:=W)).trans (window_by_surplus p v ell H)
  have cost : U.card ≤ rowSurplus p v ell H := by omega
  have edge : v*p+p*ell=(v+ell)*p := by ring
  have res := full_residues pp (Fact.out (p:=ell.Prime)).pos (start:=v*p) (edge ▸ room) hit
  rw [edge] at res
  change W.image (·%ell)=range ell at res
  have inc : univ \ Y⊆U.image (fun z : ℤ => (z:ZMod ell)) := by
    intro r hr
    have abs_ := (mem_sdiff.mp hr).2
    have val : r.val∈range ell := mem_range.mpr (ZMod.val_lt r)
    rw [←res] at val
    obtain ⟨y,hy,yr⟩ := mem_image.mp val
    have eq : (y:ZMod ell)=r := ZMod.val_injective _ (by simpa only [ZMod.val_natCast] using yr)
    have new_ : (y:ℤ)∉(range ell).image f := by
      intro old;obtain ⟨i,hi,iy⟩ := mem_image.mp old
      apply abs_;apply mem_image.mpr
      refine ⟨(i:ZMod ell),mem_univ _,?_⟩
      rw [model_ _ (mem_range.mp hi),iy,Int.cast_natCast,eq]
    exact mem_image.mpr ⟨(y:ℤ),mem_sdiff.mpr ⟨mem_image_of_mem _ hy,new_⟩,by simpa using eq⟩
  have bound := ((card_le_card inc).trans card_image_le).trans cost
  simpa [card_sdiff,Y,ZMod.card] using bound

theorem continuation_step {p N v k m M : ℕ} {H : Finset ℕ} {f : ℕ → ℤ}
    (pp : 0 < p) (room : (v+(k+1))*p ≤ N) (hit : hits p N H) (prev : matched p v k H f)
    (old : ∀ d,d.Prime → d ≤ k → reflectsResidues f d)
    (height : ∀ y∈available p v k H f,(f k-y).natAbs ≤ M) (pos : 0 < M)
    (budget : M^(1+rowSurplus p v (k+1) H) < primorial k) (m1 : 1 ≤ m)
    (cap : m*rowSurplus p v (k+1) H < k)
    (model_ : (k+1).Prime → ∃ P : (ZMod (k+1))[X],P.natDegree ≤ m ∧ ∀ i : ℕ,P.eval (i:ZMod (k+1))=(f i:ZMod (k+1))) :
    matched p v (k+1) H f ∧ ∀ d,d.Prime → d ≤ k+1 → reflectsResidues f d := by
  have sep (d : ℕ) (prime : d.Prime) (dk : d ≤ k) (i : ℕ) (low : i < k) (near : k < i+d) :
      (f i:ZMod d)≠(f k:ZMod d) := by
    intro eq
    have dv := (Nat.modEq_iff_dvd' low.le).mp (old d prime dk i k eq)
    have size := Nat.le_of_dvd (by omega : 0 < k-i) dv;omega
  have next := primorial_forces_next pp room hit prev sep height pos budget
  refine ⟨next,?_⟩
  intro d prime extent
  by_cases before : d ≤ k
  · exact old _ prime before
  have eq : d=k+1 := by omega
  subst d
  let : Fact (k+1).Prime:=⟨prime⟩
  obtain ⟨P,degree_,all_⟩ := model_ prime
  have few := missing_le_surplus pp room hit next P (fun i _ => all_ i)
  have perm := permutation_of_few_missing P degree_ m1 few (by simpa using cap)
  intro i t h
  have eq_ := perm.1 (show P.eval (i:ZMod (k+1))=P.eval (t:ZMod (k+1)) by rw [all_,all_,h])
  exact (ZMod.natCast_eq_natCast_iff ..).mp eq_

#print axioms continuation_step
end Erdos142Continuation
