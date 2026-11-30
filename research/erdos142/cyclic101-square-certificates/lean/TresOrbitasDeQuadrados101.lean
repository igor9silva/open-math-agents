import MinimoPorDilatacao101
import GeometriaDasQuartasPotencias
import Representantes101
import ExemplosEmPalavras101

/-! Three explicit orbits under multiplication by nonzero squares.
The uncentered second moment divided by the square of the first moment
distinguishes their shapes under dilation about zero. -/
namespace Erdos142SquareOrbits
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142DenseHalves
open Erdos142Classes Erdos142SquareExamples Erdos142QuarticRigidity
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def model (i : Fin 3) : Finset G :=
  decoded (([0x14e9d30146e009a02e0223, 0xa716d005c68a4680a30209,
    0x172805b8d406122e0cc4201] : List ℕ).getD i.val 0)

def placement (p : Fin 3 × G) : Finset G := moved (model p.1) p.2 0
def candidates : Finset (Finset G) := ((univ : Finset (Fin 3)) ×ˢ half).image placement

theorem member {A : Finset G} : A∈candidates ↔ ∃ i : Fin 3, ∃ s ∈ half, moved (model i) s 0=A := by
  constructor
  · rintro h
    obtain ⟨⟨i,s⟩,hp,eq⟩:=mem_image.mp h
    exact ⟨i,s,(mem_product.mp hp).2,eq⟩
  · rintro ⟨i,s,hs,eq⟩
    exact mem_image.mpr ⟨(i,s),mem_product.mpr ⟨mem_univ _,hs⟩,eq⟩

private theorem half_nonzero : ∀ s∈half, (s:G)≠0 := by decide +kernel
private theorem half_closed : ∀ u∈half, ∀ s∈half, u*s∈half := by decide +kernel

theorem closed_under_scale {A : Finset G} (ha : A∈candidates) {s : G} (hs : s∈half) :
    moved A s 0∈candidates := by
  obtain ⟨i,t,ht,rfl⟩:=member.mp ha
  exact member.mpr ⟨i,s*t,half_closed s hs t ht,by rw [moved_comp]; simp⟩

private def rawMoment (A : Finset G) (k : ℕ) : G := ∑ x ∈ A, x^k
private def scaleInvariant (A : Finset G) := rawMoment A 2 / (rawMoment A 1)^2

private theorem raw_scaled (A : Finset G) (s : G) (nz : s≠0) (k : ℕ) :
    rawMoment (moved A s 0) k = s^k * rawMoment A k := by
  unfold rawMoment
  rw [moved,Erdos142Moments.image,sum_image (fun _ _ _ _ h => affine_inj 0 nz h)]
  simp [mul_pow,mul_sum]

private theorem invariant_scaled (A : Finset G) (s : G) (nz : s≠0) :
    scaleInvariant (moved A s 0)=scaleInvariant A := by
  unfold scaleInvariant
  rw [raw_scaled _ _ nz 2,raw_scaled _ _ nz 1,pow_one,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 nz)

private theorem signatures : ∀ i j : Fin 3, scaleInvariant (model i)=scaleInvariant (model j) → i=j := by
  decide +kernel

private theorem nonzero_first : ∀ i : Fin 3, rawMoment (model i) 1≠0 := by decide +kernel

theorem count : candidates.card=150 := by
  have distinct : Set.InjOn placement (↑(((univ : Finset (Fin 3)) ×ˢ half) : Finset (Fin 3 × G))) := by
    rintro ⟨i,s⟩ hs ⟨j,t⟩ ht eq
    have ns:=half_nonzero s (mem_product.mp hs).2
    have nt:=half_nonzero t (mem_product.mp ht).2
    change moved (model i) s 0 = moved (model j) t 0 at eq
    have same:=congrArg scaleInvariant eq
    rw [invariant_scaled _ _ ns,invariant_scaled _ _ nt] at same
    obtain rfl:=signatures i j same
    have factors:=congrArg (fun A => rawMoment A 1) eq
    change rawMoment (moved (model i) s 0) 1=rawMoment (moved (model i) t 0) 1 at factors
    rw [raw_scaled _ _ ns,raw_scaled _ _ nt,pow_one,pow_one] at factors
    exact Prod.ext rfl (mul_right_cancel₀ (nonzero_first i) factors)
  rw [candidates,card_image_of_injOn distinct,card_product,template_facts.1]
  decide

private theorem models_free (i : Fin 3) : Free (model i) := by
  fin_cases i
  · have eq : model 0=moved (representative 6) 18 29 := by decide +kernel
    exact eq.symm ▸ moved_free (free 6) 18 29 (by decide)
  · have eq : model 1=moved (representative 12) 63 76 := by decide +kernel
    exact eq.symm ▸ moved_free (free 12) 63 76 (by decide)
  · have eq : model 2=moved (representative 12) 40 30 := by decide +kernel
    exact eq.symm ▸ moved_free (free 12) 40 30 (by decide)

private theorem models_profile : ∀ i : Fin 3, (model i).card=31 ∧ (half∩model i).card=22 := by
  decide +kernel

private theorem stable : ∀ s∈half, moved half s 0=half := by decide +kernel

theorem candidate_facts {A : Finset G} (ha : A∈candidates) :
    Free A ∧ A.card=31 ∧ (half∩A).card=22 := by
  obtain ⟨i,s,hs,rfl⟩:=member.mp ha
  have nz:=half_nonzero s hs
  refine ⟨moved_free (models_free i) s 0 nz,(moved_size _ _ _ nz).trans (models_profile i).1,?_⟩
  have eq:=moved_inter half (model i) s 0 nz
  rw [stable s hs] at eq
  exact eq.trans (models_profile i).2

#print axioms count
#print axioms candidate_facts
end Erdos142SquareOrbits
