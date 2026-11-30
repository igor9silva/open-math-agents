import JanelasSegundoMomento

/-! The number of copies contained in a set depends only on the affine
equivalence class of a finite pattern. These identities also apply to
patterns of higher degree, for which two-point transitivity alone does not
determine the count. -/
namespace Erdos142AffinePatterns
open Finset Erdos142AffineMoments
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 900000

theorem total_precompose (f : K × K → ℤ) (u v : K) (hu : u≠0) :
    total (fun p => f (p.1*u,p.1*v+p.2))=total f := by
  let nz := (univ : Finset K).erase 0
  change (∑ x∈nz, ∑ y : K, f (x*u,x*v+y))=∑ x∈nz, ∑ y : K, f (x,y)
  calc
    _ = ∑ x∈nz, ∑ y : K, f (x*u,y) := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.addLeft (x*v)) (fun y => f (x*u,y))
    _ = _ := by
      apply sum_bij (fun x _ => x*u)
      · intro x hx
        exact mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp hx).1 hu,mem_univ _⟩
      · intro a _ b _ eq
        exact mul_right_cancel₀ hu eq
      · intro b hb
        exact ⟨b/u,mem_erase.mpr ⟨div_ne_zero (mem_erase.mp hb).1 hu,mem_univ _⟩,div_mul_cancel₀ b hu⟩
      · intro _ _
        rfl

def transform (S : Finset K) (u v : K) := S.image (fun x => u*x+v)

def incidence (A S : Finset K) (p : K × K) : ℤ :=
  if transform S p.1 p.2⊆A then 1 else 0

omit [Fintype K] in
theorem transform_comp (S : Finset K) (u v x y : K) :
    transform (transform S u v) x y=transform S (x*u) (x*v+y) := by
  simp only [transform,image_image]
  congr 1
  funext t
  dsimp
  ring

theorem same_count (A S : Finset K) (u v : K) (hu : u≠0) :
    total (incidence A (transform S u v))=total (incidence A S) := by
  have same (p : K × K) : incidence A (transform S u v) p=incidence A S (p.1*u,p.1*v+p.2) := by
    simp [incidence,transform_comp]
  simpa only [funext same] using total_precompose (incidence A S) u v hu

theorem zero_contrast (A S T : Finset K) (u v : K) (nz : u≠0) (image : transform S u v=T) :
    total (fun p => incidence A T p-incidence A S p)=0 := by
  rw [total_sub,←image,same_count A S u v nz,sub_self]

#print axioms zero_contrast
end Erdos142AffinePatterns
