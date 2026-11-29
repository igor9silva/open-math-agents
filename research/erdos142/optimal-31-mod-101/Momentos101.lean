import Reducao101

/-! A fourth-moment invariant distinguishes affine orbits of finite residue sets. -/

namespace Erdos142Moments
open Erdos142Reduction
open scoped BigOperators

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def image (A : Finset G) (u v : G) := A.image (fun x => u*x+v)

/-- Multiplying by the cardinality centers the coordinates without dividing. -/
def moment (A : Finset G) (k : ℕ) : G :=
  ∑ x ∈ A, ((A.card : G)*x - ∑ y ∈ A, y)^k

def signature (A : Finset G) : G := moment A 4 / (moment A 2)^2

theorem moment_image (A : Finset G) (u v : G) (nz : u ≠ 0) (k : ℕ) :
    moment (image A u v) k = u^k * moment A k := by
  have inj : Function.Injective (fun x : G => u*x+v) :=
    fun x y eq => mul_left_cancel₀ nz (add_right_cancel eq)
  have size : (image A u v).card=A.card :=
    Finset.card_image_of_injective A inj
  have total : (∑ y ∈ image A u v, y) =
      u*(∑ y ∈ A, y)+(A.card : G)*v := by
    rw [image,Finset.sum_image (fun x _ y _ h => inj h)]
    simp [Finset.sum_add_distrib,Finset.mul_sum,nsmul_eq_mul]
  unfold moment
  rw [size,total,image,Finset.sum_image (fun x _ y _ h => inj h),
    Finset.mul_sum (s := A) (a := u^k)]
  apply Finset.sum_congr rfl
  intro x _
  rw [←mul_pow]
  congr 1
  ring

theorem signature_image (A : Finset G) (u v : G) (nz : u ≠ 0) :
    signature (image A u v) = signature A := by
  unfold signature
  rw [moment_image _ _ _ nz,moment_image _ _ _ nz,mul_pow,←pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 nz)

end Erdos142Moments
