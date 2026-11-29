import EscalaDeDoisTercos
import OrigemDoPolinomioDeLinhas

/-! A polynomial of degree at least three cannot stay in the physical
grid throughout half of its full rows. Use one dilated finite difference. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

theorem half_grid_test {p m : ℕ} (big : 2^192 ≤ p) (three : 3 ≤ m) (deg : m < degreeLimit p) :
    ∃ h,0 < h ∧ m*h < (p-1)/2 ∧ 2^m*p^2 < h^m := by
  obtain ⟨x,xp,below,p3,_,short,_,bigx⟩ := cube_parameters big
  have x16 : 16 ≤ x := by
    by_contra! small
    have ub := Nat.pow_le_pow_left (by omega : x ≤ 15) 4
    omega
  have cub := Nat.pow_le_pow_left x16 3
  have budget := (Nat.mul_le_mul_right (x^9) cub).trans (show x^3*x^9 ≤ p by convert below using 1 <;> ring)
  have coin : 0 < x^9 := pow_pos xp _
  let h:=2*(256*x^8)
  have mh := Nat.mul_le_mul_right h (deg.le.trans short)
  have id : x*h=512*x^9 := by dsimp only [h];ring
  have sq := Nat.pow_lt_pow_left p3 (by decide : 2≠0)
  have link : ((16*x^4)^3)^2=(256*x^8)^3 := by ring
  have raised := Nat.pow_le_pow_right (by positivity : 0 < 256*x^8) three
  refine ⟨h,by dsimp only [h];positivity,by omega,?_⟩
  dsimp only [h];rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left ((sq.trans_eq link).trans_le raised) (by positivity)

theorem cannot_reach_half {p N v m : ℕ} {H : Finset ℕ} {A : ℕ → ℤ}
    (big : 2^192 ≤ p) (three : 3 ≤ m) (deg : m < degreeLimit p)
    (top_ : A m≠0) (fit : H⊆Icc 1 N) (size : N ≤ p^2) :
    ¬matched p v ((p-1)/2) H (form A m) := by
  intro full
  obtain ⟨h,hp,room,bigpow⟩ := half_grid_test big three deg
  have bounded (x : ℕ) (hx : x < (p-1)/2) : |form A m x| ≤ ((p^2:ℕ):ℤ) := by
    obtain ⟨z,hz,eq⟩ := full.2 x hx
    rw [eq,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast ((mem_Icc.mp (fit (mem_inter.mp hz).1)).2.trans size)
  have bound := large_step_bound hp room (fun k hk _ => by rw [form_coeff,if_neg (by omega)]) bounded
  rw [form_coeff,if_pos le_rfl] at bound
  exact bigpow.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr top_)).trans bound)

#print axioms cannot_reach_half
end Erdos142Continuation
