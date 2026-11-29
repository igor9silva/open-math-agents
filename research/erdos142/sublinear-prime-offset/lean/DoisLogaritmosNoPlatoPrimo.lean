import LimiarExplicitoNosPrimos

/-! An explicit O(p/log log p) offset. Both integer logarithms here are base 2. -/
namespace Erdos142EffectivePrimeOffset
open Erdos142FirstHorizon Erdos142PrimePlateau
set_option maxHeartbeats 2000000

theorem tower_threshold {p R : ℕ} (prime : p.Prime) (rr : 4 ≤ R)
    (tower : 2^(2^(2048*R)) ≤ p) : firstFailure p ≤ start p+p/R := by
  let n := 64*R*sieveLength R
  let A : ℕ := 2^(2^(640*R))
  let Q := groupMod R
  have qp : 0 < Q := Nat.factorial_pos _
  have nsmall : n ≤ 2^(320*R) := calc
    _ ≤ (2^(64*R))*(2^(256*R)) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ = _ := by rw [←pow_add]; congr 1; omega
  have n2 : n*n ≤ 2^(640*R) := calc
    _ ≤ (2^(320*R))*(2^(320*R)) := Nat.mul_le_mul nsmall nsmall
    _ = _ := by rw [←pow_add]; congr 1; omega
  have QA : Q ≤ A := calc
    _ ≤ n^n := Nat.factorial_le_pow _
    _ ≤ (2^n)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2^(n*n) := (pow_mul _ _ _).symm
    _ ≤ A := Nat.pow_le_pow_right (by decide) n2
  have Rexp : R ≤ 2^(640*R) := (show R ≤ 640*R by omega).trans Nat.lt_two_pow_self.le
  have RA : R ≤ A := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) Rexp)
  have coefA : 8192 ≤ A := by
    change 2^13 ≤ 2^(2^(640*R))
    exact Nat.pow_le_pow_right (by decide) ((show 13 ≤ 640*R by omega).trans Nat.lt_two_pow_self.le)
  have thick : 1 ≤ (4*R)*(8*Q)^2*Q := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) qp
  have raw : 16*R*(3+(4*R*(8*Q)^2)*Q) ≤ 8192*R^2*Q^3 := by
    have more : 3 ≤ (4*R*(8*Q)^2)*Q := by
      have z := Nat.le_mul_of_pos_right (4*R) (show 0 < (8*Q)^2*Q by positivity)
      rw [←mul_assoc] at z
      omega
    have val := Nat.mul_le_mul_left (16*R) (show 3+(4*R*(8*Q)^2)*Q ≤ 2*((4*R*(8*Q)^2)*Q) by omega)
    calc
      _ ≤ _ := val
      _ = _ := by ring
  have total : 8192*R^2*Q^3 ≤ A^6 := calc
    _ ≤ A*A^2*A^3 := Nat.mul_le_mul (Nat.mul_le_mul coefA (Nat.pow_le_pow_left RA 2)) (Nat.pow_le_pow_left QA 3)
    _ = _ := by ring
  have exponent : (2^(640*R))*6 ≤ 2^(2048*R) := calc
    _ ≤ (2^(640*R))*(2^3) := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(640*R+3) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cap : A^6 ≤ 2^(2^(2048*R)) := by
    dsimp [A]; rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) exponent
  exact factorial_threshold prime rr (raw.trans (total.trans (cap.trans tower)))

theorem double_log_offset {p : ℕ} (prime : p.Prime) (large : 8192 ≤ p.log2.log2) :
    (firstFailure p-start p)*p.log2.log2 ≤ 4096*p := by
  let L := p.log2.log2
  let R := L/2048
  have rr : 4 ≤ R := (Nat.le_div_iff_mul_le (by decide : 0 < 2048)).mpr large
  have L0 : p.log2≠0 := by intro e; rw [e] at large; contradiction
  have rsmall : 2048*R ≤ L := by simpa [R,mul_comm] using Nat.div_mul_le_self L 2048
  have t1 := (Nat.pow_le_pow_right (n:=2) (by decide) rsmall).trans (Nat.log2_self_le L0)
  have t2 := (Nat.pow_le_pow_right (n:=2) (by decide) t1).trans (Nat.log2_self_le prime.ne_zero)
  have bound := tower_threshold prime rr t2
  have deficit : firstFailure p-start p ≤ p/R := Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm] using bound)
  have base := (Nat.mul_le_mul_right R deficit).trans (Nat.div_mul_le_self p R)
  have coarse : L ≤ 4096*R := by
    have parts := Nat.mod_add_div L 2048
    have rem := Nat.mod_lt L (by decide : 0 < 2048)
    change 4 ≤ L/2048 at rr
    dsimp only [R]
    omega
  have cmp := Nat.mul_le_mul_left (firstFailure p-start p) coarse
  calc
    _ ≤ _ := cmp
    _ = 4096*((firstFailure p-start p)*R) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4096 base

#print axioms tower_threshold
#print axioms double_log_offset
end Erdos142EffectivePrimeOffset
