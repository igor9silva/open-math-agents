import CriterioDeAgrupamentoAdaptativo

/-! With R as the target compression of the interval, an incidence
construction needs at most p/(16R) labels and an explicit allowance for
unsuccessful assignments. The fourth power of the stretch comes from
multiplicity in the incidence estimate. -/
namespace Erdos142Adaptive
open Erdos142FirstHorizon Erdos142PrimePlateau
set_option maxHeartbeats 2400000

theorem double_floor {m p : ℕ} (hm : 0 < m) (mp : m ≤ p) : p ≤ 2*m*(p/m) := by
  have parts := Nat.mod_add_div p m
  have rem := Nat.mod_lt p hm
  have q1 : 1 ≤ p/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using mp)
  have w := Nat.mul_le_mul_left m q1
  nlinarith

private theorem budget_at {p Q R E countLabels : ℕ} (rpos : 4 ≤ R)
    (count : 16*R*countLabels ≤ p) (large : 16*R*(3+E*Q) ≤ p) :
    2*(2+countLabels+E*Q) < p/R := by
  have ceil : (2*(2+countLabels+E*Q)+1)*R ≤ p := by
    nlinarith [Nat.zero_le (countLabels*R),Nat.zero_le (E*Q*R)]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr ceil

theorem from_adaptive_counts {p Q R : ℕ} {g : ℕ → ℕ} (prime : p.Prime)
    (grp : Grouping p Q g) (rpos : 4 ≤ R) (Q1 : 0 < Q)
    (pq : 4*Q+1 ≤ p) (large : 16*R*(3+256*R*Q^4) ≤ p)
    (count : 16*R*(labels p g).card ≤ p) : firstFailure p ≤ start p+p/R := by
  let E := Q*(4*R)*(8*Q)^2
  have units : E*Q=256*R*Q^4 := by dsimp only [E];ring
  rw [←units] at large
  have qpos : 0 < 4*Q := by omega
  let h := p/(4*Q)
  let j := p/R
  have space : 2*(2+(labels p g).card+E*Q) < j := budget_at rpos count large
  have atLeast := Nat.le_mul_of_pos_right (16*R) (show 0 < 3+E*Q by omega)
  have Rtwo : 2*R ≤ p := by omega
  have pqHalf : p ≤ 8*Q*h := by
    dsimp [h]; simpa only [show 2*(4*Q)=8*Q by ring] using double_floor qpos (by omega : 4*Q ≤ p)
  have pjHalf : p ≤ 4*R*(j/2) := by
    dsimp [j]; rw [Nat.div_div_eq_div_mul]
    simpa only [show 2*(R*2)=4*R by ring] using
      (double_floor (m:=R*2) (by omega) (by omega : R*2 ≤ p))
  have cap : Q*p^3 ≤ E*(j/2)*h^2 := calc
    Q*p^3 = Q*(p*p*p) := by ring
    _ ≤ Q*((4*R*(j/2))*(8*Q*h)*(8*Q*h)) :=
      Nat.mul_le_mul_left Q (Nat.mul_le_mul (Nat.mul_le_mul pjHalf pqHalf) pqHalf)
    _ = E*(j/2)*h^2 := by dsimp [E]; ring
  have h1 : 1 ≤ h := (Nat.le_div_iff_mul_le qpos).mpr (by omega)
  have j1 : 0 < j/2 := by omega
  have next := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self E) j1
  have strict := Nat.mul_lt_mul_of_pos_right next (show 0 < h^2 by positivity)
  have room : 2*h*Q ≤ p/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      _ = (p/(4*Q))*(4*Q) := by dsimp [h]; ring
      _ ≤ p := Nat.div_mul_le_self _ _
  have half : j ≤ p/2 := Nat.div_le_div_left (by omega : 2 ≤ R) (by decide)
  have hp : h < p := by
    dsimp [h]; exact Nat.div_lt_self (by omega) (by omega)
  exact finite_criterion prime grp (by omega) hp room space (cap.trans_lt strict)

#print axioms from_adaptive_counts
end Erdos142Adaptive
