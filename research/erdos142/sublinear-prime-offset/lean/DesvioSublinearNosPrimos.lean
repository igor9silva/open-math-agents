import ConstrucaoComPassosAgrupados
import LimiarDeMaranNoPlato

/-! The waiting time after p(p−1), divided by p, tends to zero along primes.
This also bounds the sharp portion of an entire mixed van der Waerden row. -/
namespace Erdos142SublinearPrimeOffset
open Finset Filter Erdos142FirstHorizon Erdos142PrimePlateau Erdos142GroupedSteps
open Erdos142GroupedConstruction Erdos142MixedPlateau
open scoped Topology
set_option maxHeartbeats 2500000

private theorem floor_lower {m p : ℕ} (hm : 0 < m) (mp : m ≤ p) : p ≤ 2*m*(p/m) := by
  have parts := Nat.mod_add_div p m
  have rem := Nat.mod_lt p hm
  have q1 : 1 ≤ p/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using mp)
  have w := Nat.mul_le_mul_left m q1
  nlinarith

private theorem budget_at {p Q R E : ℕ} (rpos : 4 ≤ R)
    (count : 16*R*(groups p Q).card ≤ p) (large : 16*R*(3+E*Q) ≤ p) :
    2*(2+(groups p Q).card+E*Q) < p/R := by
  have ceil : (2*(2+(groups p Q).card+E*Q)+1)*R ≤ p := by
    nlinarith [Nat.zero_le ((groups p Q).card*R),Nat.zero_le (E*Q*R)]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr ceil

theorem from_counts {p Q R : ℕ} (prime : p.Prime) (rpos : 4 ≤ R) (Q1 : 0 < Q)
    (pq : 4*Q+1 ≤ p) (large : 16*R*(3+(4*R*(8*Q)^2)*Q) ≤ p)
    (count : 16*R*(groups p Q).card ≤ p) : firstFailure p ≤ start p+p/R := by
  let E := (4*R)*(8*Q)^2
  change 16*R*(3+E*Q) ≤ p at large
  have qpos : 0 < 4*Q := by omega
  let h := p/(4*Q)
  let j := p/R
  have space : 2*(2+(groups p Q).card+E*Q) < j := budget_at rpos count large
  have atLeast := Nat.le_mul_of_pos_right (16*R) (show 0 < 3+E*Q by omega)
  have Rtwo : 2*R ≤ p := by omega
  have pqHalf : p ≤ 8*Q*h := by
    dsimp [h]; simpa only [show 2*(4*Q)=8*Q by ring] using floor_lower qpos (by omega : 4*Q ≤ p)
  have pjHalf : p ≤ 4*R*(j/2) := by
    dsimp [j]; rw [Nat.div_div_eq_div_mul]
    simpa only [show 2*(R*2)=4*R by ring] using
      (floor_lower (m:=R*2) (by omega) (by omega : R*2 ≤ p))
  have cap : p^3 ≤ E*(j/2)*h^2 := calc
    p^3 = p*p*p := by ring
    _ ≤ (4*R*(j/2))*(8*Q*h)*(8*Q*h) := Nat.mul_le_mul (Nat.mul_le_mul pjHalf pqHalf) pqHalf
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
  exact finite_criterion prime Q1 (by omega) (by omega) hp room space (cap.trans_lt strict)

theorem any_scale (R : ℕ) (rpos : 4 ≤ R) :
    ∃ P : ℕ,∀ p ≥ P,p.Prime → firstFailure p ≤ start p+p/R := by
  have rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨Q,Q1,P,hP⟩ := few_groups (δ:=(1:ℝ)/(16*R)) (by positivity)
  let E := (4*R)*(8*Q)^2
  refine ⟨max P (max (4*Q+1) (16*R*(3+E*Q))),fun p limit prime => ?_⟩
  have pP : P ≤ p := by omega
  have pq : 4*Q+1 ≤ p := by omega
  have large : 16*R*(3+E*Q) ≤ p := by omega
  have groupSmall := hP p pP
  have coef : 0 < (16*(R:ℝ)) := by positivity
  have cq : ((groups p Q).card:ℝ)*(16*R) ≤ p := by
    have v : ((groups p Q).card:ℝ) ≤ (p:ℝ)/(16*R) := by simpa [div_eq_mul_inv,mul_comm] using groupSmall
    exact (le_div_iff₀ coef).mp v
  have count : 16*R*(groups p Q).card ≤ p := by
    rw [mul_comm]; exact_mod_cast cq
  exact from_counts prime rpos Q1 pq large count

theorem normalized_offset :
    Tendsto (fun p : ℕ => ((firstFailure p - start p : ℕ):ℝ)/p)
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let R := max 4 N
  have small : 1 < ε*R := by
    have bound := (div_lt_iff₀ pos).mp hN
    have boost := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ R by exact_mod_cast (le_max_right 4 N)) pos.le
    nlinarith
  obtain ⟨P,within⟩ := any_scale R (le_max_left _ _)
  apply eventually_inf_principal.mpr
  apply eventually_atTop.mpr
  refine ⟨max P 1,fun p hp prime => ?_⟩
  have pp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have raw := within p (by omega) prime
  have step : firstFailure p-start p ≤ p/R := Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm] using raw)
  have mult := (Nat.mul_le_mul_right R step).trans (Nat.div_mul_le_self p R)
  have cast : ((firstFailure p-start p:ℕ):ℝ)*R ≤ p := by exact_mod_cast mult
  have spr := mul_lt_mul_of_pos_right small pp
  have rPos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by dsimp [R]; omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ pp).mpr
  apply lt_of_mul_lt_mul_right _ rPos.le
  nlinarith only [cast,spr]

#print axioms any_scale
#print axioms normalized_offset
end Erdos142SublinearPrimeOffset
