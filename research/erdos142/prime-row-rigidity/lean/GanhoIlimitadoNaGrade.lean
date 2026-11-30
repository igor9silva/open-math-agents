import ReuneAsFaixas

/-! At any fixed positive fraction of an additional row, an arbitrary fixed
number of points can be gained, uniformly for all lengths k at least p. -/
namespace Erdos142ManyCenters
open Finset Erdos142Seven Erdos142GroupedSteps
set_option maxHeartbeats 3000000

private theorem floor_bound {a p : ℕ} (ha : 0 < a) (ap : a ≤ p) : p ≤ 2*a*(p/a) := by
  have part := Nat.mod_add_div p a
  have rem := Nat.mod_lt p ha
  have full : 1 ≤ p/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using ap)
  have pay := Nat.mul_le_mul_left a full
  nlinarith

theorem any_gain (m R : ℕ) (rr : 4 ≤ R) :
    ∃ P : ℕ,∀ p ≥ P,p.Prime → ∀ k ≥ p,(k-1)*(p-1)+m ≤ r k (top p k (p/R)) := by
  let K := 16*R*(m+1)
  have bigK : 4 ≤ K := by dsimp [K]; nlinarith
  have Kpos : 0 < K := by omega
  have Kreal : 0 < (K:ℝ) := by exact_mod_cast Kpos
  obtain ⟨Q,Q1,P,groups_⟩ := few_groups (δ:=(1:ℝ)/K) (by positivity)
  let D := 2*m*K+1
  let E := (2*K)*(8*Q)^2
  let C := m+D.factorial+E*Q+2
  refine ⟨max P (max (4*Q+1) (C*K)),fun p threshold prime k pk => ?_⟩
  let s := p/K
  let h := p/(4*Q)
  have pP : P ≤ p := by omega
  have pQ : 4*Q+1 ≤ p := by omega
  have paid : C ≤ s := (Nat.le_div_iff_mul_le Kpos).mpr (by omega)
  change m+D.factorial+E*Q+2 ≤ s at paid
  have old := groups_ p pP
  have frac : ((groups p Q).card:ℝ) ≤ (p:ℝ)/K := by simpa [div_eq_mul_inv,mul_comm] using old
  have cost : (groups p Q).card*K ≤ p := by exact_mod_cast (le_div_iff₀ Kreal).mp frac
  have uSmall : (groups p Q).card ≤ s := (Nat.le_div_iff_mul_le Kpos).mpr cost
  have sK : s*K ≤ p := Nat.div_mul_le_self _ _
  have s1 : 1 ≤ s := by omega
  have enoughK : K ≤ p := (Nat.le_mul_of_pos_left _ s1).trans sK
  have floorS : p ≤ 2*K*s := floor_bound Kpos enoughK
  have floorH : p ≤ 8*Q*h := by
    simpa only [show 2*(4*Q)=8*Q by ring,h] using floor_bound (show 0 < 4*Q by omega) (show 4*Q ≤ p by omega)
  have h1 : 1 ≤ h := (Nat.le_div_iff_mul_le (show 0 < 4*Q by omega)).mpr (by omega)
  have hsmall : h < p := Nat.div_lt_self prime.pos (by omega)
  have s4 := (Nat.mul_le_mul_left s bigK).trans sK
  have hp := prime.one_lt
  have pj : p/R < p := Nat.div_lt_self prime.pos (by omega)
  have area : m*(8*s) ≤ p/R := by
    apply (Nat.le_div_iff_mul_le (show 0 < R by omega)).mpr
    apply le_trans _ sK
    dsimp only [K]
    nlinarith [Nat.zero_le (m*s*R),Nat.zero_le (s*R)]
  have next := Nat.mul_le_mul_left m floorS
  have advance : m*p ≤ s*(D+1) := by dsimp only [D]; nlinarith only [next,Nat.zero_le s]
  have hQ : h*(4*Q) ≤ p := Nat.div_mul_le_self _ _
  have twice : 2*(2*h*Q) ≤ p := by nlinarith only [hQ]
  have room : 2*h*Q ≤ p-1-s := by omega
  have cap : p^3 ≤ E*s*h^2 := calc
    p^3 = p*p*p := by ring
    _ ≤ (2*K*s)*(8*Q*h)*(8*Q*h) := Nat.mul_le_mul (Nat.mul_le_mul floorS floorH) floorH
    _ = E*s*h^2 := by dsimp only [E]; ring
  have strict := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self E) (by omega : 0 < s)) (show 0 < h^2 by positivity)
  exact finite_gain prime pk pj (by omega) (by omega) (by omega) area (by dsimp [D]; omega) advance
    Q1 (by omega) hsmall room (by omega) (cap.trans_lt strict)

#print axioms any_gain
end Erdos142ManyCenters
