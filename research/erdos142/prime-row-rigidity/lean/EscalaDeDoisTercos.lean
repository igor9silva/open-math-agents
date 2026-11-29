import TesteQuadraticoEPassosGrandes

/-! Dyadic parameters for a cube-root local rigidity scale. Only the
quadratic test uses primes, and it uses every odd prime. -/
namespace Erdos142Newton
open Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2400000

theorem cube_parameters {p : ℕ} (big : 2^192 ≤ p) :
    ∃ x : ℕ,0 < x ∧ x^12 ≤ p ∧ p < (16*x^4)^3 ∧ p < (8*x^3)^4 ∧
      degreeLimit p ≤ x ∧ 27*bits p ≤ x^4 ∧ 2^40 ≤ x^4 := by
  let k:=p.log2/12
  let x:=2^k
  have l0 := (Nat.le_log2 (by omega : p≠0)).mpr big
  have k0 : 16 ≤ k := by dsimp [k];omega
  have idx : 12*k ≤ p.log2 := Nat.mul_div_le ..
  have rest := Nat.mod_add_div p.log2 12
  have rem := Nat.mod_lt p.log2 (by decide : 0 < 12)
  have next : p.log2+1 ≤ 12*(k+1) := by dsimp only [k];omega
  have low := (Nat.pow_le_pow_right (n:=2) (by decide) idx).trans (Nat.log2_self_le (by omega))
  have upper := (Nat.lt_log2_self (n:=p)).trans_le (Nat.pow_le_pow_right (n:=2) (by decide) next)
  have xpos : 0 < x := by dsimp [x];positivity
  have base : (2:ℕ)^16 ≤ x := Nat.pow_le_pow_right (by decide) k0
  have fourth : x ≤ x^4 := by simpa using Nat.pow_le_pow_right xpos (by decide : 1 ≤ 4)
  have huge : 2^40 ≤ x^4 := (by decide : (2:ℕ)^40 ≤ (2^16)^4).trans (Nat.pow_le_pow_left base 4)
  have bound (a : ℕ) (ha : 16 ≤ a) : 512*(a+1) ≤ 2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ];omega
  have logCost := bound k k0
  change 512*(k+1) ≤ x at logCost
  have ar : x^12=2^(12*k) := by dsimp only [x];rw [←pow_mul,Nat.mul_comm k 12]
  have cube : (16*x^4)^3=2^(12*(k+1)) := by
    rw [show 12*(k+1)=12*k+12 by omega,pow_add,mul_pow,←pow_mul,show 4*3=12 by decide,ar];ring
  have fourthPower : (8*x^3)^4=2^(12*(k+1)) := by
    rw [show 12*(k+1)=12*k+12 by omega,pow_add,mul_pow,←pow_mul,show 3*4=12 by decide,ar];ring
  exact ⟨x,xpos,ar ▸ low,cube ▸ upper,fourthPower ▸ upper,by dsimp [degreeLimit];omega,
    (by dsimp [bits];omega : 27*bits p ≤ x).trans fourth,huge⟩

theorem cube_tests {p x : ℕ} (pp : 0 < p) (xp : 0 < x)
    (p3 : p < (16*x^4)^3) (p4 : p < (8*x^3)^4) (degree_ : degreeLimit p ≤ x)
    (logs : 27*bits p ≤ x^4) (big : 2^40 ≤ x^4) :
    ∀ m,1 < m → m < 97*x^4 → m < degreeLimit p →
      2^m*p < testingProduct m (97*x^4) ∨ ∃ h,0 < h ∧ m*h < 97*x^4 ∧ 2^m*p < h^m := by
  intro m mm _ short
  rcases lt_trichotomy m 3 with less|rfl|more
  · rw [show m=2 by omega]
    exact Or.inl (quadratic_test pp (by omega) (by omega))
  · refine Or.inr ⟨2*(16*x^4),by positivity,by omega,?_⟩
    rw [mul_pow];exact Nat.mul_lt_mul_of_pos_left p3 (by decide)
  · have room := Nat.mul_le_mul_right (2*(8*x^3)) (short.le.trans degree_)
    have prod : x*(2*(8*x^3))=16*x^4 := by ring
    rw [prod] at room
    have step : (8*x^3)^4 ≤ (8*x^3)^m := Nat.pow_le_pow_right (by positivity) more
    refine Or.inr ⟨2*(8*x^3),by positivity,by omega,?_⟩
    rw [mul_pow];exact Nat.mul_lt_mul_of_pos_left (p4.trans_le step) (by positivity)

#print axioms cube_tests
end Erdos142Newton
