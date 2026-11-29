import GanhoIlimitadoNaGrade
import LimiarDeMaranNoPlato

namespace Erdos142ManyCenters
open Erdos142Seven Erdos142MixedPlateau
open Filter
set_option maxHeartbeats 2300000

private theorem enough_holes_saved {b c m n v : ℕ} (hc : 0 < c) (hn : n=b+c+m-1)
    (gain : b+m ≤ v) : n-v < c := by omega

theorem mixed_gain (m R : ℕ) (rr : 4 ≤ R) :
    ∃ P : ℕ,∀ p ≥ P,p.Prime → ∀ k ≥ p,∀ c ≥ k+p/R,(k-1)*(p-1)+c+m ≤ w₂ k c := by
  obtain ⟨P,within⟩ := any_gain m R rr
  refine ⟨P,fun p hp prime k pk c hc => ?_⟩
  have p2 := prime.one_lt
  let b := (k-1)*(p-1)
  let n := b+c+m-1
  have id_ := congrArg ((k-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one] at id_
  change b+(k-1)=(k-1)*p at id_
  have n0 : top p k (p/R) ≤ n := by unfold top n; omega
  have mono := ProgressionProduct.maxCard_monotone k n0
  change r k (top p k (p/R)) ≤ r k n at mono
  have gain := (within p hp prime k pk).trans mono
  change b+m ≤ r k n at gain
  have hcpos : 0 < c := prime.pos.trans_le (pk.trans ((Nat.le_add_right k (p/R)).trans hc))
  have holesFew : holes k n < c := enough_holes_saved (b:=b) (m:=m) (c:=c) (n:=n) (v:=r k n) hcpos rfl gain
  have no : ¬w₂ k c ≤ n := fun le => holesFew.not_ge ((threshold (by omega) (c:=c) (n:=n)).mp le)
  change b+c+m ≤ w₂ k c
  dsimp only [n] at no
  omega

theorem linear_mixed_gain (m : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ P : ℕ,∀ p ≥ P,p.Prime → ∀ k ≥ p,∀ c : ℕ,(1+ε)*(k:ℝ) ≤ c →
      (k-1)*(p-1)+c+m ≤ w₂ k c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let R := max 4 N
  have rr : 4 ≤ R := le_max_left _ _
  have big : 1 ≤ ε*R := by
    have t := (div_lt_iff₀ pos).mp hN
    have cmp := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ R by exact_mod_cast le_max_right 4 N) pos.le
    linarith
  obtain ⟨P,bound⟩ := mixed_gain m R rr
  refine ⟨P,fun p hp prime k pk c colors => bound p hp prime k pk c ?_⟩
  have realR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have budget : ((p/R:ℕ):ℝ)*R ≤ k := by exact_mod_cast (Nat.div_mul_le_self p R).trans pk
  have pay := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg k)
  have below : ((p/R:ℕ):ℝ) ≤ ε*k := by
    apply le_of_mul_le_mul_right _ realR
    nlinarith only [budget,pay]
  have real : (k:ℝ)+(p/R:ℕ) ≤ c := by linarith
  exact_mod_cast real

theorem prime_surplus (R : ℕ) (rr : 4 ≤ R) :
    Tendsto (fun p : ℕ => r p (p*(p-1)+p/R)-(p-1)^2)
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) atTop := by
  apply tendsto_atTop.mpr
  intro m
  obtain ⟨P,win⟩ := any_gain m R rr
  apply eventually_inf_principal.mpr
  exact eventually_atTop.mpr ⟨P,fun p hp prime => by
    have t := win p hp prime p le_rfl
    rw [top,mul_comm (p-1) p,←sq] at t
    omega⟩

#print axioms linear_mixed_gain
#print axioms prime_surplus
end Erdos142ManyCenters
