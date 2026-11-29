import CustoPeloMinimoMultiplo
import MinimoMultiploExponencial

/-! The restoration tradeoff for every column, including the old multiples.
The one-restoration case was pointed out in 555tery's research log 9.
The exact lcm bound treats composite steps and arbitrary restorations. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2400000

theorem off_column_product {p N x : ℕ} (prime : p.Prime) (space : p*(p-1) ≤ N)
    (x1 : 1 ≤ x) (xN : x ≤ N) {H : Finset ℕ} (fit : H⊆Icc 1 N)
    (hit : hits p N H) (kept : x∉H) : Nat.lcmUpto (p-1) ≤ (N-1)^(away p x H).card := by
  let U := away p x H
  have bounds (y : ℕ) (hy : y∈U) : 0 < gap x y ∧ gap x y ≤ N-1 := by
    have yh := (mem_filter.mp hy).1
    obtain ⟨lo,hi⟩ := mem_Icc.mp (fit yh)
    have ne : y≠x := fun eq => kept (eq ▸ yh)
    unfold gap;split <;> omega
  have div : Nat.lcmUpto (p-1) ∣ ∏ y∈U,gap x y := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨d1,dmax⟩ := mem_Icc.mp hd
    obtain ⟨y,hy,dv⟩ := off_column_witness prime d1 (by have := prime.pos;omega)
      ((Nat.mul_le_mul_left p dmax).trans space) x1 xN hit kept
    exact dv.trans (dvd_prod_of_mem _ hy)
  have pos := Finset.prod_pos (s:=U) (f:=gap x) (fun y hy => (bounds y hy).1)
  calc
    _ ≤ ∏ y∈U,gap x y := Nat.le_of_dvd pos div
    _ ≤ ∏ _y∈U,(N-1) := Finset.prod_le_prod' (fun y hy => (bounds y hy).2)
    _ = _ := by simp [U]

theorem restoration_tradeoff {p j c : ℕ} {H : Finset ℕ} (prime : p.Prime) (j1 : 0<j)
    (jp : j ≤ p) (c1 : 1 ≤ c) (cp : c ≤ p) (fit : H⊆Icc 1 ((p-1)*p+j))
    (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2) :
    Nat.lcmUpto (p-1) ≤ ((p-1)*p+j-1)^((missing p H c 0 (p-1)).card+(j-1)) := by
  obtain ⟨x,hx,same,kept⟩ := retained_in_column prime.two_le jp c1 cp hit budget
  obtain ⟨x1,xN⟩ := mem_Icc.mp hx
  have room : p*(p-1) ≤ (p-1)*p+j := by rw [mul_comm p];omega
  have cost := off_column_product prime room x1 xN fit hit kept
  have hbudget : H.card ≤ (p-1)+(j-1) := by have := prime.two_le;omega
  have number := away_from_column prime.pos c1 cp hbudget same
  have size : 1 ≤ (p-1)*p+j-1 := by
    have two := prime.two_le
    have back := Nat.mul_le_mul_right p (show 1 ≤ p-1 by omega)
    simp only [one_mul] at back;omega
  exact cost.trans (Nat.pow_le_pow_right size number)

theorem one_restoration {p j : ℕ} {H : Finset ℕ} (prime : p.Prime) (j1 : 0<j)
    (jp : j ≤ p) (fit : H⊆Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H)
    (budget : H.card ≤ p+j-2) (one : (missing p H p 0 (p-1)).card=1) :
    Nat.lcmUpto (p-1) ≤ ((p-1)*p+j-1)^j := by
  have cost := restoration_tradeoff prime j1 jp (le_of_lt prime.one_lt) le_rfl fit hit budget
  rwa [one,show 1+(j-1)=j by omega] at cost

theorem one_restoration_bits {p j h : ℕ} {H : Finset ℕ} (prime : p.Prime) (j1 : 0<j)
    (jp : j ≤ p) (hlen : 10*(h+5) ≤ p-1) (fit : H⊆Icc 1 ((p-1)*p+j))
    (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2)
    (one : (missing p H p 0 (p-1)).card=1) : 11*h ≤ 2*bits p*j := by
  have div : Nat.lcmUpto (10*(h+5)) ∣ Nat.lcmUpto (p-1) :=
    Finset.lcm_mono (fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hlen⟩)
  have lower := (Erdos142Newton.lcm_growth h).trans (Nat.le_of_dvd (Nat.lcmUpto_pos _) div)
  have upper := one_restoration prime j1 jp fit hit budget one
  have bit : p ≤ 2^(bits p) := Nat.lt_log2_self.le
  have pp := prime.pos
  have sum : (p-1)*p+p=p*p := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  have base : (p-1)*p+j-1 ≤ 2^(2*bits p) := by
    have le := Nat.mul_le_mul bit bit
    rw [two_mul,pow_add];omega
  have full := (lower.trans upper).trans (Nat.pow_le_pow_left base j)
  rw [←pow_mul] at full
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp full

#print axioms restoration_tradeoff
#print axioms one_restoration_bits
end Erdos142PrimeRigidity
