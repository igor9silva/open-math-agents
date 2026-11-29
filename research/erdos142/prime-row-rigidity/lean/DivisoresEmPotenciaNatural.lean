import DivisoresForaDaColuna

namespace Erdos142PrimeRigidity
open Finset
set_option maxHeartbeats 2000000

def divisorFee (m : ℕ) := (2*m)^(m*2^m)

theorem prime_cost {q m : ℕ} (prime : q.Prime) (mp : 1 ≤ m) (a : ℕ) :
    (a+1)^m ≤ (if q < 2^m then (2*m)^m else 1)*q^a := by
  by_cases small : q < 2^m
  · simp only [if_pos small]
    let v := a/(2*m)
    have rem := Nat.mod_lt a (show 0 < 2*m by omega)
    have dec := Nat.mod_add_div a (2*m)
    have base : a+1 ≤ 2*m*(v+1) := by dsimp only [v]; rw [Nat.mul_succ]; omega
    have vp : v*m ≤ a := by
      have div := Nat.div_mul_le_self a (2*m)
      change v*(2*m) ≤ a at div
      nlinarith only [div,Nat.zero_le (v*m)]
    have grow : v+1 ≤ 2^v := Nat.lt_two_pow_self
    have power : (2^v)^m ≤ q^a := by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_left prime.two_le _).trans (Nat.pow_le_pow_right prime.pos vp)
    calc
      _ ≤ (2*m*(2^v))^m := Nat.pow_le_pow_left (base.trans (Nat.mul_le_mul_left _ grow)) _
      _ = _ := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ power
  · simp only [if_neg small,one_mul]
    calc
      _ ≤ (2^a)^m := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^m)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem divisor_power {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    n.divisors.card^m ≤ divisorFee m*n := by
  classical
  let S := n.primeFactors
  let f (q : ℕ) := if q < 2^m then (2*m)^m else 1
  have factors : (∏ q∈S,q^(n.factorization q))=n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have goods : S.filter (· < 2^m) ⊆ range (2^m) := fun q hq => mem_range.mpr (mem_filter.mp hq).2
  have cost : (∏ q∈S,f q) ≤ divisorFee m := by
    have rewrite_ : (∏ q∈S,f q)=((2*m)^m)^(S.filter (· < 2^m)).card := by
      dsimp only [f]; rw [←prod_filter]; simp
    rw [rewrite_]
    change _ ≤ (2*m)^(m*2^m)
    rw [pow_mul]
    apply Nat.pow_le_pow_right (by positivity)
    simpa only [card_range] using card_le_card goods
  rw [Nat.card_divisors hn.ne',←Finset.prod_pow]
  calc
    _ ≤ ∏ q∈S,(f q*q^(n.factorization q)) :=
      Finset.prod_le_prod' (fun q hq => prime_cost (Nat.prime_of_mem_primeFactors hq) hm _)
    _ = (∏ q∈S,f q)*n := by rw [Finset.prod_mul_distrib,factors]
    _ ≤ _ := Nat.mul_le_mul_right _ cost

theorem maximum_divisor_power {N m : ℕ} (hm : 0 < m) :
    (divisorBound N)^m ≤ divisorFee m*N := by
  by_cases n0 : N=0
  · subst N; simp [divisorBound,hm.ne']
  have nonempty : (Icc 1 N).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨n,hn,eq⟩ := exists_mem_eq_sup (s:=Icc 1 N) nonempty (f:=fun v : ℕ => v.divisors.card)
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  unfold divisorBound
  rw [eq]
  exact (divisor_power lo hm).trans (Nat.mul_le_mul_left _ hi)

#print axioms divisor_power
#print axioms maximum_divisor_power
end Erdos142PrimeRigidity
