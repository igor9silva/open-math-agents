import AproximacaoUniformeEmK
import EnvelopeDosSaltos
import NitidezDiadica

/-! Quantitative approximation for every decreasing weight, for one single
infinite set at each specified progression length. -/
namespace Erdos142NarrowGaps
open Finset Erdos142Seven Erdos142TernaryAssembly
set_option maxHeartbeats 2100000

theorem scale_mass {S A : Set ℕ} {p q : ℕ} (bound : ∀ n,p*count S n ≤ q*count A n)
    (w : ℕ→ℝ) (hn : ∀ n,0 ≤ w n) (hd : Antitone w) (N : ℕ) :
    (p:ℝ)*mass S w N ≤ (q:ℝ)*mass A w N := by
  have size (i : ℕ) : (p:ℝ)*(count S i:ℝ) ≤ (q:ℝ)*(count A i:ℝ) := by exact_mod_cast bound i
  rw [summation_by_parts,summation_by_parts A,mul_add,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · nlinarith only [mul_le_mul_of_nonneg_left (size N) (hn (N+1))]
  · apply sum_le_sum; intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (size (i+1)) (sub_nonneg.mpr (hd (show i+1 ≤ i+2 by omega)))]

theorem all_weights (p k : ℕ) (hp : 1 ≤ p) (hk : 8*p-1 ≤ k) :
    ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ (∀ N,p*r k N ≤ (p+1)*count A N) ∧
    ∀ (w : ℕ→ℝ), (∀ n,0 ≤ w n) → Antitone w → ∀ N,
      (∀ S : Set ℕ,S.IsAPOfLengthFree k → mass S w N ≤ mass (jumps k) w N) ∧
      (p:ℝ)*mass (jumps k) w N ≤ (p+1:ℝ)*mass A w N := by
  obtain ⟨A,inf,free,bound⟩ := near_optimal p k hp hk
  refine ⟨A,inf,free,bound,?_⟩
  intro w hn hd N
  constructor
  · intro S hs; exact monotone_mass (fun n => (free_count_le hs n).trans_eq (count_jumps k n).symm) hn hd N
  · have h (n : ℕ) : p*count (jumps k) n ≤ (p+1)*count A n := by rw [count_jumps]; exact bound n
    simpa only [Nat.cast_add,Nat.cast_one] using scale_mass h w hn hd N

theorem four_term_weights {k : ℕ} (hk : 4 ≤ k) :
    ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ (∀ N,r k N ≤ 3*count A N) ∧
      (∀ c : ℝ, 0 ≤ c → c < 3 → ∀ J, ∃ j ≥ J,c*(count A (3*2^j):ℝ) < (r k (3*2^j):ℝ)) ∧
      ∀ (w : ℕ→ℝ), (∀ n,0 ≤ w n) → Antitone w → ∀ N,mass (jumps k) w N ≤ 3*mass A w N := by
  obtain ⟨A,inf,free,bound,gaps⟩ := Erdos142DyadicAssembly.universal hk
  refine ⟨A,inf,free,bound,?_,?_⟩
  · intro c cz ct J
    obtain ⟨j,hj,h⟩ := Erdos142DyadicAssembly.near_three hk cz ct J
    exact ⟨j,hj,by rwa [gaps]⟩
  · intro w hn hd n
    have h (i : ℕ) : 1*count (jumps k) i ≤ 3*count A i := by rw [one_mul,count_jumps]; exact bound i
    simpa using scale_mass h w hn hd n

#print axioms all_weights
#print axioms four_term_weights
end Erdos142NarrowGaps
