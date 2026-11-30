import GradeInicialPar
import PrefixosExatosAntesDoQuadrado

namespace Erdos142PrimePeriod
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrimeSquare Erdos142EvenGrid
set_option maxHeartbeats 1700000

theorem competitor {k q s : ℕ} (hq : 0 < q) (qk : q < k) (qs : q < s) (sk : s≤k) (prime : s.Prime) :
    q*k-(q*k)/s≤r k (q*k) := by
  have good : ((periodicSet s (q*k):Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff (show 1 < k by omega) _).mpr
    intro a d hd run
    have lo := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
    simp only [zero_mul,add_zero] at lo
    have hi := (mem_Icc.mp (mem_filter.mp (run (k-1) (by omega))).1).2
    have maxStep : d≤q := by
      by_contra! bad
      have cmp := Nat.mul_le_mul_left (k-1) (show q+1≤d by omega)
      rw [Nat.mul_succ] at cmp
      have span := congrArg (·*q) (show k-1+1=k by omega)
      simp only [Nat.add_mul,Nat.one_mul] at span
      rw [Nat.mul_comm k q] at span
      omega
    obtain ⟨i,siz,j,eq⟩ := cross_one (by omega) (show 1≤a+1 by omega)
      (Nat.coprime_of_lt_prime (by omega) (maxStep.trans_lt qs) prime).symm
    apply (mem_filter.mp (run i (siz.trans_le sk))).2
    exact ⟨j,by rw [Nat.mul_comm s j]; omega⟩
  have cap := ProgressionProduct.card_le_maxCard (S:=periodicSet s (q*k)) (filter_subset _ _) good
  change (periodicSet s (q*k)).card≤r k (q*k) at cap
  rwa [periodic_card] at cap

theorem shortage {k q s : ℕ} (hq : 3≤q) (qk : q < k) (qs : q < s) (sk : s≤k) (prime : s.Prime)
    (near : q*k < (2*q-2)*s) (cost : ∀ A : Set ℕ,A.IsAPOfLengthFree k →
      (∀ n≤q*k,r k n≤count A n) → count A (q*k)+(2*q-2)≤q*k) {A : Set ℕ} (free : A.IsAPOfLengthFree k) :
    ∃ n≤q*k,count A n < r k n := by
  by_contra! perfect
  have forced := cost A free perfect
  have capacity := competitor (by omega) qk qs sk prime
  have small := (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mpr near
  have all := perfect (q*k) le_rfl
  omega

theorem near_of_ratio {k q s : ℕ} (hq : 3≤q) (ratio : 3*k < 4*s) : q*k < (2*q-2)*s := by
  have scale := Nat.mul_le_mul_left (q-3) (show k≤2*s by omega)
  have e1 := congrArg (·*k) (show q-3+3=q by omega)
  have e2 := congrArg (·*s) (show (q-3)*2+4=2*q-2 by omega)
  simp only [Nat.add_mul,Nat.mul_assoc] at e1 e2
  omega

#print axioms shortage
end Erdos142PrimePeriod
