import ObstrucaoNosComprimentosCompostos
import PrimeiroDefeitoNosPrimos
import DefeitoNoSucessorPrimo
import ObstrucaoDosQuatroTermos
import FronteirasDePrefixos

/-! Every forbidden length has an incompatible prefix by its square. -/
namespace Erdos142UniversalDefect
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness Erdos142DivisorLoss
set_option maxHeartbeats 1800000

private theorem four {A : Set ℕ} (safe : A.IsAPOfLengthFree 4) :
    ∃ n ≤ 16,count A n < r 4 n := by
  rcases Erdos142FourTermPrefixObstruction.two_prefixes safe with h|h
  · have cap : 4 ≤ r 4 5 := Erdos142PrefixFrontier.certified_lower (by decide) {1,2,3,5}
      (by decide) (by decide +kernel) (by decide)
    exact ⟨5,by decide,by omega⟩
  · have cap : 9 ≤ r 4 13 := Erdos142PrefixFrontier.certified_lower (by decide) {1,2,3,6,7,8,10,11,13}
      (by decide) (by decide +kernel) (by decide)
    exact ⟨13,by decide,by omega⟩

theorem square_horizon {k : ℕ} (hk : 3 ≤ k) {A : Set ℕ} (free : A.IsAPOfLengthFree k) :
    ∃ n ≤ k^2,count A n < r k n := by
  let m := oddSide k
  have mode : k=m ∨ k=m+1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have odd : m%2=1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have mk : m ≤ k := by rcases mode with h|h <;> omega
  by_cases prime : m.Prime
  · rcases mode with same|succ
    · have pk : k.Prime := same.symm ▸ prime
      exact (Erdos142PrimeSquare.square_obstruction pk hk).1 A free
    · by_cases small : m < 5
      · have eq : k=4 := by omega
        rw [eq] at free ⊢
        exact four free
      · have cap : Erdos142PrimeSuccessor.horizon m ≤ k^2 := by
          unfold Erdos142PrimeSuccessor.horizon
          rw [succ]
          nlinarith [Nat.sub_le m 1]
        have safe : A.IsAPOfLengthFree (m+1:ℕ) := succ ▸ free
        obtain ⟨n,hn,miss⟩ := Erdos142PrimeSuccessor.finite_defect prime (by omega) safe
        exact ⟨n,hn.trans cap,by simpa only [succ] using miss⟩
  · obtain ⟨n,hn,miss⟩ := Erdos142CompositeLength.composite_defect hk prime free
    have small : (oddSide k).minFac ≤ k := (Nat.minFac_le (by dsimp [oddSide]; split_ifs <;> omega)).trans mk
    have cap := Nat.mul_le_mul_right k small
    exact ⟨n,hn.trans (by simpa [pow_two] using cap),miss⟩

theorem universal_gap {k : ℕ} (hk : 3 ≤ k) : 1+1/(k:ℝ)^2 ≤ bestFactor k := by
  have h := Erdos142PrimeSuccessor.factor_bound hk (by positivity : 0 < k^2) (fun _ h => square_horizon hk h)
  simpa only [Nat.cast_pow] using h

theorem no_exact_length {k : ℕ} (hk : 3 ≤ k) : 1 < bestFactor k := by
  have pos : (0:ℝ) < 1/(k:ℝ)^2 := by positivity
  linarith only [universal_gap hk,pos]

#print axioms square_horizon
#print axioms universal_gap
#print axioms no_exact_length
end Erdos142UniversalDefect
