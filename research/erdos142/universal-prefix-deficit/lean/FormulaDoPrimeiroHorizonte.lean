import QuedaNasDuasClassesSeguintes

/-! The parity correction in the first horizon, and an unconditional equality
whenever the least prime factor is fixed and the length is large enough. -/
namespace Erdos142HorizonFormula
open Erdos142Seven Erdos142FirstHorizon Erdos142FirstExtension Erdos142TwoRays
open Erdos142DivisorLoss Erdos142PeriodicHoles
set_option maxHeartbeats 1400000

def predicted (k : ℕ) := index k*(k-1)+(if k%2=0 then 3 else 2)

private theorem arithmetic {k : ℕ} (hk : 3 ≤ k) :
    1 < oddSide k ∧ 3 ≤ index k ∧ index k∣oddSide k ∧
    (∀ d,0 < d → d < index k → d.Coprime (oddSide k)) := by
  let m := oddSide k
  let q := index k
  have hm : 1 < m := by dsimp [m,oddSide]; split_ifs <;> omega
  have odd : m%2=1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have div : q∣m := Nat.minFac_dvd m
  have prime : q.Prime := Nat.minFac_prime (by omega : m≠1)
  have hq : 3 ≤ q := by
    have low := prime.two_le
    by_contra! short
    have eq : q=2 := by omega
    have e := Nat.mod_eq_zero_of_dvd (eq ▸ div : 2∣m)
    omega
  refine ⟨hm,hq,div,?_⟩
  intro d hd dq
  by_contra bad
  obtain ⟨p,pr,pd,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have low : q ≤ p := Nat.minFac_le_of_dvd pr.two_le pm
  have high := Nat.le_of_dvd hd pd
  omega

theorem prediction_lower {k : ℕ} (hk : 3 ≤ k) : predicted k ≤ firstFailure k := by
  obtain ⟨hm,hq,div,units⟩ := arithmetic hk
  let m := oddSide k
  let q := index k
  by_cases even : k%2=0
  · have e : k=m+1 := by dsimp [m,oddSide]; rw [if_pos even]; omega
    have old := even_extension hm (by omega : 1 < q) div units
    change q*m+2 < firstFailure (m+1) at old
    rw [←e] at old
    have defn : predicted k=q*m+3 := by simp only [predicted,m,q,oddSide,if_pos even]
    rw [defn]; omega
  · have e : m=k := by simp [m,oddSide,even]
    have m3 : 3 ≤ m := by omega
    have old := odd_extension m3 (by omega : 1 < q) div units
    rw [e] at old
    simpa only [predicted,if_neg even] using (show q*(k-1)+2 ≤ firstFailure k by omega)

theorem exact_of_competitor {k : ℕ} (hk : 3 ≤ k)
    (enough : index k*k-index k ≤ r k (index k*k)) : firstFailure k=predicted k := by
  obtain ⟨hm,hq,div,units⟩ := arithmetic hk
  let m := oddSide k
  let q := index k
  by_cases even : k%2=0
  · have e : k=m+1 := by dsimp [m,oddSide]; rw [if_pos even]; omega
    have good : q*(m+1)-q ≤ r (m+1) (q*(m+1)) := by rw [←e]; exact enough
    have final := even_failure hm hq div units good
    change firstFailure (m+1)=q*m+3 at final
    rw [←e] at final
    have defn : predicted k=q*m+3 := by simp only [predicted,m,q,oddSide,if_pos even]
    rwa [defn]
  · have e : m=k := by simp [m,oddSide,even]
    have good : q*m-q ≤ r m (q*m) := by rw [e]; exact enough
    have final := odd_failure (show 3 ≤ m by omega) hq div units good
    rw [e] at final
    simpa only [predicted,if_neg even] using final

theorem exact_after_factorial {k : ℕ} (hk : 3 ≤ k) (large : (index k+1)*(index k).factorial ≤ k) :
    firstFailure k=predicted k :=
  exact_of_competitor hk (ray_lower (by have h := (arithmetic hk).2.1; omega) large)

theorem thirds {k : ℕ} (hk : 9 ≤ k) (mode : k%6=3 ∨ k%6=4) :
    firstFailure k=(if k%6=3 then 3*k-1 else 3*k) := by
  have k3 : 3 ≤ k := by omega
  have div : 3∣oddSide k := Nat.dvd_of_mod_eq_zero (by dsimp [oddSide]; rcases mode with h|h <;> split_ifs <;> omega)
  have low := (arithmetic k3).2.1
  have high : index k ≤ 3 := Nat.minFac_le_of_dvd (by decide) div
  have eq : index k=3 := by omega
  have enough := Erdos142ThreeHoles.interval_lower hk mode
  rw [exact_of_competitor k3 (by simpa only [eq] using enough),predicted,eq]
  rcases mode with h|h <;> split_ifs <;> omega

#print axioms prediction_lower
#print axioms exact_of_competitor
#print axioms exact_after_factorial
#print axioms thirds
end Erdos142HorizonFormula
