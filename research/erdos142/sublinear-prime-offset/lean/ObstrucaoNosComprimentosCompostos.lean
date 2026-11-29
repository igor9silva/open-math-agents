import ColisaoNasGradesIniciais
import PrimoEntreNoveEDezesseis
import PrimosAteDezesseisMilhoes
import ObstrucaoPorDivisores

namespace Erdos142CompositeLength
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142GridCollision Erdos142PrimePeriod
open Erdos142DivisorLoss Erdos142PeriodicHoles Erdos142ShortPrime
set_option maxHeartbeats 2000000

private theorem small_factorial {q : ℕ} (pr : q.Prime) (small : q < 11) : (q+1)*q.factorial ≤ 40320 := by
  interval_cases q <;> norm_num at *

private theorem tiny_composite {k : ℕ} (hk : 3 ≤ k) (np : ¬(oddSide k).Prime) (tiny : k < 11) :
    k=9 ∨ k=10 := by
  interval_cases k <;> norm_num [oddSide] at *

private theorem wide {k s q : ℕ} (hq : 11 ≤ q) (ratio : 11*k < 20*s) : q*k < (2*q-2)*s := by
  have gain := Nat.mul_le_mul_left (q-11) (show k ≤ 2*s by omega)
  have e1 := congrArg (·*k) (show q-11+11=q by omega)
  have e2 := congrArg (·*s) (show (q-11)*2+20=2*q-2 by omega)
  simp only [Nat.add_mul,Nat.mul_assoc] at e1 e2
  omega

theorem composite_defect {k : ℕ} (hk : 3 ≤ k) (np : ¬(oddSide k).Prime) {A : Set ℕ}
    (safe : A.IsAPOfLengthFree k) : ∃ n≤(oddSide k).minFac*k,count A n < r k n := by
  let m := oddSide k
  let q := m.minFac
  change ∃ n ≤ q*k,count A n < r k n
  have mode : k=m ∨ k=m+1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have odd : m%2=1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have mpos : 1 < m := by rcases mode with h|h <;> omega
  have mk : m ≤ k := by rcases mode with h|h <;> omega
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have div : q∣m := Nat.minFac_dvd _
  have hq : 3 ≤ q := by
    have two := pq.two_le
    by_contra! bad
    have eq : q=2 := by omega
    have even := Nat.mod_eq_zero_of_dvd (eq ▸ div : 2∣m)
    omega
  have qm : q < m := (Nat.not_prime_iff_minFac_lt (by omega)).mp np
  have square : q*q ≤ m := by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) np
  have qq : q*2 ≤ q*q := Nat.mul_le_mul_left q (by omega)
  have units (d : ℕ) (hd : 0 < d) (dq : d < q) : d.Coprime m := by
    by_contra bad
    obtain ⟨p,pp,pd,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have minq : q ≤ p := Nat.minFac_le_of_dvd pp.two_le pm
    have pd' := Nat.le_of_dvd hd pd
    omega
  have usePrime {s : ℕ} (prime : s.Prime) (near : q*k < (2*q-2)*s) (large : k < 2*s) (sk : s ≤ k) :
      ∃ n ≤ q*k,count A n < r k n :=
    grid_defect hq qm div units mode (by omega) sk prime near safe
  by_cases tiny : k < 11
  · have cases := tiny_composite hk np tiny
    rcases cases with rfl|rfl
    · obtain ⟨n,hn,miss⟩ := Erdos142ThreeHoles.shortfall (by decide) (Or.inl (by decide)) safe
      exact ⟨n,hn.trans (Nat.mul_le_mul_right _ hq),miss⟩
    · obtain ⟨n,hn,miss⟩ := Erdos142ThreeHoles.shortfall (by decide) (Or.inr (by decide)) safe
      exact ⟨n,hn.trans (Nat.mul_le_mul_right _ hq),miss⟩
  · by_cases finite : k < 16*4^10
    · obtain ⟨s,pr,ratio,sk⟩ := finite_period (by omega) finite
      exact usePrime pr (near_of_ratio hq ratio) (by omega) sk
    · by_cases few : q < 11
      · have fac := small_factorial pq few
        have ready : (q+1)*q.factorial ≤ k := by omega
        exact shortfall_of_collision hq hk div (ray_lower (by omega) ready) safe
      · let t := k/16
        have lt : 4^10 ≤ t := by dsimp [t]; omega
        obtain ⟨s,pr,low,hi⟩ := prime_in_interval lt
        have split := Nat.mod_add_div k 16
        have rest := Nat.mod_lt k (by decide : 0 < 16)
        change k%16+16*t=k at split
        have ratio : 11*k < 20*s := by omega
        exact usePrime pr (wide (by omega) ratio) (by omega) (by omega)

#print axioms composite_defect
end Erdos142CompositeLength
