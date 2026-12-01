import PlatoComUmParIgual
import CertificadosDePassos

/-! All primes from 41 on, including the symmetric central pair at p=43,
with kernel-replayed finite divisor-cover certificates. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem trace43 {a : ℕ} {col : ℕ → ℕ} (h : Trace 43 14 col) (aA : a+1<14)
    (pair : col a=col (a+1)) : ∀ i,i<14 → col i=col 0 := by
  by_cases wing : 7 ≤ a ∨ a+1+7 < 14
  · exact flat_wing h (s:=7) (by decide) (by decide) wing aA pair
  have center : a=6 := by omega
  subst a
  have d06 := h.divisible 0 6 (by decide) (by decide)
  have d07 := h.divisible 0 7 (by decide) (by decide)
  have d63 := h.divisible 6 7 (by decide) (by decide)
  have d73 := h.divisible 7 6 (by decide) (by decide)
  have d03 := h.divisible 0 13 (by decide) (by decide)
  change 6 ∣ col 0-col 6 at d06
  change 7 ∣ col 0-col 7 at d07
  change 7 ∣ col 6-col 13 at d63
  change 6 ∣ col 7-col 13 at d73
  change 13 ∣ col 0-col 13 at d03
  change col 6=col 7 at pair
  rw [←pair] at d07 d73
  have cop : Nat.Coprime 6 7 := by decide
  have l := cop.mul_dvd_of_dvd_of_dvd d06 d07
  have r := cop.mul_dvd_of_dvd_of_dvd d73 d63
  have m0 := h.decreasing 0 6 (by decide) (by decide)
  have m1 := h.decreasing 6 13 (by decide) (by decide)
  have t := dvd_add l r
  rw [show col 0-col 6+(col 6-col 13)=col 0-col 13 by omega] at t
  have strong := (show Nat.Coprime 13 (6*7) by decide).mul_dvd_of_dvd_of_dvd d03 t
  have hi := (h.bounded 0 (by decide)).2
  have ends : col 0=col 13 := by
    by_contra ne
    have := Nat.le_of_dvd (show 0 < col 0-col 13 by omega) strong
    omega
  intro i il
  have upper := h.decreasing 0 i (by omega) il
  have lower := h.decreasing i 13 (by omega) (by decide);omega

theorem prime_forty_three : w₂ 43 45=1809 := by
  apply (fixed_offset (p:=43) (by decide) (by decide) 2).mpr
  change r 43 (43*(43-1)+3)=(43-1)^2
  apply plateau_of_no_transversal (by decide : Nat.Prime 43)
  intro H _ hit budget
  obtain ⟨u,ur,one⟩ := singleton_block (p:=43) (A:=14) (j:=3) (by decide) (by decide) (by decide) hit budget (by decide)
  obtain ⟨col,run⟩ := singleton_run_choice one
  have room : (u+14)*43 ≤ (43-1)*43+3 := by omega
  have tr := run_trace (by decide : 0 < 43) room hit run
  obtain ⟨a,aa,pair⟩ := equal_pair (by decide : Nat.Prime 43) (by decide) (by decide) room hit (by omega) run (by decide)
  have all_ := trace43 tr aa pair
  obtain ⟨cl,cu⟩ := run.columns 0 (by decide)
  apply no_small_cover (p:=43) (A:=14) (by decide) (by decide)
  exact band_step_cover (by decide : Nat.Prime 43) (by decide : 1≤3) (by decide) (by decide : 0<14) (by decide)
    ur cl cu hit budget (fun i hi => by rw [←all_ i hi];exact run_site run hi)

private theorem small_geometry : ∀ q : Fin 64,41 ≤ q.val → q.val.Prime → q.val ≠ 43 →
    ∃ s : Fin 10,0 < s.val ∧ q.val ≤ s.val*(s.val+1) ∧ 2*s.val+1 ≤ (q.val-1)/3 ∧
      q.val+6 ≤ 4*((q.val-1)/3-1) := by decide +kernel

theorem maran_from_41 {p : ℕ} (prime : p.Prime) (low : 41 ≤ p) : w₂ p (p+2)=p*(p-1)+3 := by
  by_cases high : 256 ≤ p
  · exact maran_256 prime high
  by_cases special : p=43
  · subst p;exact prime_forty_three
  have geometry : ∃ s,0 < s ∧ p ≤ s*(s+1) ∧ 2*s+1 ≤ (p-1)/3 ∧ p+6 ≤ 4*((p-1)/3-1) := by
    by_cases large : 64 ≤ p
    · exact large_pair_geometry large
    · obtain ⟨s,proof⟩ := small_geometry ⟨p,by omega⟩ low prime special;exact ⟨s.val,proof⟩
  obtain ⟨s,s1,sq,length,drops⟩ := geometry
  apply maran_forbidden_cover prime (by omega) (Nat.mul_div_le (p-1) 3) drops s1 sq length
  by_cases first : p ≤ 53
  · exact no_small_cover (by omega) first
  by_cases second : p ≤ 67
  · exact no_middle_cover (by omega) second
  have last : 71 ≤ p := by
    by_contra! lt;interval_cases p <;> norm_num1 at prime
  exact no_medium_cover prime last (by omega)

#print axioms prime_forty_three
#print axioms maran_from_41
end Erdos142PrimeRigidity
