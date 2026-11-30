import CadeiaDaColoracaoExtremal

namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Composite
set_option maxHeartbeats 3000000

theorem flat_fourteen {k a : ℕ} (bound : k≤56) {col : ℕ → ℕ} (h : Trace k 14 col) (aA : a+1<14)
    (pair : col a=col (a+1)) : ∀ i,i<14 → col i=col 0 := by
  by_cases wing : 7 ≤ a ∨ a+1+7 < 14
  · exact flat_wing h (s:=7) (by decide) (by omega) wing aA pair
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

theorem seed_forty_three {N : ℕ} {H : Finset ℕ} (space : (43-1)*(43+2) ≤ N)
    (hit : hits 45 N H) (budget : H.card≤44) : ∃ z,Chain H z 43 14 := by
  apply seed_in_rectangle (p:=43) (A:=14) (by decide) space (by decide) hit budget
  intro u col room run
  exact composite_trace_by_pairs (by decide) (by decide) room hit run (by decide)
    (by intro f tr i hi pair; exact flat_fourteen (by decide) tr hi pair)
    (by decide) (d:=3) (by decide) (by decide) (by decide)

theorem long_from_41 {p N : ℕ} {H : Finset ℕ} (prime : p.Prime) (low : 41≤p)
    (comp : ¬(p+2).Prime) (space : (p-1)*(p+2)+1≤N) (fit : H⊆Icc 1 N)
    (hit : hits (p+2) N H) (budget : H.card≤p+1) :
    ∃ a B,1≤a ∧ a≤2*p ∧ N<a+B*p+p ∧ Chain H a p B ∧ a-p∉H ∧ a+B*p∉H := by
  by_cases large : 47≤p
  · exact long_chain prime large comp space fit hit budget
  have high : p≤46 := by omega
  have special : p=43 := by
    interval_cases p <;> first | rfl | exact False.elim (comp (by decide)) | norm_num1 at prime
  subst p
  obtain ⟨z,hz⟩:=seed_forty_three (by omega) hit budget
  obtain ⟨a,B,m,_,extent,ap,chain,lf,rf⟩:=extend_chain fit (by decide : 0<43) (by decide : 0<14) hz
  obtain ⟨sm,far⟩:=ends_in_rectangle (p:=43) (by decide) (by decide) space (by decide : 0<14)
    (by decide) (by omega) fit hit budget chain lf rf (no_small_cover (by decide) (by decide))
  exact ⟨a,B,ap,sm,far,chain,lf,rf⟩

#print axioms long_from_41
end Erdos142CompositeExtremal
