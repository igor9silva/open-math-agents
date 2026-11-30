import DiagonalCompostaDesdeQuarentaSete
import OpcoesDeUmTracoReal

namespace Erdos142Composite
open Finset Erdos142PrimeRigidity Erdos142MixedPlateau Erdos142MissingSites Erdos142Diagonal Erdos142DomainProof
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def slopeTwoGate (k A : ℕ) : Bool :=
  (traceOptions k A A A []).all (fun cs => (List.range A).all (fun i => cs[i]!+2*i == cs[0]!))

theorem gate_slope {k A N u : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (kp : 0 < k)
    (pos : 0 < A) (fits : (u+A)*k ≤ N) (hit : hits k N H) (run : SingletonRun k u A H c)
    (gate : slopeTwoGate k A=true) : ∀ i,i<A → c i+2*i=c 0 := by
  let cs:=(List.range A).map c
  have allowed : cs∈traceOptions k A A A [] := real_trace_option kp fits hit run (by intro x hx;omega)
  have atIndex (i : ℕ) (hi : i<A) : cs[i]! = c i := by
    rw [getElem!_pos cs i (by simpa [cs] using hi)];simp [cs]
  have all_:=List.all_eq_true.mp gate cs allowed
  intro i hi
  have here:=beq_iff_eq.mp (List.all_eq_true.mp all_ i (List.mem_range.mpr hi))
  simpa only [atIndex i hi,atIndex 0 pos] using here

private theorem trace45 {a : ℕ} {col : ℕ → ℕ} (h : Trace 45 14 col) (aA : a+1<14)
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

theorem diagonal_43 : w₂ 45 45=1895 := by
  apply le_antisymm _ (composite_diagonal_lower (p:=43) (by decide) (by decide))
  apply mixed_le_of_no_hit (by decide) (by decide)
  intro H fit hit budget
  have cap : H.card ≤ 44 := by omega
  have seed := seed_from_traces (p:=43) (A:=14) (by decide) (by decide) hit cap
    (by
      intro u col room run
      exact composite_trace_by_pairs (by decide) (by decide) room hit run (by decide)
        (by intro f tr i hi pair; exact trace45 tr hi pair)
        (by decide) (d:=3) (by decide) (by decide) (by decide))
  exact no_diagonal_chain (p:=43) (by decide) (by decide) rfl (by decide) (by decide) fit hit cap seed
    (no_small_cover (by decide) (by decide))

theorem composite_from_41 {p : ℕ} (prime : p.Prime) (low : 41 ≤ p) (comp : ¬(p+2).Prime) :
    w₂ (p+2) (p+2)=p*(p+1)+3 := by
  by_cases large : 47 ≤ p
  · exact composite_from_47 prime large comp
  have hi : p ≤ 46 := by omega
  interval_cases p <;> first | exact diagonal_43 | exact False.elim (comp (by decide)) | norm_num1 at prime

#print axioms diagonal_43
#print axioms composite_from_41
end Erdos142Composite
