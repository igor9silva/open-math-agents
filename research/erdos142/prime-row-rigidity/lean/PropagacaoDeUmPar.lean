import LinhasDeUmaUnicaAusencia

/-! Two consecutive equal columns propagate to either endpoint by the
product of two consecutive divisors of a column difference. -/
namespace Erdos142PrimeRigidity
set_option maxHeartbeats 2000000

theorem pair_far {p A s a i : ℕ} {col : ℕ → ℕ} (h : Trace p A col)
    (s1 : 0 < s) (large : p ≤ s*(s+1)) (pair : col a=col (a+1))
    (aA : a+1<A) (iA : i<A) (far : i+s ≤ a ∨ a+1+s ≤ i) : col i=col a := by
  have force {n D : ℕ} (ns : s ≤ n) (d0 : n ∣ D) (d1 : n+1 ∣ D) (small : D < p) : D=0 := by
    by_contra! nz
    have cop : n.Coprime (n+1) := by simp
    have fee := Nat.le_of_dvd (show 0 < D by omega) (cop.mul_dvd_of_dvd_of_dvd d0 d1)
    have cmp : s*(s+1) ≤ n*(n+1) := Nat.mul_le_mul ns (show s+1 ≤ n+1 by omega);omega
  rcases far with left_|right_
  · let n := a-i
    have ns : s ≤ n := by dsimp only [n];omega
    have one := h.divisible i n (by omega) (by dsimp only [n];omega)
    have two := h.divisible i (n+1) (by omega) (by dsimp only [n];omega)
    rw [show i+n=a by dsimp only [n];omega] at one
    rw [show i+(n+1)=a+1 by dsimp only [n];omega,←pair] at two
    have monotone := h.decreasing i a (by omega) (by omega)
    have := force ns one two (by have := (h.bounded i iA).2;have := (h.bounded a (by omega)).1;omega)
    omega
  · let n := i-(a+1)
    have ns : s ≤ n := by dsimp only [n];omega
    have one := h.divisible (a+1) n (by omega) (by dsimp only [n];omega)
    have two := h.divisible a (n+1) (by omega) (by dsimp only [n];omega)
    rw [show a+1+n=i by dsimp only [n];omega,←pair] at one
    rw [show a+(n+1)=i by dsimp only [n];omega] at two
    have monotone := h.decreasing a i (by omega) iA
    have := force ns one two (by have := (h.bounded a (by omega)).2;have := (h.bounded i iA).1;omega)
    omega

theorem flat_wing {p A s a : ℕ} {col : ℕ → ℕ} (h : Trace p A col)
    (s1 : 0 < s) (large : p ≤ s*(s+1)) (wing : s ≤ a ∨ a+1+s < A)
    (aA : a+1<A) (pair : col a=col (a+1)) : ∀ i,i<A → col i=col 0 := by
  have all_ (i : ℕ) (il : i < A) : col i=col a := by
    by_cases left_ : s ≤ a
    · have first := pair_far h s1 large pair aA (i:=0) (by omega) (Or.inl (by omega))
      have middle (v : ℕ) (va : v ≤ a+1) : col v=col a := by
        have lo := h.decreasing 0 v (by omega) (by omega)
        have hi := h.decreasing v (a+1) va aA
        omega
      by_cases before : i ≤ a+1
      · exact middle i before
      · have eq01 : col 0=col (0+1) := first.trans (middle 1 (by omega)).symm
        exact (pair_far h s1 large eq01 (by omega) il (Or.inr (by omega))).trans first
    · have last := pair_far h s1 large pair aA (i:=A-1) (by omega) (Or.inr (by omega))
      have middle (v : ℕ) (av : a ≤ v) (vA : v < A) : col v=col a := by
        have lo := h.decreasing a v av vA
        have hi := h.decreasing v (A-1) (by omega) (by omega);omega
      by_cases after : a ≤ i
      · exact middle i after il
      · have pen : col (A-2)=col a := middle _ (by omega) (by omega)
        have lastPair : col (A-2)=col (A-2+1) := by rw [show A-2+1=A-1 by omega];exact pen.trans last.symm
        exact (pair_far h s1 large lastPair (by omega) il (Or.inl (by omega))).trans pen
  exact fun i il => (all_ i il).trans (all_ 0 (by omega)).symm

theorem flat_propagates {p A s a : ℕ} {col : ℕ → ℕ} (h : Trace p A col)
    (s1 : 0 < s) (large : p ≤ s*(s+1)) (length : 2*s+1 ≤ A)
    (aA : a+1<A) (pair : col a=col (a+1)) : ∀ i,i<A → col i=col 0 :=
  flat_wing h s1 large (by omega) aA pair

#print axioms flat_propagates
end Erdos142PrimeRigidity
