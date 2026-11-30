import FaixaExataDosNumerosMistos
import ConjecturaEExtremosDaDiagonal

/-! Combine the adjacent mixed thresholds to evaluate r_{p+2} at every
integer in a quadratic-length interval, including its final partial period. -/
namespace Erdos142NearDiagonal
open Erdos142MixedPlateau Erdos142Seven Erdos142OptimizerSearch

theorem interval_formula {p n : ℕ} (prime : p.Prime) (low : 37 ≤ p) (comp : ¬(p+2).Prime)
    (start : (2*seedLength p+2)*p+4 ≤ n) (last_ : n ≤ p*(p+1)+1) :
    r (p+2) n=n-(n-4)/p := by
  let c:=(n-4)/p
  have lower : 2*seedLength p+2 ≤ c := (Nat.le_div_iff_mul_le prime.pos).mpr (by omega)
  have bill : c*p ≤ n-4 := Nat.div_mul_le_self ..
  have above : n-4<(c+1)*p := (Nat.div_lt_iff_lt_mul prime.pos).mp (by change c<c+1;omega)
  have swap : (p+1)*p=p*(p+1) := Nat.mul_comm ..
  have cap : c ≤ p := by
    by_contra! high
    have large:=Nat.mul_le_mul_right p (show p+1 ≤ c by omega)
    omega
  have mixed:= near_diagonal_exact prime low comp lower cap
  have x:=(threshold (k:=p+2) (c:=c) (n:=n) (by omega)).mp (by omega)
  have y : holes (p+2) n<c+1 := by
    by_contra! many
    have wrong:=(threshold (k:=p+2) (by omega)).mpr many
    by_cases final_ : c=p
    · rw [final_,neighboring_mixed_number prime (prime.odd_of_ne_two (by omega)) comp] at wrong
      omega
    · rw [near_diagonal_exact prime low comp (by omega) (by omega)] at wrong
      omega
  have top:=Erdos142ScaleLoss.interval_cap (p+2) n
  unfold holes at x y;change r (p+2) n=n-c;omega

theorem first_break {p : ℕ} (prime : p.Prime) (low : 37 ≤ p) (comp : ¬(p+2).Prime) :
    let n:=p*(p+1)+2
    r (p+2) n+1=n-(n-4)/p := by
  let n:=p*(p+1)+2
  have val:=(composite_extremal_values prime (prime.odd_of_ne_two (by omega)) comp).2.2.1
  change r (p+2) n=p*p+1 at val
  have eqn : n=p*p+p+2 := by dsimp [n];ring
  have quot : (n-4)/p=p := by
    apply Nat.le_antisymm
    · have lim : (n-4)/p<p+1 := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by rw [Nat.succ_mul];omega)
      omega
    · exact (Nat.le_div_iff_mul_le prime.pos).mpr (by omega)
  change r (p+2) n+1=n-(n-4)/p
  rw [quot];omega

#print axioms interval_formula
#print axioms first_break
end Erdos142NearDiagonal
