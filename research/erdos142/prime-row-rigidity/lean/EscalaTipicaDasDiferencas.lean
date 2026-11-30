import MultiplicidadeDosSaltos
import ProdutoDoisEstagios

/-! A single density test guarantees a growing typical gap. If the
inverse density pays 2^(9q+3), the typical gap is at least
2^(q²−8q−1) and the exceptional fraction is at most 2^(−q).
The bounds are uniform in the location of the interval. -/
namespace Erdos142Adjacent
open Erdos142Seven Erdos142MixedPlateau Erdos142TwoRounds Real
set_option maxHeartbeats 2400000

def gapScale (q : ℕ) := 2^(q^2-(8*q+1))

private theorem dyadic_behrend {k n q : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (size : n ≤ 2^(q^2)) : n ≤ 2^(8*q)*r k n := by
  have ln:=log_le_log (by exact_mod_cast hn : 0 < (n:ℝ))
    (by exact_mod_cast size : (n:ℝ) ≤ ((2^(q^2):ℕ):ℝ))
  exact_mod_cast behrend_power hk hn (ln.trans (log_dyadic (u:=q) le_rfl))

private theorem price {E R v m t g : ℕ} (mp : 0 < m) (ht : t=g*(2*m))
    (mR : m≤R) (vR : v≤R) (charged : E*m ≤ 2*t*(m+v)) : E ≤ 8*g*R := by
  apply Nat.le_of_mul_le_mul_right (c:=m) _ mp
  apply charged.trans
  calc
    2*t*(m+v) ≤ 2*t*(R+R) := Nat.mul_le_mul_left _ (Nat.add_le_add mR vR)
    _ = 8*g*R*m := by rw [ht]; ring

theorem typical_gap {k q X : ℕ} (hk : 3 ≤ k) (hq : 9 ≤ q)
    (budget : 2^(9*q+3)*(1+r k (k*X)) ≤ X) (B a : ℕ) :
    (gapWindow k (gapScale q) B X).card*2^q ≤ X ∧
    (mixedWindow k a (gapScale q) B X).card*2^q ≤ X := by
  let R:=r k (k*X)
  let g:=2^(8*q)
  let t:=2^(q^2)
  let m:=gapScale q
  have mp : 0 < m := by dsimp [m,gapScale]; positivity
  have gp : 0 < g := by dsimp [g]; positivity
  have tp : 0 < t := by dsimp [t]; positivity
  have xp : 0 < X := (Nat.mul_pos (by positivity : 0 < (2:ℕ)^(9*q+3))
    (by omega : 0 < 1+r k (k*X))).trans_le budget
  have mono : r k X ≤ R := ProgressionProduct.maxCard_monotone k
    (Nat.le_mul_of_pos_left X (by omega))
  have tg : t=g*(2*m) := by
    have sq : 8*q+1 ≤ q^2 := by nlinarith only [Nat.mul_le_mul_right q hq,hq]
    have exp : 8*q + (1+(q^2-(8*q+1)))=q^2 := by omega
    dsimp only [t,g,m,gapScale]
    calc
      (2:ℕ)^(q^2) = 2^(8*q + (1+(q^2-(8*q+1)))) := congrArg (2^·) exp.symm
      _ = _ := by rw [pow_add,pow_add,pow_one]
  have fit : t ≤ X := by
    by_contra! lt
    have dense := dyadic_behrend hk xp (q:=q) lt.le
    have cover := dense.trans (Nat.mul_le_mul_left g mono)
    have smaller : g ≤ 2^(9*q+3) := Nat.pow_le_pow_right (by decide) (by omega)
    have pay := (Nat.mul_le_mul_right (1+R) smaller).trans budget
    rw [Nat.mul_add,Nat.mul_one] at pay
    omega
  have tail (u : ℕ) (hu : 3 ≤ u) : m+m ≤ r u t := by
    have rich := dyadic_behrend hu tp (q:=q) le_rfl
    change t ≤ g*r u t at rich
    have raw:=Nat.le_of_mul_le_mul_left (tg.symm.le.trans rich) gp
    omega
  have mR : m ≤ R := (Nat.le_add_right m m).trans ((tail k hk).trans
    ((ProgressionProduct.maxCard_monotone k fit).trans mono))
  have wk : r k (w₂ k X) ≤ R := ProgressionProduct.maxCard_monotone k (length_color_cap (by omega) X)
  have finish {E : ℕ} (h : E ≤ 8*g*R) : E*2^q ≤ X := by
    have ex : 8*g*2^q = 2^(9*q+3) := by
      change 2^3*2^(8*q)*2^q=_
      rw [←pow_add,←pow_add,show 3+8*q+q=9*q+3 by omega]
    calc
      E*2^q ≤ (8*g*R)*2^q := Nat.mul_le_mul_right _ h
      _ = (8*g*2^q)*R := by ring
      _ ≤ 2^(9*q+3)*(1+R) := by rw [ex];exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ X := budget
  have k2 : 1<k := by omega
  have grow:=tail (k+1) (by omega)
  exact ⟨finish (price mp tg mR mono (weighted_gap_window k2 grow B X)),
    finish (price mp tg mR wk (weighted_mixed_window k2 grow B a X))⟩

#print axioms typical_gap
end Erdos142Adjacent
