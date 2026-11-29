import GradesDePrimosGrandes

/-! A fixed small error in the ordinary grid estimate costs only a factor
proportional to log n in the usable grid length. Constants may depend on
the error, the progression length and the fixed cover rate. -/
namespace Erdos142LargePrimes
open Finset Filter Real Erdos142PollardGrid Erdos142DyadicGrid Erdos142Seven Erdos142ScaleLoss Erdos142CountingTransfer
set_option maxHeartbeats 2100000

theorem near_grid {k n m a : ℕ} {p η : ℝ} (hk : 1<k) (hn : 0<n) (hm : 0 < m)
    (ha : 8≤a) (hp : 0<p) (pu : p≤1) (he : 0<η) (eu : η≤1/2)
    (stepsize : 8*(Nat.log 2 n:ℝ)≤η*(2:ℝ)^(2*a)*p^(k-1))
    (boundary : (2:ℝ)^(2*a)*m≤η*n)
    {B : Finset ℕ} (sub : B⊆Icc 1 n) (cheap : Cheap k p B) :
    (B.card:ℝ) ≤ (1+4*η)*((n:ℝ)*density k m) := by
  let D : ℕ := 2^(2*a)
  let P := steps a
  let L := Nat.log (2^a) n
  have dpos : 0<(D:ℝ) := by dsimp [D]; positivity
  have many : (D:ℝ)≤8*(a:ℝ)*(P.card:ℝ) := by simpa [D,P] using many_steps ha
  have nz : P.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have van : P.card=0 := by omega
    rw [van,Nat.cast_zero,mul_zero] at many
    linarith
  have az : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have pc : 0<(P.card:ℝ) := by exact_mod_cast card_pos.mpr nz
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have powp : 0<p^(k-1) := pow_pos hp _
  have expbound : (a:ℝ)*(L:ℝ)≤(Nat.log 2 n:ℝ) := by exact_mod_cast exponent_log (by omega : 0<a) hn
  have sz : 8*(Nat.log 2 n:ℝ)≤η*(D:ℝ)*p^(k-1) := by simpa [D] using stepsize
  have upper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left many he.le) powp.le
  have cut : (L:ℝ)/((P.card:ℝ)*p^(k-1))≤η := by
    apply (div_le_iff₀ (mul_pos pc powp)).mpr
    apply (le_of_mul_le_mul_left (a:=(a:ℝ)) _ az)
    nlinarith only [expbound,sz,upper]
  have base : 1<(2:ℕ)^a := Nat.one_lt_pow (by omega) (by decide)
  have pr (s : ℕ) (hs : s∈P) := (mem_steps hs).1
  have ceil (s : ℕ) (hs : s∈P) := (mem_steps hs).2.2
  have raw := grid_with_overlap (D:=D) (m:=m) (L:=L) hk hn P nz pr ceil B sub hp pu cheap
    (fun xy yn => pair_large base pr (fun s hs => (mem_steps hs).2.1.le) ceil xy yn)
  let z := (n:ℝ)+(D:ℝ)*m
  have zp : 0<z := by dsimp [z]; positivity
  have frac : 0≤(m:ℝ)/z*(B.card:ℝ) := by positivity
  have fixed := (mul_le_mul_of_nonneg_left (sub_le_sub_left cut 1) frac).trans raw
  have clear : (B.card:ℝ)*(1-η)*(m:ℝ) ≤ (r k m:ℝ)*z := (div_le_iff₀ zp).mp
    ((le_of_eq (by ring : (B.card:ℝ)*(1-η)*(m:ℝ)/z=(m:ℝ)/z*(B.card:ℝ)*(1-η))).trans fixed)
  have bound : (D:ℝ)*m≤η*n := by simpa [D] using boundary
  have positive : 0≤density k m := by unfold density; positivity
  have ed : 0<1-η := by linarith
  have b' : (B.card:ℝ)*(1-η)≤(1+η)*((n:ℝ)*density k m) := by
    unfold density
    rw [←mul_div_assoc,←mul_div_assoc]
    apply (le_div_iff₀ mp).mpr
    dsimp [z] at clear
    nlinarith only [clear,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (r k m))]
  have factor : 1+η ≤ (1+4*η)*(1-η) := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr eu)]
  apply (le_of_mul_le_mul_right _ ed)
  exact b'.trans ((mul_le_mul_of_nonneg_right factor (mul_nonneg nn.le positive)).trans_eq (by ring))

def gridExponent (K n : ℕ) := Nat.log 4 (K*(Nat.log 2 n+1))+1

theorem grid_step_range {K n : ℕ} (pos : 0<K) :
    let a := gridExponent K n
    K*(Nat.log 2 n+1)≤2^(2*a) ∧ 2^(2*a)≤4*(K*(Nat.log 2 n+1)) := by
  let s := K*(Nat.log 2 n+1)
  have sp : 0<s := by dsimp [s]; positivity
  have eq : 2^(2*gridExponent K n)=4^(Nat.log 4 s+1) := by rw [pow_mul]; rfl
  change s≤2^(2*gridExponent K n) ∧ 2^(2*gridExponent K n)≤4*s
  rw [eq]
  exact ⟨(Nat.lt_pow_succ_log_self (by decide : 1<4) _).le,by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 sp.ne')⟩

theorem exponent_large {K n : ℕ} (large : 4^8≤K) : 8≤gridExponent K n := by
  have bigger : K≤K*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h : 8≤Nat.log 4 (K*(Nat.log 2 n+1)) := Nat.le_log_of_pow_le (by decide) (large.trans bigger)
  unfold gridExponent
  omega

#print axioms near_grid
#print axioms grid_step_range
end Erdos142LargePrimes
