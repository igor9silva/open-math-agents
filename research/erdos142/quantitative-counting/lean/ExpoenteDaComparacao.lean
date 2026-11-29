import PrecisaoDaGradeDiadica
import RecipientesDeCustoSubexponencial

/-! A finite power-law version of near-scale sharp counting. In terms of
u=(1+floor(log2 n))*m/n, every exponent strictly below 1/(k+1) is
accessible by increasing the fixed integer parameter L. -/
namespace Erdos142NearScale
open Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142CountingTransfer
  Erdos142ContainerFamilies Erdos142AllLengthContainers Erdos142DyadicGrid
  Erdos142RepeatedGrids Erdos142TwoRounds
set_option maxHeartbeats 2300000

def threshold (k L : ℕ) : ℕ :=
  max (8192*k*L) (max (64*(1+256*k^2)) (32*(1+512*k^2*(L+1))))

theorem square_le_two_pow {s : ℕ} (h : 4≤ s) : s^2≤2^s := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 4+(i+1)=(4+i)+1 by omega,pow_succ (2:ℕ) (4+i)]
    nlinarith only [ih,Nat.zero_le i,Nat.zero_le (i^2)]

theorem power_budget {k L s n m : ℕ} (hk : 3≤k) (lp : 0<L) (large : threshold k L≤ s)
    (hn : 0<n) (hm : 0 < m)
    (room : 2^(18+64*((k+1)*L+(k-1))*s)*levelPlus n*m≤n) :
    let b := 64*L*s
    Budget k n (2*rate b*(r k n:ℝ)) ((1+4*rate b)*((n:ℝ)*density k m)) := by
  let b := 64*L*s
  let h := 64*(L+1)*s
  have av : 8192*k*L≤ s := (le_max_left ..).trans large
  have c₀ : 64*(1+256*k^2)≤ s := ((le_max_left ..).trans (le_max_right ..)).trans large
  have c₁ : 32*(1+512*k^2*(L+1))≤ s := ((le_max_right ..).trans (le_max_right ..)).trans large
  have ks : 128*k≤ s := calc
      _ ≤ 8192*k := by omega
      _ ≤ 8192*k*L := Nat.le_mul_of_pos_right _ lp
      _ ≤ _ := av
  have sp : 4≤ s := by omega
  have bs : s≤b := by dsimp [b]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right s (show 1≤64*L by omega)
  have bbig := ks.trans bs
  have sq : 128*k*b≤ s^2 := by
    dsimp [b]; rw [show 128*k*(64*L*s)=(8192*k*L)*s by ring,pow_two]
    exact Nat.mul_le_mul_right _ av
  have prev := square_envelope hk hn bbig sq
  let u := 2*(L+1)*s
  have hu : h=32*u := by dsimp [h,u]; ring
  have su : s≤u := by dsimp [u]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right s (show 1≤2*(L+1) by omega)
  have small : rate h≤1/(8*(k:ℝ)^2) := hu ▸ allowed_rate hk (ks.trans su)
  have e : 18+2*b+h*(k-1)=18+64*((k+1)*L+(k-1))*s := by
    have e : k+1=(k-1)+2 := by omega
    dsimp [b,h]; rw [e]; ring
  have final := refine_at_precision (by omega : 1<k) hn hm (by omega : 0<b) prev small (e ▸ room)
  apply enlarge final _ le_rfl
  have cp : coefficient k ≤ (2:ℝ)^s := by
    unfold coefficient
    exact_mod_cast c₀.trans (Nat.lt_two_pow_self.le)
  have h₁ : 32*(1+8*k^2*h)≤2^s := calc
    _ ≤ (32*(1+512*k^2*(L+1)))*s := by
      dsimp [h]; nlinarith only [sp]
    _ ≤ s*s := Nat.mul_le_mul_right _ c₁
    _ ≤ 2^s := by simpa only [pow_two] using square_le_two_pow sp
  have h₂ : 32*(1+8*(k:ℝ)^2*(h:ℝ))≤(2:ℝ)^s := by exact_mod_cast h₁
  have p₀ : (2:ℝ)^s≤(2:ℝ)^(3*b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have first : coefficient k*rate (4*b)≤rate b := calc
    _ ≤ (2:ℝ)^(3*b)*rate (4*b) := mul_le_mul_of_nonneg_right (cp.trans p₀) (by dsimp [rate]; positivity)
    _ = rate b := by rw [show 4*b=3*b+b by ring,rate,rate,pow_add]; field_simp
  have de : h=b+64*s := by dsimp [h,b]; ring
  have p₁ : (2:ℝ)^s*(2:ℝ)^(8*s)≤(2:ℝ)^(64*s) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have cost : 32*(2:ℝ)^(8*s)*rate h*(1+8*(k:ℝ)^2*h)≤rate b := by
    have lim := (mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤(2:ℝ)^(8*s))).trans p₁
    calc
      _ = (32*(1+8*(k:ℝ)^2*h)*(2:ℝ)^(8*s))*rate h := by ring
      _ ≤ (2:ℝ)^(64*s)*rate h := mul_le_mul_of_nonneg_right lim (by dsimp [rate]; positivity)
      _ = rate b := by rw [de,rate,rate,pow_add]; field_simp
  have sum := add_le_add first cost
  have bound := mul_le_mul_of_nonneg_right sum (Nat.cast_nonneg (α:=ℝ) (r k n))
  dsimp only [bill]
  nlinarith only [bound]

#print axioms power_budget
end Erdos142NearScale
