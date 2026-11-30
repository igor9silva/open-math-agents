import ParametrosParaGanhosSimultaneos
import NumeroDeGruposAdaptativos

/-! Uniform additive surplus in a prime grid. For all sufficiently large
prime moduli p, an extra interval of length j<p buys at least the integer
part of j*bits(p)/(C*p) points, simultaneously for every length k≥p.
The constant C and the prime threshold are independent of all parameters. -/
namespace Erdos142Adaptive
open Erdos142PrimeRigidity Erdos142Seven
set_option maxHeartbeats 2600000

theorem simultaneous_gains : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    ∀ k ≥ p, ∀ j < p, ∀ m : ℕ, C*m*p ≤ j*bits p →
    (k-1)*(p-1)+m ≤ r k ((k-1)*p+j) := by
  obtain ⟨c,c1,few⟩:=count_groups
  let L₀:=max 8192 (64*c)
  refine ⟨256*c,2^L₀,by omega,fun p threshold prime k pk j jp m allowed => ?_⟩
  let L:=bits p
  let B:=16*c
  let K:=L/B
  let s:=p/K
  have exp:= (Nat.le_log2 prime.ne_zero).mpr threshold
  have high : L₀ ≤ L := exp.trans (Nat.le_succ _)
  have big : 8192 ≤ L := (le_max_left ..).trans high
  have lo : 64*c ≤ L := (le_max_right ..).trans high
  have lp : L ≤ p := (Nat.log2_lt prime.ne_zero).mpr Nat.lt_two_pow_self
  have nonzero : 0 < L := Nat.zero_lt_succ _
  have bpos : 0 < B := by dsimp only [B];omega
  have K4 : 4 ≤ K := (Nat.le_div_iff_mul_le bpos).mpr (by dsimp only [B];omega)
  have height : K ≤ L := Nat.div_le_self ..
  have scale : K*B ≤ L := Nat.div_mul_le_self ..
  have highK : L ≤ 2*B*K := double_floor bpos (by dsimp only [B];omega)
  have kpos : 0 < K := by omega
  have Kp:=height.trans lp
  have s1 : 1 ≤ s := (Nat.le_div_iff_mul_le kpos).mpr (by simpa only [one_mul] using Kp)
  have floorS : p ≤ 2*K*s := double_floor kpos Kp
  have sK : s*K ≤ p := Nat.div_mul_le_self ..
  have bound : (8*s)*L ≤ (256*c)*p := calc
    _ ≤ (8*s)*(2*B*K) := Nat.mul_le_mul_left _ highK
    _ = (256*c)*(s*K) := by dsimp only [B];ring
    _ ≤ _ := Nat.mul_le_mul_left _ sK
  have area : m*(8*s) ≤ j := by
    apply Nat.le_of_mul_le_mul_right (c:=L) _ nonzero
    calc
      _ = m*((8*s)*L) := Nat.mul_assoc ..
      _ ≤ m*((256*c)*p) := Nat.mul_le_mul_left _ bound
      _ = 256*c*m*p := by ring
      _ ≤ _ := allowed
  have mk : m ≤ K := by
    have lim : (8*m)*s ≤ (2*K)*s := by
      rw [show 8*m*s=m*(8*s) by ring];exact area.trans (jp.le.trans floorS)
    have v:=Nat.le_of_mul_le_mul_right lim s1
    omega
  have count := few p L big lp (show p ≤ 2^L from Nat.lt_log2_self.le)
  let U:=labels p (adaptiveLabel p L)
  have cheaply : U.card*K ≤ p := by
    apply Nat.le_of_mul_le_mul_right (c:=c) _ c1
    have cB : c ≤ B := by dsimp only [B];omega
    calc
      _ = (K*c)*U.card := by ring
      _ ≤ (K*B)*U.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cB)
      _ ≤ L*U.card := Nat.mul_le_mul_right _ scale
      _ ≤ c*p := count
      _ = _ := Nat.mul_comm ..
  exact gain_at_scale prime pk big K4 height mk jp area ((Nat.le_div_iff_mul_le kpos).mpr cheaply)

/-- A pointwise lower bound across an entire extra row of the grid. -/
theorem gain_profile : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    ∀ k ≥ p, ∀ j < p,
    (k-1)*(p-1)+j*bits p/(C*p) ≤ r k ((k-1)*p+j) := by
  obtain ⟨C,P,C1,gain⟩:=simultaneous_gains
  refine ⟨C,P,C1,fun p hp prime k pk j jp => gain p hp prime k pk j jp _ ?_⟩
  have paid:=Nat.div_mul_le_self (j*bits p) (C*p)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using paid

/-- Any fixed positive fraction of the added row permits a gain at least
proportional to the bit length, with a single constant for all fractions. -/
theorem logarithmic_gain_at_fraction : ∃ C P : ℕ, 1 ≤ C ∧ ∀ p ≥ P, p.Prime →
    ∀ k ≥ p, ∀ R : ℕ, 2 ≤ R → R ≤ p →
    (k-1)*(p-1)+bits p/(C*R) ≤ r k ((k-1)*p+p/R) := by
  obtain ⟨C,P,C1,gain⟩:=simultaneous_gains
  refine ⟨2*C,P,by omega,fun p hp prime k pk R R2 Rp => ?_⟩
  let m:=bits p/(2*C*R)
  let j:=p/R
  have raw : m*(2*C*R) ≤ bits p := Nat.div_mul_le_self ..
  have cmp:=double_floor (by omega : 0 < R) Rp
  have area : C*m*p ≤ j*bits p := calc
    _ ≤ C*m*(2*R*j) := Nat.mul_le_mul_left _ cmp
    _ = j*(m*(2*C*R)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ raw
  exact gain p hp prime k pk j (Nat.div_lt_self prime.pos (by omega)) m area

#print axioms simultaneous_gains
#print axioms gain_profile
#print axioms logarithmic_gain_at_fraction
end Erdos142Adaptive
