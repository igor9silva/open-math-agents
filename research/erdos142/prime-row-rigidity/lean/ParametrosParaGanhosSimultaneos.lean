import GanhoComFaixasAdaptativas
import CustoQuadraticoDasGuardas
import EncaixeDosGruposAdaptativos

/-! All centers use the same family of divisibility labels. One band
of width 8 floor(p/K) per center suffices, uniformly in the length k. -/
namespace Erdos142Adaptive
open Erdos142ManyCenters Erdos142Seven Erdos142PrimeRigidity
set_option maxHeartbeats 2500000

theorem gain_at_scale {p k j m K : ℕ} (prime : p.Prime) (pk : p ≤ k)
    (big : 8192 ≤ bits p) (K4 : 4 ≤ K) (height : K ≤ bits p) (mk : m ≤ K)
    (jp : j < p) (area : m*(8*(p/K)) ≤ j)
    (count : (labels p (adaptiveLabel p (bits p))).card ≤ p/K) :
    (k-1)*(p-1)+m ≤ r k ((k-1)*p+j) := by
  let L:=bits p
  let Q:=stretchBound L
  let s:=p/K
  let h:=p/(4*Q)
  let D:=2*m*K+1
  let E:=Q*(2*K)*(8*Q)^2
  have lp : L ≤ p := (Nat.log2_lt prime.ne_zero).mpr Nat.lt_two_pow_self
  have Kpos : 0 < K := by omega
  have Kp:=height.trans lp
  have Q1 : 0 < Q := Nat.two_pow_pos _
  have room:=stretch_allowance prime.pos big (by omega : 1 ≤ K) height
  change 4*Q+1 ≤ p ∧ 16*K*(3+256*K*Q^4) ≤ p at room
  have paid : E*Q ≤ s := by
    apply (Nat.le_div_iff_mul_le Kpos).mpr
    have cost := room.2
    dsimp only [E]
    nlinarith only [cost,Nat.zero_le (K^2*Q^4),Nat.zero_le K]
  have budget : D^2 ≤ s := (Nat.le_div_iff_mul_le Kpos).mpr (guards_fit prime.pos big mk height)
  have mD : m ≤ D := by
    have mK:=Nat.le_mul_of_pos_right m Kpos
    dsimp only [D];nlinarith only [mK,Nat.zero_le (m*K)]
  have msmall : m ≤ s := mD.trans ((show D ≤ D^2 by rw [pow_two];apply Nat.le_mul_self).trans budget)
  have s1 : 1 ≤ s := (Nat.le_div_iff_mul_le Kpos).mpr (by simpa only [one_mul] using Kp)
  have sK : s*K ≤ p := Nat.div_mul_le_self ..
  have s4 := (Nat.mul_le_mul_left s K4).trans sK
  have floorS : p ≤ 2*K*s := double_floor Kpos Kp
  have floorH : p ≤ 8*Q*h := by
    simpa only [show 2*(4*Q)=8*Q by ring,h] using
      double_floor (show 0 < 4*Q by omega) (show 4*Q ≤ p by omega)
  have h1 : 1 ≤ h := (Nat.le_div_iff_mul_le (show 0 < 4*Q by omega)).mpr (by omega)
  have hp : h < p := Nat.div_lt_self prime.pos (by omega)
  have hQ : h*(4*Q) ≤ p := Nat.div_mul_le_self ..
  have twice : 2*(2*h*Q) ≤ p := by nlinarith only [hQ]
  have short : 2*h*Q ≤ p-1-s := by omega
  have cap : Q*p^3 ≤ E*s*h^2 := calc
    _ = Q*(p*p*p) := by ring
    _ ≤ Q*((2*K*s)*(8*Q*h)*(8*Q*h)) := Nat.mul_le_mul_left Q (Nat.mul_le_mul (Nat.mul_le_mul floorS floorH) floorH)
    _ = E*s*h^2 := by dsimp only [E];ring
  have strict := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self E) s1) (show 0 < h^2 by positivity)
  have next:=Nat.mul_le_mul_left m floorS
  have forward : m*p ≤ s*(D+1) := by dsimp only [D];nlinarith only [next,Nat.zero_le s]
  have small : L/2048 < p := by omega
  change (labels p (adaptiveLabel p L)).card ≤ s at count
  have size : s+(labels p (adaptiveLabel p L)).card+E*Q < 4*s := by omega
  exact adaptive_gain prime pk (actual_grouping prime small) jp msmall (by omega) budget area
    (by dsimp only [D];omega) forward hp short size (cap.trans_lt strict)

#print axioms gain_at_scale
end Erdos142Adaptive
