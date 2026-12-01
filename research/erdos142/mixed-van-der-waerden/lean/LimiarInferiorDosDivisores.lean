import DivisoresEmPotenciaNatural

/-! An explicit integral cutoff for the divisor inequality forced by a
putative transversal. No asymptotic estimate on the divisor function is used. -/
namespace Erdos142PrimeRigidity
open Finset
set_option maxHeartbeats 2200000

theorem scale_below_tower (j : ℕ) (hj : 1 ≤ j) :
    2*divisorFee (8*(j+1))*(160*j*16^j)^8 < 2^(2^(64*(j+1))) := by
  let m := 8*(j+1)
  have hm : 16 ≤ m := by dsimp [m]; omega
  have small : 2*m ≤ 2^m := by
    have h := Nat.lt_two_pow_self (n:=m-1)
    have eq : 2^m = 2^(m-1)*2 := by rw [←pow_succ]; congr 1
    omega
  have oneExp : m ≤ 2^m := by omega
  have fee : divisorFee m ≤ 2^(2^(3*m)) := by
    calc
      _ ≤ (2^m)^(m*2^m) := Nat.pow_le_pow_left small _
      _ = 2^(m*(m*2^m)) := (pow_mul ..).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        calc
          _ ≤ (2^m)*(2^m*2^m) := Nat.mul_le_mul oneExp (Nat.mul_le_mul_right _ oneExp)
          _ = 2^(3*m) := by rw [←pow_add,←pow_add]; congr 1; omega
  have amp : 160*j*16^j ≤ 2^(8+5*j) := by
    calc
      _ ≤ (2^8)*(2^j)*(2^4)^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self.le))
      _ = _ := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; omega
  have other : 1+8*(8+5*j) ≤ 2^(3*m) := by
    have z := Nat.two_mul_sq_add_one_le_two_pow_two_mul m
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (show 2*m ≤ 3*m by omega)
    dsimp only [m] at *
    nlinarith only [z,h,hj,Nat.zero_le (j*j)]
  change 2*divisorFee m*(160*j*16^j)^8 < _
  calc
    _ ≤ 2*(2^(2^(3*m)))*(2^(8+5*j))^8 := Nat.mul_le_mul (Nat.mul_le_mul_left _ fee) (Nat.pow_le_pow_left amp _)
    _ = 2^(1+2^(3*m)+8*(8+5*j)) := by
      rw [←pow_mul,show 2*2^(2^(3*m))=2^(1+2^(3*m)) by rw [pow_add];simp,←pow_add];congr 1;ring
    _ ≤ 2^(2^(3*m+1)) := by
      apply Nat.pow_le_pow_right (by decide); rw [pow_succ];omega
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide);apply Nat.pow_lt_pow_right (by decide);dsimp [m];omega

theorem divisor_obstruction_cutoff {p j t T : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) (jt : j ≤ t)
    (root : t^2 ≤ 4*p) (tp : 1 ≤ T) (hT : T^(8*(j+1)) ≤ divisorFee (8*(j+1))*(2*p^2))
    (cost : p-1 ≤ T*(8*(T+1))^j*(8*j*(t+j+1)+2*j+2)) :
    p < 2^(2^(64*(j+1))) := by
  let A := 80*j*16^j
  let V := T^(j+1)
  have bracket : 8*j*(t+j+1)+2*j+2 ≤ 40*j*t := by
    have j2 := Nat.mul_le_mul_left j jt
    have jt' := Nat.mul_le_mul_left j (show 1 ≤ t by omega)
    nlinarith only [j2,jt',hj]
  have base : 8*(T+1) ≤ 16*T := by omega
  have small : p-1 ≤ T*(16*T)^j*(40*j*t) := cost.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)) bracket)
  have bound : p ≤ A*t*V := by
    rw [mul_pow] at small
    have twice : p ≤ 2*(p-1) := by omega
    dsimp only [A,V]; rw [pow_succ]
    nlinarith only [twice,small]
  have sq := Nat.pow_le_pow_left bound 2
  have rr := Nat.mul_le_mul_left (A^2*V^2) root
  have cancel : p ≤ 4*A^2*V^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=p)
    · nlinarith only [sq,rr]
    · omega
  have fourth := Nat.pow_le_pow_left cancel 4
  have fourth' : p^4 ≤ (2*A)^8*T^(8*(j+1)) := by
    convert fourth using 1
    rw [show 8*(j+1)=(j+1)*8 by omega,pow_mul]; change (2*A)^8*V^8=(4*A^2*V^2)^4; ring
  have big := fourth'.trans (Nat.mul_le_mul_left _ hT)
  have reduced : p^2 ≤ 2*divisorFee (8*(j+1))*(160*j*16^j)^8 := by
    apply Nat.le_of_mul_le_mul_right (c:=p^2)
    · calc
        p^2*p^2 = p^4 := by ring
        _ ≤ (2*A)^8*(divisorFee (8*(j+1))*(2*p^2)) := big
        _ = _ := by rw [show 2*A=160*j*16^j by dsimp only [A];ring];ring
    · positivity
  exact lt_of_le_of_lt ((Nat.le_mul_self p).trans (by simpa [pow_two] using reduced)) (scale_below_tower j hj)

/-- At and above the stated double exponential cutoff the necessary cost
inequality cannot be paid, using the actual maximum of the divisor function. -/
theorem impossible_cost {p j : ℕ} (hj : 1 ≤ j) (large : 2^(2^(64*(j+1))) ≤ p) :
    let t := p.sqrt+1
    let T := divisorBound (2*p^2)
    ¬(p-1 ≤ T*(8*(T+1))^j*(8*j*(t+j+1)+2*j+2)) := by
  dsimp only
  have expgrow (u : ℕ) : u ≤ 2^u := Nat.lt_two_pow_self.le
  have hp : 2 ≤ p := by have := expgrow (64*(j+1));have := expgrow (2^(64*(j+1)));omega
  have j2 : j*j ≤ p := by
    calc
      _ ≤ (2^j)*(2^j) := Nat.mul_le_mul (expgrow j) (expgrow j)
      _ = 2^(j+j) := (pow_add ..).symm
      _ ≤ 2^(2^(64*(j+1))) := Nat.pow_le_pow_right (by decide) (by have := expgrow (64*(j+1));omega)
      _ ≤ _ := large
  have sqpos : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have double_ : p.sqrt+1 ≤ 2*p.sqrt := by omega
  have root : (p.sqrt+1)^2 ≤ 4*p := by
    have z := Nat.pow_le_pow_left double_ 2
    nlinarith only [z,Nat.sqrt_le p]
  have tp : 1 ≤ divisorBound (2*p^2) := by
    have hz := Finset.le_sup (s:=Icc 1 (2*p^2)) (f:=fun n : ℕ => n.divisors.card) (b:=1) (mem_Icc.mpr ⟨le_rfl,by nlinarith only [hp,Nat.le_mul_self p]⟩)
    simpa [divisorBound] using hz
  intro cost
  exact (Nat.not_lt_of_ge large) (divisor_obstruction_cutoff hp hj ((Nat.le_sqrt.mpr j2).trans (by omega)) root tp (maximum_divisor_power (by omega)) cost)

#print axioms impossible_cost
end Erdos142PrimeRigidity
