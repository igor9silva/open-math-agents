import Mathlib

/-! Simultaneous rotations of subsets of Z/101. Each block of 128 bits
represents one independent configuration. Padding, masks and shifts
cannot pass data from an adjacent block into an observed site. -/
namespace Erdos142Packed
set_option maxHeartbeats 2000000

def base : ℕ := 2^128

private def repeated : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+base*repeated n

private theorem geometric (n : ℕ) : repeated n*(base-1)+1=base^n := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated,pow_succ,←ih]
    generalize h : base-1=c
    have eq : c+1=base := by rw [←h];decide
    rw [←eq]
    ring

def units (n : ℕ) := (base^n-1)/(base-1)

private theorem units_eq (n : ℕ) : units n = repeated n := by
  unfold units
  rw [←geometric,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0<base-1)]

def position (j x : ℕ) := 128*j+x
def sample (W j x : ℕ) := W.testBit (position j x)

private theorem repeated_at {v : ℕ} (small : v<base) (n j x : ℕ) (inRow : j<n) (inSite : x<128) :
    sample (repeated n*v) j x = v.testBit x := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have shape : repeated (n+1)*v = 2^128*(repeated n*v)+v := by
      simp only [repeated,base]
      ring
    rw [sample,shape,Nat.testBit_two_pow_mul_add _ small]
    cases j with
    | zero => simp [position,inSite]
    | succ j =>
      have high : ¬ position (j+1) x < 128 := by unfold position;omega
      have off : position (j+1) x-128=position j x := by unfold position;omega
      rw [if_neg high,off]
      exact ih j (by omega)

theorem stamp_at {v : ℕ} (small : v<base) (n j x : ℕ) (inRow : j<n) (inSite : x<128) :
    sample (units n*v) j x = v.testBit x := by
  rw [units_eq]
  exact repeated_at small n j x inRow inSite

def fence (n k : ℕ) := units n*(2^k-1)

theorem fence_at (n k j x : ℕ) (width : k≤101) (inRow : j<n) (inSite : x<128) :
    sample (fence n k) j x = decide (x<k) := by
  have le : 2^k ≤ base := Nat.pow_le_pow_right (by decide) (show k ≤ 128 by omega)
  have nz := Nat.two_pow_pos k
  rw [fence,stamp_at (by omega) _ _ _ inRow inSite,Nat.testBit_two_pow_sub_one]

def rotate (n d W : ℕ) :=
  let low := fence n (101-d)
  ((W >>> d) &&& low) ||| ((W <<< (101-d)) &&& (fence n 101 ^^^ low))

theorem rotate_at (n d W j x : ℕ) (jump : d<101) (inRow : j<n) (site : x<101) :
    sample (rotate n d W) j x=sample W j ((x+d)%101) := by
  have a:=fence_at n (101-d) j x (by omega) inRow (by omega)
  have b:=fence_at n 101 j x (by omega) inRow (by omega)
  unfold sample at a b ⊢
  simp only [rotate,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,a,b,
    decide_eq_true site,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases small : x<101-d
  · have mod_ : (x+d)%101=x+d := Nat.mod_eq_of_lt (by omega)
    rw [mod_]
    simp [small]
    congr 1
    unfold position
    omega
  · have big : 101-d ≤ position j x := by unfold position;omega
    have eq : position j x - (101-d)=position j ((x+d)%101) := by unfold position;omega
    simp [small,big,eq]

#print axioms rotate_at
end Erdos142Packed
