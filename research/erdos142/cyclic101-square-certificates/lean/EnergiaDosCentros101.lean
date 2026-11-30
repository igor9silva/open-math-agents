import MetadeDensaModulo101

/-! The full second moment over translation centers. The two counts at
a center use the nonzero squares and nonsquares, respectively. -/
namespace Erdos142Centers
open Finset Erdos142DenseHalves
set_option maxHeartbeats 3000000
set_option maxRecDepth 140000

def signed (x : K) : ℤ :=
  if x=0 then 0 else if (0x1391b7f0d30552a832c3fb6272:ℕ).testBit x.val then 1 else -1
def indicator (S : Finset K) (x : K) : ℤ := if x∈S then 1 else 0
def positive (A : Finset K) (t : K) : ℤ := ∑ a∈A,indicator half (t-a)
def negative (A : Finset K) (t : K) : ℤ := ∑ a∈A,indicator other (t-a)
def bias (A : Finset K) (t : K) := ∑ a∈A,signed (t-a)
def peak (A : Finset K) (t : K) := max (positive A t) (negative A t)

private theorem digit : ∀x : K,indicator half x-indicator other x=signed x ∧
    indicator half x+indicator other x=1-(if x=0 then 1 else 0 : ℤ) := by decide +kernel
private theorem correlation : ∀d : K,
    (∑ x : K,signed x*signed (x+d)) = if d=0 then (100:ℤ) else -1 := by decide +kernel

private theorem shifted (a b : K) : (∑ t : K,signed (t-a)*signed (t-b))=
    if a=b then (100:ℤ) else -1 := by
  let f (x : K) := signed x*signed (x+(a-b))
  have shift:=Equiv.sum_comp (Equiv.addRight (-a)) f
  have equiv (t : K) : f ((Equiv.addRight (-a)) t)=signed (t-a)*signed (t-b) := by
    simp only [f,Equiv.coe_addRight,←sub_eq_add_neg]
    rw [show t-a+(a-b)=t-b by abel]
  simp_rw [equiv] at shift
  exact shift.trans (by simpa only [f,sub_eq_zero] using correlation (a-b))

theorem sum_indicators (S : Finset K) : (∑ t : K,indicator S t)=S.card := by simp [indicator]

theorem difference (A : Finset K) (t : K) : positive A t-negative A t=bias A t := by
  simp only [positive,negative,bias,←sum_sub_distrib,(digit _).1]

theorem sizes (A : Finset K) (t : K) : positive A t+negative A t=(A.card:ℤ)-indicator A t := by
  simp only [positive,negative,←sum_add_distrib,(digit _).2,sub_eq_zero,sum_sub_distrib]
  simp [indicator]

/-- Parseval's identity for the quadratic character applied to an indicator. -/
theorem energy (A : Finset K) : (∑t : K,(bias A t)^2)=(A.card:ℤ)*(101-A.card) := by
  have per (a : K) (ha : a∈A) :
      (∑ b∈A,if a=b then (100:ℤ) else -1)=101-A.card := by
    calc
      _ = ∑ b∈A, ((if b=a then 101 else 0 : ℤ)-1) := by
        apply sum_congr rfl
        intro b _
        by_cases e : a=b <;> simp [e,Ne.symm]
      _ = _ := by simp [sum_sub_distrib,ha]
  calc
    _ = ∑a∈A,∑b∈A,∑t : K,signed (t-a)*signed (t-b) := by
      simp_rw [pow_two,bias,Finset.sum_mul,Finset.mul_sum]
      rw [sum_comm (s:=(univ:Finset K)) (t:=A)]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑a∈A,(101-(A.card:ℤ)) := by
      simp_rw [shifted]
      exact sum_congr rfl per
    _ = _ := by simp;ring

#print axioms energy
end Erdos142Centers
