import PlatoNoQuadradoPrimo

/-! Positive certificates for beating the two-digit plateau. The bit in position
a of a shifted intersection tests every term of the progression starting at a. -/
namespace Erdos142SparseWitness
open Finset Erdos142Seven Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

def kept (n mask : ℕ) := (Icc 1 n).filter fun x : ℕ => mask.testBit x
def runs (mask d : ℕ) : ℕ → ℕ
  | 0 => mask
  | j+1 => runs mask d j &&& (mask >>> ((j+1)*d))

theorem bit_of_run {mask a d : ℕ} (j : ℕ)
    (all : ∀ i ≤ j,mask.testBit (a+i*d) = true) : (runs mask d j).testBit a = true := by
  induction j with
  | zero => simpa [runs] using all 0 le_rfl
  | succ j ih =>
    simp only [runs,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    exact ⟨ih (fun i hi => all i (by omega)),by simpa [Nat.add_comm] using all (j+1) le_rfl⟩

def checked (k n mask : ℕ) : Bool :=
  (List.range ((n-1)/(k-1))).all fun j => runs mask (j+1) (k-1) == 0

theorem lower {k n mask v : ℕ} (hk : 1 < k) (cover : checked k n mask = true)
    (size : v ≤ (kept n mask).card) : v ≤ r k n := by
  apply size.trans
  apply ProgressionProduct.card_le_maxCard (filter_subset _ _)
  apply (free_iff hk _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_filter.mp (run (k-1) (by omega))).1).2
  have small : d ≤ (n-1)/(k-1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k-1),Nat.mul_comm]
    omega
  have none := List.all_eq_true.mp cover (d-1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq,show d-1+1=d by omega] at none
  have on := bit_of_run (a:=a) (mask:=mask) (d:=d) (k-1)
    (fun i hi => (mem_filter.mp (run i (by omega))).2)
  rw [none] at on
  simp at on

theorem upper_horizon {p n mask : ℕ} (prime : p.Prime) (hp : 3 ≤ p)
    (lo : start p ≤ n) (hi : n ≤ p^2) (cover : checked p n mask = true)
    (size : (p-1)^2+1 ≤ (kept n mask).card) : firstFailure p ≤ n := by
  exact (criterion prime hp lo hi).mpr (lower (by omega) cover size)

-- Missing points: 3, 5, 6, 7.
theorem horizon3 : firstFailure 3 ≤ 9 :=
  upper_horizon (mask:=790) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 3, 7, 9, 10, 11, 15, 20.
theorem horizon5 : firstFailure 5 ≤ 24 :=
  upper_horizon (mask:=32469366) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 3, 9, 11, 12, 15, 19, 26, 33, 40.
theorem horizon7 : firstFailure 7 ≤ 46 :=
  upper_horizon (mask:=139629319120374) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 10, 21, 32, 43, 46, 54, 65, 76, 87, 89, 93, 98, 103, 113.
theorem horizon11 : firstFailure 11 ≤ 115 :=
  upper_horizon (mask:=72681687224727270295152100416420862) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 12, 25, 38, 51, 56, 64, 77, 90, 103, 116, 129, 131, 142, 145, 148, 159.
theorem horizon13 : firstFailure 13 ≤ 161 :=
  upper_horizon (mask:=5114848738655380273738999802773343076119685885950) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 8, 21, 28, 35, 45, 56, 62, 79, 96, 109, 113, 130, 139, 147, 164, 176, 181, 198, 206, 215, 232, 249, 266.
theorem horizon17 : firstFailure 17 ≤ 280 :=
  upper_horizon (mask:=3885219212447446531089171118041170132819531590318762101936732436491155677853656284926) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 18, 37, 56, 75, 94, 113, 132, 151, 154, 170, 189, 208, 227, 229, 246, 265, 269, 284, 289, 303, 311, 322, 329, 347.
theorem horizon19 : firstFailure 19 ≤ 349 :=
  upper_horizon (mask:=2006810186817813890476791881215115015036548600802876237551677619782972655887552866604153725699110811205630) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

-- Missing points: 12, 31, 53, 58, 75, 81, 104, 119, 127, 140, 150, 173, 189, 196, 219, 242, 256, 265, 288, 311, 323, 334, 357, 377, 380, 403, 426, 449, 472, 495.
theorem horizon23 : firstFailure 23 ≤ 515 :=
  upper_horizon (mask:=214524824585612862507022612592578587491366095314982660066624690304729018576537369975705258211692197719821930820279744688245800225589561126199734090791383038) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms horizon11
#print axioms horizon23
end Erdos142SparseWitness
