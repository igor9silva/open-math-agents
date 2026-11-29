import PerdaDeOrdemInversa

/-! Every simultaneously exact prefix witness has two specified omissions by 2k. -/
namespace Erdos142DoubleOmission
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness

def beforeSecond (k : ℕ) := if k%2=0 then 2*k-2 else 2*k-1
def firstSegment (k : ℕ) := Icc 1 (beforeSecond k) \ {k}

private theorem firstSegment_free {k : ℕ} (hk : 3≤k) :
    ((firstSegment k:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  have low := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at low
  have high := (mem_Icc.mp (mem_sdiff.mp (run (k-1) (by omega))).1).2
  have hB : beforeSecond k ≤ 2*k-1 := by unfold beforeSecond; split_ifs <;> omega
  have dsmall : d≤2 := by
    by_contra! bad
    have more := Nat.mul_le_mul_left (k-1) (show 3≤d by omega)
    omega
  have idx : ∃ i<k,a+i*d=k := by
    refine ⟨(k-a)/d,?_,?_⟩ <;> unfold beforeSecond at high <;> split_ifs at high <;> interval_cases d <;> omega
  obtain ⟨i,hi,eq⟩ := idx
  exact (mem_sdiff.mp (run i hi)).2 (mem_singleton.mpr eq)

theorem first_two {k : ℕ} (hk : 3≤k) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    (exactAt : ∀ n≤3*k,r k n=count A n) : k∉A ∧ beforeSecond k+1∉A := by
  classical
  have filled : prefixSet A (k-1)=Icc 1 (k-1) := by
    apply eq_of_subset_of_card_le (fun _ hx => mem_Icc.mpr (in_prefix.mp hx).1)
    have cap : k-1≤r k (k-1) := ProgressionProduct.full_short (by omega) (by omega)
    rw [exactAt _ (by omega)] at cap
    simpa [count] using cap
  have firstGap : k∉A := by
    intro taken
    apply (free_iff (by omega) _).mp free 1 1 (by decide)
    intro i hi
    by_cases eq : 1+i=k
    · simpa [one_mul,mul_one,eq] using taken
    · have earlier : 1+i∈prefixSet A (k-1) := by rw [filled]; exact mem_Icc.mpr ⟨by omega,by omega⟩
      simpa using (in_prefix.mp earlier).2
  have size : beforeSecond k ≤ 3*k := by unfold beforeSecond; split_ifs <;> omega
  have earlyEq : prefixSet A (beforeSecond k)=firstSegment k := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨loc,mem⟩ := in_prefix.mp hx
      exact mem_sdiff.mpr ⟨mem_Icc.mpr loc,fun h => firstGap ((mem_singleton.mp h) ▸ mem)⟩
    · have cap := ProgressionProduct.card_le_maxCard (S:=firstSegment k) sdiff_subset (firstSegment_free hk)
      change (firstSegment k).card≤r k (beforeSecond k) at cap
      simpa only [exactAt _ size,count] using cap
  have old (x : ℕ) (lo : 1≤x) (hi : x≤beforeSecond k) (ne : x≠k) : x∈A := by
    have h : x∈prefixSet A (beforeSecond k) := by rw [earlyEq]; exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,by simpa⟩
    exact (in_prefix.mp h).2
  let y := beforeSecond k+1
  have secondGap : y∉A := by
    intro taken
    by_cases even : k%2=0
    · have last : beforeSecond k=2*k-2 := by simp [beforeSecond,even]
      apply (free_iff (by omega) _).mp free 1 2 (by decide)
      intro i hi
      by_cases final : i=k-1
      · have eq : 1+i*2=y := by dsimp [y]; omega
        exact eq ▸ taken
      · exact old _ (by omega) (by omega) (by omega)
    · have last : beforeSecond k=2*k-1 := by simp [beforeSecond,even]
      apply (free_iff (by omega) _).mp free (k+1) 1 (by decide)
      intro i hi
      by_cases final : i=k-1
      · have eq : k+1+i*1=y := by dsimp [y]; omega
        exact eq ▸ taken
      · exact old _ (by omega) (by omega) (by omega)
  exact ⟨firstGap,secondGap⟩

#print axioms first_two
end Erdos142DoubleOmission
