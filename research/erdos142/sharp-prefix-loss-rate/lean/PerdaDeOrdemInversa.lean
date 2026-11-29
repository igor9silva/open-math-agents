import TresLacunasDePassoCurto

namespace Erdos142ThreeHoles
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness Erdos142ScaleLoss
set_option maxHeartbeats 2800000

private theorem gap_in_class {k : ℕ} (hk : 1<k) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    (b : ℕ) (lo : 1≤b) (hi : b≤3) : ∃ x∈Icc 1 (3*k),x∉A ∧ x%3=b%3 := by
  have absent := (free_iff hk _).mp free b 3 (by decide)
  push Not at absent
  obtain ⟨i,small,missing⟩ := absent
  exact ⟨b+i*3,mem_Icc.mpr ⟨by omega,by omega⟩,missing,by omega⟩

theorem shortfall {k : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4)
    {A : Set ℕ} (free : A.IsAPOfLengthFree k) : ∃ n≤3*k,count A n<r k n := by
  classical
  by_contra! perfect
  have exactAt (n : ℕ) (hn : n≤3*k) : r k n=count A n :=
    le_antisymm (perfect n hn) (free_count_le free n)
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
  have size : earlierEnd k ≤ 3*k := by unfold earlierEnd; split_ifs <;> omega
  have earlyEq : prefixSet A (earlierEnd k)=early k := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨loc,mem⟩ := in_prefix.mp hx
      exact mem_sdiff.mpr ⟨mem_Icc.mpr loc,fun h => firstGap ((mem_singleton.mp h) ▸ mem)⟩
    · have cap := ProgressionProduct.card_le_maxCard (S:=early k) sdiff_subset (early_free hk mode)
      change (early k).card≤r k (earlierEnd k) at cap
      simpa only [exactAt _ size,count] using cap
  have old (x : ℕ) (lo : 1≤x) (hi : x≤earlierEnd k) (ne : x≠k) : x∈A := by
    have h : x∈prefixSet A (earlierEnd k) := by rw [earlyEq]; exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,by simpa⟩
    exact (in_prefix.mp h).2
  let y := earlierEnd k+1
  have secondGap : y∉A := by
    intro taken
    by_cases even : k%6=4
    · have last : earlierEnd k=2*k-2 := by simp [earlierEnd,even]
      apply (free_iff (by omega) _).mp free 1 2 (by decide)
      intro i hi
      by_cases final : i=k-1
      · have eq : 1+i*2=y := by dsimp [y]; omega
        exact eq ▸ taken
      · exact old _ (by omega) (by omega) (by omega)
    · have last : earlierEnd k=2*k-1 := by simp [earlierEnd,even]
      apply (free_iff (by omega) _).mp free (k+1) 1 (by decide)
      intro i hi
      by_cases final : i=k-1
      · have eq : k+1+i*1=y := by dsimp [y]; omega
        exact eq ▸ taken
      · exact old _ (by omega) (by omega) (by omega)
  let b := if k%6=4 then 2 else 1
  have br : 1≤b ∧ b+1≤3 := by dsimp [b]; split_ifs <;> omega
  obtain ⟨x,locx,outx,rx⟩ := gap_in_class (by omega) free b br.1 (by omega)
  obtain ⟨z,locz,outz,rz⟩ := gap_in_class (by omega) free (b+1) (by omega) br.2
  have distinct : k≠y ∧ k≠x ∧ k≠z ∧ y≠x ∧ y≠z ∧ x≠z := by
    dsimp [y,earlierEnd,b] at rx rz ⊢
    rcases mode with odd|even <;> split_ifs at * <;> omega
  obtain ⟨ky,kx,kz,yx,yz,xz⟩ := distinct
  have four : ({k,y,x,z}:Finset ℕ).card=4 := by simp [ky,kx,kz,yx,yz,xz]
  let I := Icc 1 (3*k)
  let S := prefixSet A (3*k)
  have room : S⊆I := fun _ hx => mem_Icc.mpr (in_prefix.mp hx).1
  have hole {q : ℕ} (loc : q∈I) (missing : q∉A) : q∈I\S :=
    mem_sdiff.mpr ⟨loc,fun hx => missing (in_prefix.mp hx).2⟩
  have fourHoles : ({k,y,x,z}:Finset ℕ)⊆I\S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    have yl : y≤3*k := by dsimp [y,earlierEnd]; split_ifs <;> omega
    exact ⟨hole (mem_Icc.mpr ⟨by omega,by omega⟩) firstGap,
      hole (mem_Icc.mpr ⟨by dsimp [y]; omega,yl⟩) secondGap,hole locx outx,hole locz outz⟩
  have diff := card_le_card fourHoles
  rw [four] at diff
  have total : (I\S).card+S.card=3*k := by simpa [I] using card_sdiff_add_card_eq_card room
  have competitor := interval_lower hk mode
  rw [exactAt _ le_rfl] at competitor
  change 3*k-3≤S.card at competitor
  omega

theorem composite_class_gap {k : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4) :
    1+1/(3*(k:ℝ)) ≤ bestFactor k := by
  obtain ⟨A,_,free,bound⟩ := (best_is_attained (k:=k) (by omega)).1
  obtain ⟨n,hn,miss⟩ := shortfall hk mode free
  have gap : (count A n:ℝ)+1≤r k n := by exact_mod_cast (show count A n+1≤r k n by omega)
  have room : (count A n:ℝ)≤3*k := by exact_mod_cast (free_count_le free n).trans ((interval_cap k n).trans hn)
  have nz := sub_nonneg.mpr (best_range (k:=k) (by omega)).1
  have needed : (1:ℝ)≤(bestFactor k-1)*count A n := by nlinarith only [gap,bound n]
  have ratio := (div_le_iff₀ (by positivity : (0:ℝ)<3*k)).mpr (needed.trans (mul_le_mul_of_nonneg_left room nz))
  linarith only [ratio]

theorem uniform_upper_rate {k : ℕ} (hk : 8≤k) : (bestFactor k-1)*((k:ℝ)-7) ≤ 5 := by
  let m := (k-3)/5
  have hm : 1 ≤ m := by dsimp [m]; omega
  have length : 2*(5*m/2+1)+1≤k := by dsimp [m]; omega
  have pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have upper := (le_div_iff₀ pos).mp (best_le_ratio hm length)
  have km : k≤5*m+7 := by dsimp [m]; omega
  have room : (k:ℝ)≤5*m+7 := by exact_mod_cast km
  have compare := mul_le_mul_of_nonneg_left (show (k:ℝ)-7≤5*m by linarith only [room]) (sub_nonneg.mpr (best_range (k:=k) (by omega)).1)
  nlinarith only [upper,compare]

#print axioms composite_class_gap
#print axioms uniform_upper_rate
end Erdos142ThreeHoles
