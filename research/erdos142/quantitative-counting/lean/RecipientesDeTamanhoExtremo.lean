import PerfilDeTamanhosTipicos

/-! Pruning oversized containers to the exact extremal size. This supplies
one subexponential comparison factor for all activities, including activities
depending arbitrarily on the interval length. -/
namespace Erdos142SizeProfile
open Finset Filter Real Erdos142Seven Erdos142TwoRounds Erdos142MovingWindows
  Erdos142Counting Erdos142WeightedCounting Erdos142ContainerFamilies
set_option maxHeartbeats 1700000

theorem trim {k n N : ℕ} {C : Finset (Finset ℕ)} (cov : Covers k n C)
    (sub : ∀ B ∈ C, B ⊆ Icc 1 n) (cap : ∀ B ∈ C, B.card≤N) (rN : r k n≤N) :
    ∃ D : Finset (Finset ℕ), Covers k n D ∧ (∀ B ∈ D, B⊆Icc 1 n ∧ B.card≤r k n) ∧
      D.card ≤ C.card*N.choose (r k n) := by
  classical
  let R := r k n
  let shrink (V : Finset ℕ) := if R≤V.card then V.powersetCard R else {V}
  let D := C.biUnion shrink
  have covers : Covers k n D := by
    intro A ha
    obtain ⟨V,hV,inc⟩ := cov A ha
    by_cases large : R≤V.card
    · obtain ⟨inside,free⟩ := mem_family.mp ha
      obtain ⟨B,ab,bv,bc⟩ := exists_subsuperset_card_eq inc (ProgressionProduct.card_le_maxCard inside free) large
      exact ⟨B,mem_biUnion.mpr ⟨V,hV,by simpa only [shrink,if_pos large,mem_powersetCard] using And.intro bv bc⟩,ab⟩
    · exact ⟨V,mem_biUnion.mpr ⟨V,hV,by simp [shrink,large]⟩,inc⟩
  have sizes (B : Finset ℕ) (hb : B ∈ D) : B ⊆ Icc 1 n ∧ B.card≤R := by
    obtain ⟨V,hv,mem⟩ := mem_biUnion.mp hb
    by_cases large : R≤V.card
    · simp only [shrink,if_pos large,mem_powersetCard] at mem
      exact ⟨mem.1.trans (sub V hv),mem.2.le⟩
    · simp only [shrink,if_neg large,mem_singleton] at mem
      subst B
      exact ⟨sub V hv,by omega⟩
  have s (V : Finset ℕ) (hv : V ∈ C) : (shrink V).card ≤ N.choose R := by
    by_cases large : R≤V.card
    · simpa only [shrink,if_pos large,card_powersetCard] using Nat.choose_le_choose R (cap V hv)
    · simpa only [shrink,if_neg large,card_singleton] using (show 1≤N.choose R from Nat.choose_pos rN)
  refine ⟨D,covers,sizes,card_biUnion_le.trans ?_⟩
  simpa using sum_le_sum s

theorem exact_cover {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n) :
    Budget k n ((r k n:ℝ)*profileError k n) (r k n:ℝ) := by
  obtain ⟨C,cov,size,cnt⟩ := typical_cover hk data good
  let q := phase n
  let R := r k n
  let N := ⌊(1+8/(q:ℝ))*(R:ℝ)⌋₊
  have large : 8≤q := data.large
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have rN : R≤N := Nat.le_floor (by
    have h := mul_nonneg (show 0≤8/(q:ℝ) by positivity) (Nat.cast_nonneg (α:=ℝ) R)
    linarith only [h] : (R:ℝ) ≤ (1+8/(q:ℝ))*(R:ℝ))
  have b := excess_binomial large rN (Nat.floor_le (by positivity))
  obtain ⟨D,cover,each,counts⟩ := trim cov (fun B hb => (size B hb).1)
    (fun B hb => Nat.le_floor (size B hb).2) rN
  obtain ⟨A,ha,_⟩ := extremizer (n:=n) (by omega : 1<k)
  obtain ⟨V,hv,_⟩ := cov A ha
  obtain ⟨W,hw,_⟩ := cover A ha
  have cp : 0<(C.card:ℝ) := by exact_mod_cast card_pos.mpr (show C.Nonempty from ⟨V,hv⟩)
  have dp : 0<(D.card:ℝ) := by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨W,hw⟩)
  have np : 0<(N.choose R:ℝ) := by exact_mod_cast Nat.choose_pos rN
  have bound := log_le_log dp (by exact_mod_cast counts : (D.card:ℝ)≤(C.card:ℝ)*(N.choose R:ℝ))
  rw [log_mul cp.ne' np.ne'] at bound
  refine ⟨D,cover,fun B hb => ⟨(each B hb).1,by exact_mod_cast (each B hb).2⟩,?_⟩
  exact bound.trans ((add_le_add cnt b).trans_eq (by dsimp only [profileError,q,R]; ring))

theorem uniform_partition {k n : ℕ} (hk : 3≤k) (data : Ready k n) (good : ¬bad k 4 n)
    {w : ℝ} (hw : 0≤w) :
    (r k n:ℝ)*log (1+w) ≤ log (partition k n w) ∧
    log (partition k n w) ≤ (r k n:ℝ)*(log (1+w)+profileError k n) := by
  obtain ⟨C,cov,size,cnt⟩ := exact_cover hk data good
  have h := log_partition_bounds (by omega : 1<k) cov (fun B hb => (size B hb).2) hw
  exact ⟨h.1,h.2.trans ((add_le_add cnt le_rfl).trans_eq (by ring))⟩

#print axioms exact_cover
#print axioms uniform_partition
end Erdos142SizeProfile
