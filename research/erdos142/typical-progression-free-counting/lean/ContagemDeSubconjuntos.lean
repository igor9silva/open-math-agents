import RegularidadeQuintas

/-! Finite estimates for counting progression-free subsets through containers.
The extremal function is the one in FormalConjecturesForMathlib. -/
namespace Erdos142Counting
open Finset Real Erdos142Seven
open scoped BigOperators
set_option maxHeartbeats 1500000

noncomputable def family (k n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 n).powerset.filter (fun A : Finset ℕ => (A : Set ℕ).IsAPOfLengthFree k)

theorem mem_family {k n : ℕ} {A : Finset ℕ} :
    A ∈ family k n ↔ A ⊆ Icc 1 n ∧ (A : Set ℕ).IsAPOfLengthFree k := by
  classical
  simp [family]

theorem extremizer {k : ℕ} (hk : 1 < k) (n : ℕ) :
    ∃ A ∈ family k n, A.card = r k n := by
  let sizes := {Finset.card A | (A : Finset ℕ) (_ : A ⊆ Icc 1 n) (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have nonempty : sizes.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    apply (free_iff hk _).mpr
    intro a d hd ha
    simpa using ha 0 (by omega)
  have bounded : BddAbove sizes := by
    refine ⟨(Icc 1 n : Finset ℕ).card, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    exact card_le_card hA
  obtain ⟨A, inside, free, card⟩ := Nat.sSup_mem nonempty bounded
  exact ⟨A, mem_family.mpr ⟨inside, free⟩, card⟩

theorem count_lower {k : ℕ} (hk : 1 < k) (n : ℕ) :
    2^(r k n) ≤ (family k n).card := by
  obtain ⟨A,hA,size⟩ := extremizer hk n
  obtain ⟨inside,free⟩ := mem_family.mp hA
  have sub : A.powerset ⊆ family k n := by
    intro B hB
    have inc := mem_powerset.mp hB
    exact mem_family.mpr ⟨inc.trans inside, fun t h => free t (h.trans (by exact_mod_cast inc))⟩
  simpa [size] using card_le_card sub

def Covers (k n : ℕ) (C : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ family k n, ∃ B ∈ C, A ⊆ B

theorem union_bound {k n : ℕ} {C : Finset (Finset ℕ)} (cover : Covers k n C) :
    (family k n).card ≤ ∑ B ∈ C, 2^B.card := by
  have incl : family k n ⊆ C.biUnion Finset.powerset := by
    intro A h
    obtain ⟨B,hB,sub⟩ := cover A h
    exact mem_biUnion.mpr ⟨B,hB,mem_powerset.mpr sub⟩
  simpa only [card_powerset] using (card_le_card incl).trans card_biUnion_le

private theorem two_exp (t : ℕ) : ((2^t : ℕ) : ℝ) = exp ((t:ℝ)*log 2) := by
  rw [←log_pow, exp_log (by positivity)]
  norm_cast

theorem log_count_bounds {k n : ℕ} (hk : 1 < k) {C : Finset (Finset ℕ)}
    (cover : Covers k n C) (R : ℝ) (cap : ∀ B ∈ C, (B.card : ℝ) ≤ R) :
    (r k n : ℝ)*log 2 ≤ log ((family k n).card : ℝ) ∧
    log ((family k n).card : ℝ) ≤ log (C.card : ℝ) + R*log 2 := by
  classical
  have lower : ((2^(r k n) : ℕ) : ℝ) ≤ (family k n).card := by exact_mod_cast count_lower hk n
  rw [two_exp] at lower
  have positive := (exp_pos _).trans_le lower
  have raw : ((family k n).card : ℝ) ≤ ∑ B ∈ C, ((2^B.card : ℕ) : ℝ) := by
    exact_mod_cast union_bound cover
  have bound : ((family k n).card : ℝ) ≤ (C.card : ℝ)*exp (R*log 2) := by
    apply raw.trans
    calc
      _ ≤ ∑ _B ∈ C, exp (R*log 2) := by
        apply sum_le_sum
        intro B hB
        rw [two_exp]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (cap B hB) (log_nonneg (by norm_num)))
      _ = _ := by simp
  have cpos : 0 < (C.card : ℝ) := (mul_pos_iff_of_pos_right (exp_pos _)).mp (positive.trans_le bound)
  have a := log_le_log (exp_pos _) lower
  have b := log_le_log positive bound
  rw [log_exp] at a
  rw [log_mul cpos.ne' (exp_pos _).ne',log_exp] at b
  exact ⟨a,b⟩

/-- Counting all possible fingerprints, allowing every subset of size up to M. -/
theorem fingerprint_count {n M : ℕ} {T : Finset (Finset ℕ)}
    (sub : ∀ S ∈ T, S ⊆ Icc 1 n) (size : ∀ S ∈ T, S.card ≤ M) :
    T.card ≤ (n+1)^(min n M+1) := by
  let m := min n M
  let interval := Icc 1 n
  have ni : interval.card=n := Nat.card_Icc 1 n
  have inc : T ⊆ (range (m+1)).biUnion (fun i => interval.powersetCard i) := by
    intro S hS
    have sm : S.card ≤ m := le_min ((card_le_card (sub S hS)).trans_eq (Nat.card_Icc 1 n)) (size S hS)
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨sub S hS,rfl⟩⟩
  calc
    _ ≤ ((range (m+1)).biUnion (fun i => interval.powersetCard i)).card := card_le_card inc
    _ ≤ ∑ i ∈ range (m+1), (interval.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (m+1), (n+1)^m := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard,ni]
      have le : i ≤ m := by simpa only [mem_range,Nat.lt_succ_iff] using hi
      exact (Nat.choose_le_pow n i).trans ((Nat.pow_le_pow_left (by omega : n ≤ n+1) i).trans
        (Nat.pow_le_pow_right (by omega : 0 < n+1) le))
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,pow_succ]
      have bound : m+1 ≤ n+1 := Nat.succ_le_succ (min_le_left n M)
      simpa [Nat.mul_comm,m] using Nat.mul_le_mul_right ((n+1)^m) bound

#print axioms count_lower
#print axioms log_count_bounds
#print axioms fingerprint_count
end Erdos142Counting
