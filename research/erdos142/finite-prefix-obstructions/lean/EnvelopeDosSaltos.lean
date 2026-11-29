import TestemunhaPonderada

/-! The jump positions of the true extremal function give a universal
weighted envelope. One infinite free witness attains at least one quarter
of its mass for every decreasing weight and every prefix at once. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven Erdos142ScaleLoss
set_option maxHeartbeats 2000000

def jumps (k : ℕ) : Set ℕ := {n | 0 < n ∧ r k (n-1) < r k n}

theorem count_jumps (k n : ℕ) : count (jumps k) n=r k n := by
  classical
  induction n with
  | zero =>
    have z := interval_cap k 0
    simp [count,prefixSet,show r k 0=0 by omega]
  | succ n ih =>
    have mono : r k n ≤ r k (n+1) := ProgressionProduct.maxCard_monotone k (by omega)
    have inc : r k (n+1) ≤ r k n+r k 1 := ProgressionProduct.maxCard_add_le k n 1
    have one := interval_cap k 1
    have fresh : n+1∉prefixSet (jumps k) n := by intro h; have := (in_prefix.mp h).1.2; omega
    have is_jump : n+1∈jumps k ↔ r k n  <  r k (n+1) := by simp [jumps]
    unfold count at ih ⊢
    rw [prefix_step (jumps k) n]
    simp only [is_jump]
    split_ifs with cond
    · rw [card_insert_of_notMem fresh]
      omega
    · omega

theorem monotone_mass {A S : Set ℕ} (dom : ∀ n,count S n ≤ count A n)
    {w : ℕ→ℝ} (hp : ∀ n,0 ≤ w n) (hd : Antitone w) (n : ℕ) : mass S w n ≤ mass A w n := by
  rw [summation_by_parts,summation_by_parts A]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast dom n) (hp _)
  · apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast dom (i+1)) (sub_nonneg.mpr (hd (by omega)))

theorem universal_envelope {k : ℕ} (hk : 3 ≤ k) :
    ∃ A : Set ℕ, A.Infinite ∧ A.IsAPOfLengthFree k ∧ (∀ n,r k n ≤ 4*count A n) ∧
      (∀ j,count A (2*3^j)=baseCount k j) ∧
      ∀ (w : ℕ→ℝ), (∀ n,0 ≤ w n) → Antitone w → ∀ n,
        (∀ S : Set ℕ,S.IsAPOfLengthFree k → mass S w n ≤ mass (jumps k) w n) ∧
        mass (jumps k) w n ≤ 4*mass A w n := by
  choose F fit safe sizes using (fun j : ℕ => ProgressionProduct.extremizer (k:=k) (by omega) (3^j))
  have inf : (glued F).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    have one : 1 ≤ r k 1 := ProgressionProduct.full_short (by omega) (by omega)
    have cap : r k 1 ≤ r k (3^n) := ProgressionProduct.maxCard_monotone k (Nat.one_le_pow _ _ (by decide))
    have card : 0 < (F n).card := by rw [sizes n]; exact one.trans cap
    obtain ⟨x,hx⟩ := card_pos.mp card
    refine ⟨2*3^n+x,⟨n+1,mem_image_of_mem _ hx⟩,?_⟩
    have lt : n < 3^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)
    omega
  have bound := all_prefixes hk fit safe sizes
  refine ⟨glued F,inf,glued_free hk fit safe,bound,fun j => (count_gap fit j).trans (profile_top fit sizes j),?_⟩
  intro w hp hd n
  constructor
  · intro S hs
    exact monotone_mass (fun i => (free_count_le hs i).trans_eq (count_jumps k i).symm) hp hd n
  · exact weighted_domination (fun i => (count_jumps k i).trans_le (bound i)) hp hd n

#print axioms universal_envelope
end Erdos142TernaryAssembly
