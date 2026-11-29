import FatorQuatroInfinito

/-! One universal set captures a quarter of every nonnegative decreasing
weighted prefix of every competitor, for all weights and cutoffs at once. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven
set_option maxHeartbeats 1800000

noncomputable def mass (A : Set ℕ) (w : ℕ→ℝ) (n : ℕ) := ∑ x∈prefixSet A n,w x

theorem prefix_step (A : Set ℕ) (n : ℕ) [Decidable (n+1∈A)] :
    prefixSet A (n+1)=if n+1∈A then insert (n+1) (prefixSet A n) else prefixSet A n := by
  ext x
  split_ifs with yn
  · simp only [mem_insert,in_prefix]
    constructor
    · rintro ⟨⟨lo,hi⟩,mem⟩
      by_cases eq : x=n+1
      · exact Or.inl eq
      · exact Or.inr ⟨⟨lo,by omega⟩,mem⟩
    · rintro (rfl|⟨⟨lo,hi⟩,mem⟩)
      · exact ⟨⟨by omega,le_rfl⟩,yn⟩
      · exact ⟨⟨lo,by omega⟩,mem⟩
  · simp only [in_prefix]
    constructor
    · rintro ⟨⟨lo,hi⟩,mem⟩
      have ne : x≠n+1 := by rintro rfl; exact yn mem
      exact ⟨⟨lo,by omega⟩,mem⟩
    · rintro ⟨⟨lo,hi⟩,mem⟩
      exact ⟨⟨lo,by omega⟩,mem⟩

theorem summation_by_parts (A : Set ℕ) (w : ℕ→ℝ) (n : ℕ) :
    mass A w n=w (n+1)*(count A n:ℝ) +
      ∑ i∈range n,(w (i+1)-w (i+2))*(count A (i+1):ℝ) := by
  classical
  induction n with
  | zero => simp [mass,count,prefixSet]
  | succ n ih =>
    have fresh : n+1∉prefixSet A n := by intro h; have := (in_prefix.mp h).1.2; omega
    rw [sum_range_succ]
    unfold mass count at ih ⊢
    rw [prefix_step A n]
    by_cases member : n+1∈A
    · simp only [if_pos member,sum_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
      linarith only [ih]
    · simp only [if_neg member]
      linarith only [ih]

theorem free_count_le {k : ℕ} {S : Set ℕ} (safe : S.IsAPOfLengthFree k) (n : ℕ) :
    count S n≤r k n := by
  apply ProgressionProduct.card_le_maxCard
  · exact fun x hx => mem_Icc.mpr (in_prefix.mp hx).1
  · intro t h ht
    exact safe t (fun x hx => (in_prefix.mp (h hx)).2) ht

theorem weighted_domination {A S : Set ℕ} (dom : ∀ n,count S n≤4*count A n)
    {w : ℕ→ℝ} (nonneg : ∀ x,0≤w x) (decreases : Antitone w) (n : ℕ) :
    mass S w n≤4*mass A w n := by
  have weights (i : ℕ) : 0≤w (i+1)-w (i+2) := sub_nonneg.mpr (decreases (by omega))
  have size (i : ℕ) : (count S i:ℝ)≤4*(count A i:ℝ) := by exact_mod_cast dom i
  rw [summation_by_parts, summation_by_parts A, mul_add, mul_sum]
  apply add_le_add
  · nlinarith only [mul_le_mul_of_nonneg_left (size n) (nonneg (n+1))]
  · apply sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_left (size (i+1)) (weights i)]

theorem universal_weighted {k : ℕ} (hk : 3≤k) :
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧ (∀ n,r k n≤4*count A n) ∧
      ∀ (S : Set ℕ), S.IsAPOfLengthFree k → ∀ (w : ℕ→ℝ),
      (∀ x,0≤w x) → Antitone w → ∀ n,mass S w n≤4*mass A w n := by
  obtain ⟨A,safe,dom,_⟩ := universal hk
  exact ⟨A,safe,dom,fun S hs w hp hd => weighted_domination (fun n => (free_count_le hs n).trans (dom n)) hp hd⟩

#print axioms universal_weighted
end Erdos142TernaryAssembly
