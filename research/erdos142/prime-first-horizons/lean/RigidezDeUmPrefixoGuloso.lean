import MelhorFatorDePrefixos

/-! A greedy prefix certificate for any progression length and any short horizon. -/
namespace Erdos142GreedyPrefix
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness
set_option maxHeartbeats 1500000

def Saturated (k H : ℕ) (G : Finset ℕ) : Prop :=
  ∀ x,1≤x → x≤H → x∉G → ∃ a d,1≤a ∧ 0<d ∧ a+(k-1)*d=x ∧ ∀ i<k-1,a+i*d∈G

theorem agrees {k H : ℕ} (hk : 1<k) {G : Finset ℕ} (good : (G:Set ℕ).IsAPOfLengthFree k)
    (covers : Saturated k H G) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    (exactAt : ∀ n≤H,count A n≤G.card → r k n≤count A n) :
    ∀ n≤H,prefixSet A n=prefixSet (G:Set ℕ) n := by
  classical
  intro n
  induction n with
  | zero => intro _; simp [prefixSet]
  | succ n ih =>
    intro nh
    have previous := ih (by omega)
    have old : prefixSet A n⊆G := fun x hx => (in_prefix.mp (previous ▸ hx)).2
    have matchAt : n+1∈A ↔ n+1∈G := by
      constructor
      · intro present
        by_contra absent
        obtain ⟨a,d,lo,hd,last,prior⟩ := covers _ (by omega) nh absent
        apply (free_iff hk A).mp free a d hd
        intro i hi
        by_cases top : i=k-1
        · simpa [top,last] using present
        · have small : i<k-1 := by omega
          have before := Nat.mul_lt_mul_of_pos_right small hd
          have g : a+i*d∈prefixSet (G:Set ℕ) n := in_prefix.mpr ⟨⟨by omega,by omega⟩,prior i small⟩
          exact (in_prefix.mp (previous.symm ▸ g)).2
      · intro listed
        by_contra absent
        have aeq : prefixSet A (n+1)=prefixSet A n := by rw [prefix_step,if_neg absent]
        have geq : prefixSet (G:Set ℕ) (n+1)=insert (n+1) (prefixSet (G:Set ℕ) n) := by
          rw [prefix_step,if_pos (show n+1∈(G:Set ℕ) from listed)]
        have fresh : n+1∉prefixSet (G:Set ℕ) n := fun h => by have := (in_prefix.mp h).1.2; omega
        have small : count A (n+1)≤G.card := by rw [count,aeq]; exact card_le_card old
        have cap := (free_count_le good (n+1)).trans (exactAt (n+1) nh small)
        unfold count at cap
        rw [geq,aeq,previous,card_insert_of_notMem fresh] at cap
        omega
    by_cases present : n+1∈A
    · have g : n+1∈(G:Set ℕ) := matchAt.mp present
      rw [prefix_step A n,if_pos present,prefix_step (G:Set ℕ) n,if_pos g,previous]
    · have g : n+1∉(G:Set ℕ) := fun h => present (matchAt.mpr h)
      rw [prefix_step A n,if_neg present,prefix_step (G:Set ℕ) n,if_neg g,previous]

theorem small_deficit {k H : ℕ} (hk : 1<k) {G : Finset ℕ} (good : (G:Set ℕ).IsAPOfLengthFree k)
    (covers : Saturated k H G) (beats : G.card<r k H) {A : Set ℕ} (free : A.IsAPOfLengthFree k) :
    ∃ n≤H,count A n≤G.card ∧ count A n<r k n := by
  by_contra! exactAt
  have eq := agrees hk good covers free exactAt H le_rfl
  have sub : prefixSet A H⊆G := fun _ h => (in_prefix.mp (eq ▸ h)).2
  have room : count A H≤G.card := card_le_card sub
  exact (not_le_of_gt beats) ((exactAt H le_rfl room).trans room)

theorem loss {k H : ℕ} (hk : 3≤k) {G : Finset ℕ} (good : (G:Set ℕ).IsAPOfLengthFree k)
    (covers : Saturated k H G) (beats : G.card<r k H) (pos : 0<G.card) :
    1+1/(G.card:ℝ)≤bestFactor k := by
  obtain ⟨A,_,free,bound⟩ := (best_is_attained hk).1
  obtain ⟨n,_,room,miss⟩ := small_deficit (by omega) good covers beats free
  have gap : (count A n:ℝ)+1≤r k n := by exact_mod_cast (show count A n+1≤r k n by omega)
  have realRoom : (count A n:ℝ)≤G.card := by exact_mod_cast room
  have nz := sub_nonneg.mpr (best_range hk).1
  have needed : (1:ℝ)≤(bestFactor k-1)*count A n := by nlinarith only [gap,bound n]
  have ratio := (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<G.card)).mpr
    (needed.trans (mul_le_mul_of_nonneg_left realRoom nz))
  linarith only [ratio]

#print axioms agrees
#print axioms loss
end Erdos142GreedyPrefix
