import FatorTendeAUm

/-! Three omitted positions suffice on [1,3k] for two congruence classes of progression lengths. -/
namespace Erdos142ThreeHoles
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness
set_option maxHeartbeats 3200000

def lastHole (k : ℕ) := if k%6=4 then 2*k+4 else 2*k+5
def earlierEnd (k : ℕ) := if k%6=4 then 2*k-2 else 2*k-1
def onLine (a d k h : ℕ) := a≤h ∧ h≤a+(k-1)*d ∧ h%d=a%d

private theorem index {a d k h : ℕ} (hd : 0<d) (small : d≤3) (hk : 1<k) (mark : onLine a d k h) :
    ∃ i<k,a+i*d=h := by
  unfold onLine at mark
  refine ⟨(h-a)/d,?_,?_⟩ <;> interval_cases d <;> omega

private theorem small_step {k a d : ℕ} (hk : 9≤k) (lo : 1≤a) (hi : a+(k-1)*d≤3*k) : d≤3 := by
  by_contra! large
  have mul := Nat.mul_le_mul_left (k-1) (show 4≤d by omega)
  omega

private theorem hit_three {k a d : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4)
    (hd : 0<d) (lo : 1≤a) (hi : a+(k-1)*d≤3*k) :
    ∃ i<k,a+i*d=k ∨ a+i*d=k+7 ∨ a+i*d=lastHole k := by
  have step := small_step hk lo hi
  have hit : onLine a d k k ∨ onLine a d k (k+7) ∨ onLine a d k (lastHole k) := by
    unfold onLine lastHole
    rcases mode with odd|even <;> split_ifs <;> interval_cases d <;> omega
  rcases hit with h|h|h
  · obtain ⟨i,hi,eq⟩ := index hd step (by omega) h; exact ⟨i,hi,Or.inl eq⟩
  · obtain ⟨i,hi,eq⟩ := index hd step (by omega) h; exact ⟨i,hi,Or.inr (Or.inl eq)⟩
  · obtain ⟨i,hi,eq⟩ := index hd step (by omega) h; exact ⟨i,hi,Or.inr (Or.inr eq)⟩

def competitor (k : ℕ) := Icc 1 (3*k) \ {k,k+7,lastHole k}

theorem competitor_free {k : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4) :
    ((competitor k:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  have low := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at low
  have high := (mem_Icc.mp (mem_sdiff.mp (run (k-1) (by omega))).1).2
  obtain ⟨i,hi,hit⟩ := hit_three hk mode hd low high
  have absent := (mem_sdiff.mp (run i hi)).2
  simp only [mem_insert,mem_singleton] at absent
  exact absent hit

theorem interval_lower {k : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4) : 3*k-3 ≤ r k (3*k) := by
  have cap := ProgressionProduct.card_le_maxCard (S:=competitor k) sdiff_subset (competitor_free hk mode)
  change (competitor k).card ≤ r k (3*k) at cap
  have budget : ({k,k+7,lastHole k} : Finset ℕ).card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have costs := le_card_sdiff ({k,k+7,lastHole k}:Finset ℕ) (Icc 1 (3*k))
  change _ ≤ (competitor k).card at costs
  have all : (Icc 1 (3*k) : Finset ℕ).card=3*k := by simp
  omega

def early (k : ℕ) := Icc 1 (earlierEnd k) \ {k}

theorem early_free {k : ℕ} (hk : 9≤k) (mode : k%6=3 ∨ k%6=4) :
    ((early k:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff (by omega) _).mpr
  intro a d hd run
  have low := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at low
  have high := (mem_Icc.mp (mem_sdiff.mp (run (k-1) (by omega))).1).2
  have limit : earlierEnd k ≤ 3*k := by unfold earlierEnd; split_ifs <;> omega
  have step := small_step hk low (high.trans limit)
  have mark : onLine a d k k := by
    unfold onLine
    unfold earlierEnd at high
    rcases mode with odd|even <;> split_ifs at high <;> interval_cases d <;> omega
  obtain ⟨i,hi,eq⟩ := index hd step (by omega) mark
  exact (mem_sdiff.mp (run i hi)).2 (mem_singleton.mpr eq)

#print axioms interval_lower
#print axioms early_free
end Erdos142ThreeHoles
