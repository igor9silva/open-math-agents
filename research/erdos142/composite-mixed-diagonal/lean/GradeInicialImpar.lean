import GradeInicialPar

/-! Forced multiples on the initial segment for a length having no small prime factor. -/
namespace Erdos142OddGrid
open Finset Erdos142Seven Erdos142EvenGrid Erdos142TernaryAssembly Erdos142GreedyPrefix
set_option maxHeartbeats 1700000

def H (m q : ℕ) := (q-1)*m
def G (m q : ℕ) := (Icc 1 (H m q)).filter (fun x => ¬m∣x)

theorem free {m q : ℕ} (hm : 1 < m) (hq : 1≤q) (qm : q ≤ m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : ((G m q:Finset ℕ):Set ℕ).IsAPOfLengthFree m := by
  apply (free_iff hm _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_filter.mp (run (m-1) (by omega))).1).2
  have e1 := congrArg (·*m) (Nat.sub_add_cancel hq)
  have e2 := congrArg (·*q) (Nat.sub_add_cancel (show 1 ≤ m by omega))
  simp only [Nat.add_mul,Nat.one_mul] at e1 e2
  rw [Nat.mul_comm m q] at e2
  have small : d < q := by
    by_contra! ge
    have cmp := Nat.mul_le_mul_left (m-1) ge
    unfold H at hi
    omega
  obtain ⟨i,im,j,eq⟩ := cross_one (by omega) (show 1≤a+1 by omega) (units d hd small)
  apply (mem_filter.mp (run i im)).2
  exact ⟨j,by rw [Nat.mul_comm m j]; omega⟩

theorem covers {m q : ℕ} (hm : 1 < m) : Saturated m (H m q) (G m q) := by
  intro x lo hi out
  have div : m∣x := by
    by_contra nd
    exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,nd⟩)
  obtain ⟨j,eq⟩ := div
  rw [Nat.mul_comm m j] at eq
  have j1 : 1≤j := by
    by_contra! bad
    have z : j=0 := by omega
    simp [z] at eq
    omega
  have base := congrArg (·*m) (Nat.sub_add_cancel j1)
  simp only [Nat.add_mul,Nat.one_mul] at base
  refine ⟨(j-1)*m+1,1,by omega,by decide,by omega,?_⟩
  intro i small
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rintro ⟨t,et⟩
  rw [Nat.mul_comm m t] at et
  by_cases early : t < j
  · have bound := Nat.mul_le_mul_right m (show t≤j-1 by omega)
    omega
  · have bound := Nat.mul_le_mul_right m (show j≤t by omega)
    omega

theorem forced_multiples {m q N : ℕ} (hm : 1 < m) (hq : 1≤q) (qm : q ≤ m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (room : H m q≤N) {A : Set ℕ}
    (safe : A.IsAPOfLengthFree m) (perfect : ∀ n≤N,r m n≤count A n) :
    ∀ j,1≤j → j < q → j*m∉A := by
  intro j j1 jq used
  have eq := agrees hm (free hm hq qm units) (covers hm) safe (fun n hn _ => perfect n (hn.trans room)) _ le_rfl
  have bound := Nat.mul_le_mul_right m (show j≤q-1 by omega)
  have pos := Nat.mul_pos j1 (by omega : 0 < m)
  have present : j*m∈prefixSet A (H m q) := in_prefix.mpr ⟨⟨pos,bound⟩,used⟩
  rw [eq] at present
  exact (mem_filter.mp (in_prefix.mp present).2).2 (dvd_mul_left m j)

#print axioms forced_multiples
end Erdos142OddGrid
