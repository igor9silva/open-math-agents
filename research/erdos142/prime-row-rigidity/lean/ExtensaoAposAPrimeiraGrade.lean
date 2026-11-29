import LimitesMistosNoPrimeiroDesvio
import PrimeiroHorizonteIncompativel

namespace Erdos142FirstExtension
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142EvenGrid Erdos142FirstThreshold
open Erdos142FirstHorizon Erdos142FirstDivisor
set_option maxHeartbeats 1600000

theorem before_failure {k H : ℕ} (hk : 3 ≤ k) {A : Set ℕ} (free : A.IsAPOfLengthFree k)
    (all : ∀ n ≤ H,count A n=r k n) : H < firstFailure k := by
  obtain ⟨n,hn,lost⟩ := first_is_bad hk A free
  by_contra! small
  exact (all n (hn.trans small)).not_lt lost

theorem odd_extension {m q : ℕ} (hm : 3 ≤ m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : q*(m-1)+1 < firstFailure m := by
  have qm := Nat.le_of_dvd (by omega : 0 < m) div
  obtain ⟨S,safe,all⟩ := odd_exact (by omega) hq units
  apply before_failure hm safe
  intro n hn
  by_cases early : n ≤ q*(m-1)
  · exact (all n early).1
  have e : n=q*(m-1)+1 := by omega
  have a := congrArg (·*m) (show q-1+1=q by omega)
  have b := congrArg (q*·) (show m-1+1=m by omega)
  simp only [Nat.add_mul,Nat.one_mul] at a
  simp only [Nat.mul_add,Nat.mul_one] at b
  have floor : q*(m-1)/m=q-1 := Nat.div_eq_of_lt_le (by omega) (by rw [show q-1+1=q by omega]; omega)
  obtain ⟨old,size⟩ := all _ le_rfl
  rw [floor] at size
  have hi := odd_threshold (by omega) hq div
  have mon := prefix_mono (S:Set ℕ) (show q*(m-1) ≤ n by omega)
  have lo := free_count_le safe n
  rw [e] at lo mon ⊢
  omega

def extended (m q : ℕ) := insert (q*m+1) (initial m q)

theorem extended_free {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) :
    ((extended m q:Finset ℕ):Set ℕ).IsAPOfLengthFree (m+1:ℕ) := by
  have original := initial_free hm hq units
  have separate (j : ℕ) (j1 : 1 ≤ j) (jq : j < q) : 1+j*m∉extended m q := by
    intro mem
    rcases mem_insert.mp mem with e|old
    · have z := Nat.mul_lt_mul_of_pos_right jq (show 0 < m by omega)
      omega
    · exact (mem_sdiff.mp old).2 (mem_image.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,rfl⟩)
  apply (free_iff (show 1 < m+1 by omega) _).mpr
  intro a d hd run
  have loc (i : ℕ) (hi : i ≤ m) : 1 ≤ a+i*d ∧ a+i*d ≤ q*m+1 := by
    rcases mem_insert.mp (run i (by omega)) with eq|old
    · omega
    · have t := mem_Icc.mp (mem_sdiff.mp old).1
      omega
  have start : 1 ≤ a := by simpa using (loc 0 (by omega)).1
  have upper := (loc m le_rfl).2
  by_cases endAt : a+m*d=q*m+1
  · have small : d ≤ q := by
      by_contra! large
      have z := Nat.mul_lt_mul_of_pos_left large (show 0 < m by omega)
      rw [Nat.mul_comm m q] at z
      omega
    by_cases maximal : d=q
    · have a1 : a=1 := by rw [maximal,Nat.mul_comm m q] at endAt; omega
      obtain ⟨t,et⟩ := div
      have tm : t ≤ m := by rw [et]; exact Nat.le_mul_of_pos_left t (by omega)
      have witness := run t (by omega)
      apply separate 1 le_rfl (by omega)
      simpa only [mem_coe,a1,maximal,Nat.mul_comm t q,←et,Nat.one_mul] using witness
    · have j1 : 1 ≤ q-d := by omega
      have jq : q-d < q := by omega
      have z := congrArg (·*m) (Nat.sub_add_cancel small)
      simp only [Nat.add_mul] at z
      have aeq : a=1+(q-d)*m := by rw [Nat.mul_comm m d] at endAt; omega
      exact separate (q-d) j1 jq (by simpa only [mem_coe,Nat.zero_mul,Nat.add_zero,aeq] using run 0 (by omega))
  · apply (free_iff (show 1 < m+1 by omega) _).mp original a d hd
    intro i hi
    rcases mem_insert.mp (run i hi) with eq|old
    · have b := Nat.mul_le_mul_right d (show i ≤ m by omega)
      omega
    · exact old

theorem even_extension {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : q*m+2 < firstFailure (m+1) := by
  let H := q*m
  let G := initial m q
  let S := extended m q
  have safe := extended_free hm hq div units
  apply before_failure (by omega) safe
  have before (n : ℕ) (hn : n ≤ H) : prefixSet (S:Set ℕ) n=prefixSet (G:Set ℕ) n := by
    ext x
    simp only [S,G,extended,in_prefix,mem_coe,mem_insert]
    change ((1 ≤ x ∧ x ≤ n) ∧ (x=H+1 ∨ x∈G)) ↔ (1 ≤ x ∧ x ≤ n) ∧ x∈G
    grind
  have whole : prefixSet (S:Set ℕ) (H+1)=insert (H+1) (prefixSet (G:Set ℕ) H) := by
    ext x
    have up (hx : x∈G) : x ≤ H := (mem_Icc.mp (mem_sdiff.mp hx).1).2
    simp only [S,G,extended,in_prefix,mem_coe,mem_insert]
    change ((1 ≤ x ∧ x ≤ H+1) ∧ (x=H+1 ∨ x∈G)) ↔ x=H+1 ∨ (1 ≤ x ∧ x ≤ H) ∧ x∈G
    grind
  have outside : H+1∉prefixSet (G:Set ℕ) H := fun h => by have z := (in_prefix.mp h).1.2; omega
  have more : count (S:Set ℕ) (H+1)=count (G:Set ℕ) H+1 := by
    unfold count; rw [whole,card_insert_of_notMem outside]
  have a := congrArg (·*m) (show q-1+1=q by omega)
  simp only [Nat.add_mul,Nat.one_mul] at a
  have f : (H-1)/m=q-1 := Nat.div_eq_of_lt_le (by dsimp [H]; omega) (by rw [show q-1+1=q by omega]; dsimp [H]; omega)
  obtain ⟨old,size⟩ := even_exact hm hq units H (by rfl)
  rw [f] at size
  change count (G:Set ℕ) H=r (m+1) H at old
  have upper1 := subadditive (m+1) H 1 (by omega)
  have one := Erdos142ScaleLoss.interval_cap (m+1) 1
  have upper2 := even_threshold hm hq units
  change r (m+1) (H+2) ≤ H+2-q at upper2
  have hqH : q ≤ H := by dsimp [H]; exact Nat.le_mul_of_pos_right q (by omega)
  intro n hn
  have low := free_count_le safe n
  change count (S:Set ℕ) n ≤ r (m+1) n at low
  change count (S:Set ℕ) n=r (m+1) n
  by_cases early : n ≤ H
  · simpa only [count,before n early] using (show count (G:Set ℕ) n=r (m+1) n from (even_exact hm hq units n early).1)
  change n ≤ H+2 at hn
  have follows := prefix_mono (S:Set ℕ) (show H+1 ≤ n by omega)
  rcases (show n=H+1 ∨ n=H+2 by omega) with eq|eq <;> rw [eq] at low follows ⊢ <;> omega

#print axioms odd_extension
#print axioms even_extension
end Erdos142FirstExtension
