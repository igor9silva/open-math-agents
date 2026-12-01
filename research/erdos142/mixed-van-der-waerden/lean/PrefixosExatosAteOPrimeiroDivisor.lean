import LacunasNoLimiarDeLandman
import PrefixosExatosAntesDoQuadrado

/-! Simultaneous exactness through q(k−1), where q is the first prime factor of the odd side. -/
namespace Erdos142FirstDivisor
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142MixedThreshold Erdos142PrimeSquare Erdos142EvenGrid
set_option maxHeartbeats 2100000

private theorem gap_partition (A : Set ℕ) (n : ℕ) :
    (gaps A 1 n).card+count A n=n := by
  classical
  have part := (Icc 1 n).card_filter_add_card_filter_not (fun x : ℕ => x∈A)
  simpa [gaps,count,prefixSet,Nat.add_comm] using part

theorem even_exact {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (units : ∀ d,0 < d → d < q → d.Coprime m)
    (n : ℕ) (room : n≤q*m) :
    count (initial m q:Set ℕ) n=r (m+1) n ∧ r (m+1) n=n-(n-1)/m := by
  classical
  let G := initial m q
  have good := initial_free hm hq units
  have cap := free_count_le good n
  change count (G:Set ℕ) n≤r (m+1) n at cap
  by_cases empty : n=0
  · subst n
    have hi := Erdos142ScaleLoss.interval_cap (m+1) 0
    have zero : count (initial m q:Set ℕ) 0=0 := by simp [count,prefixSet]
    simp only [Nat.zero_sub,Nat.zero_div]
    omega
  let j := (n-1)/m
  have limit : j*m≤n-1 := Nat.div_mul_le_self _ _
  have jq : j < q := by
    by_contra! ge
    have high := Nat.mul_le_mul_right m ge
    omega
  have sub : gaps (G:Set ℕ) 1 n⊆markers m j := by
    intro x hx
    obtain ⟨lo,hi,absent⟩ := in_gap.mp hx
    have hit : x∈markers m (q-1) := by
      by_contra h
      exact absent (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans room⟩,h⟩)
    obtain ⟨i,ei,eq⟩ := mem_image.mp hit
    change 1+i*m=x at eq
    have ij : i≤j := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp ei).1,ij⟩,eq⟩
  have holes : (markers m j).card≤j := by simpa [markers] using (card_image_le (s:=Icc 1 j) (f:=fun i : ℕ => 1+i*m))
  have budget := (card_le_card sub).trans holes
  have total := gap_partition (G:Set ℕ) n
  obtain ⟨S,fit,safe,size⟩ := ProgressionProduct.extremizer (show 1 < m+1 by omega) n
  have essential := required (by omega : 0 < m) safe (r:=j) (fun d hd dj => units _ hd (dj.trans_lt jq)) 1
  have more : gaps (S:Set ℕ) 1 (1+j*m) ⊆ gaps (S:Set ℕ) 1 n := by
    intro x hx
    obtain ⟨lo,hi,absent⟩ := in_gap.mp hx
    exact in_gap.mpr ⟨lo,by omega,absent⟩
  have must := essential.trans (card_le_card more)
  have optcount : prefixSet (S:Set ℕ) n=S := by
    ext x
    exact ⟨fun h => (in_prefix.mp h).2,fun h => in_prefix.mpr ⟨mem_Icc.mp (fit h),h⟩⟩
  have census := gap_partition (S:Set ℕ) n
  change S.card=r (m+1) n at size
  rw [count,optcount,size] at census
  change count (G:Set ℕ) n=r (m+1) n ∧ r (m+1) n=n-j
  omega

theorem odd_exact {m q : ℕ} (hm : 1 < m) (_hq : 1 < q) (units : ∀ d,0 < d → d < q → d.Coprime m) :
    ∃ S : Finset ℕ,(S:Set ℕ).IsAPOfLengthFree m ∧ ∀ n≤q*(m-1),count (S:Set ℕ) n=r m n ∧ r m n=n-n/m := by
  let H := q*(m-1)
  let S := periodicSet m H
  have safe : (S:Set ℕ).IsAPOfLengthFree m := by
    apply (free_iff hm _).mpr
    intro a d hd run
    have lo := (mem_Icc.mp (mem_filter.mp (run 0 (by omega))).1).1
    simp only [zero_mul,add_zero] at lo
    have hi := (mem_Icc.mp (mem_filter.mp (run (m-1) (by omega))).1).2
    change a+(m-1)*d≤q*(m-1) at hi
    have small : d < q := by
      by_contra! ge
      have reach := Nat.mul_le_mul_left (m-1) ge
      rw [Nat.mul_comm (m-1) q] at reach
      omega
    obtain ⟨i,im,j,eq⟩ := cross_one (by omega) (show 1≤a+1 by omega) (units d hd small)
    apply (mem_filter.mp (run i im)).2
    exact ⟨j,by rw [Nat.mul_comm m j]; omega⟩
  refine ⟨S,safe,?_⟩
  intro n hn
  have e : prefixSet (S:Set ℕ) n=periodicSet m n := by
    ext x
    simp only [S,periodicSet,in_prefix,mem_filter,mem_coe,mem_Icc]
    dsimp [H]
    omega
  have size : count (S:Set ℕ) n=n-n/m := by rw [count,e,periodic_card]
  have lower := free_count_le safe n
  have upper := block_upper hm n
  omega

#print axioms even_exact
#print axioms odd_exact
end Erdos142FirstDivisor
