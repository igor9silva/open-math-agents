import TrocaPorColunasPrimas

/-! At a prime modulus, restoring m of the final occupied multiples gives
m additional retained points if all progressions through these centers are hit.
The length k may exceed the modulus. -/
namespace Erdos142ManyCenters
open Finset Erdos142Seven
set_option maxHeartbeats 2000000

def top (p k j : ℕ) := (k-1)*p+j

structure Placement (p k m j : ℕ) where
  site : ℕ → ℕ
  inside : ∀ b,1 ≤ b → b ≤ j → 1 ≤ site b ∧ site b ≤ top p k j ∧ site b%p=b
  block : ∀ c,k-1-m < c → c ≤ k-1 → ∀ a d i,1 ≤ a → 0 < d → d < p → i < k →
    a+(k-1)*d ≤ top p k j → a+i*d=c*p →
    ∃ t,t < k ∧ ∃ b,1 ≤ b ∧ b ≤ j ∧ a+t*d=site b

theorem improves {p k m j : ℕ} (prime : p.Prime) (pk : p ≤ k) (jp : j < p)
    (mk : m ≤ k-1) (s : Placement p k m j) :
    (k-1)*(p-1)+m ≤ r k (top p k j) := by
  let old := (Icc 1 (k-1-m)).image (fun c : ℕ => c*p)
  let new := (Icc 1 j).image s.site
  let A := Icc 1 (top p k j) \ (old ∪ new)
  have hp := prime.one_lt
  have safe : (A:Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff (by omega) _).mpr
    intro a d hd run
    have first := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
    simp only [zero_mul,add_zero] at first
    have last := (mem_Icc.mp (mem_sdiff.mp (run (k-1) (by omega))).1).2
    have cap : top p k j < k*p := by
      unfold top
      have z := congrArg (·*p) (show k-1+1=k by omega)
      simp only [Nat.add_mul,Nat.one_mul] at z
      omega
    have avoid (i : ℕ) (hi : i < k) : a+i*d∉old∪new := (mem_sdiff.mp (run i hi)).2
    have mark (b : ℕ) (bl : 1 ≤ b) (bu : b ≤ j) : s.site b∈old∪new :=
      mem_union_right _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨bl,bu⟩,rfl⟩)
    have dmax : d ≤ p := by
      by_contra! large
      have z := Nat.mul_le_mul_left (k-1) (show p+1 ≤ d by omega)
      rw [Nat.mul_succ] at z
      unfold top at last
      omega
    by_cases eqp : d=p
    · subst d
      have aj : a ≤ j := by unfold top at last; omega
      obtain ⟨_,fin,res⟩ := s.inside a first aj
      have ix : s.site a/p < k := (Nat.div_lt_iff_lt_mul prime.pos).mpr (fin.trans_lt cap)
      have eq := Nat.mod_add_div (s.site a) p
      rw [res,mul_comm p] at eq
      apply avoid _ ix
      rw [eq]
      exact mark a first aj
    have unit := (Nat.coprime_of_lt_prime hd.ne' (show d < p by omega) prime).symm
    obtain ⟨i,ip,c,eq⟩ := Erdos142EvenGrid.cross_one prime.pos (show 1 ≤ a+1 by omega) unit
    have cross : a+i*d=c*p := by omega
    have reach := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    have ck : c < k := by
      by_contra! big
      have z := Nat.mul_le_mul_right p big
      omega
    have c1 : 1 ≤ c := by
      by_contra! bad
      rw [show c=0 by omega,zero_mul] at cross
      omega
    by_cases early : c ≤ k-1-m
    · exact avoid i (by omega) (mem_union_left _ (mem_image.mpr ⟨c,mem_Icc.mpr ⟨c1,early⟩,cross.symm⟩))
    obtain ⟨t,tl,b,bl,bu,hit⟩ := s.block c (by omega) (by omega) a d i first hd (by omega) (by omega) last cross
    exact avoid t tl (hit ▸ mark b bl bu)
  have cap := ProgressionProduct.card_le_maxCard (S:=A) sdiff_subset safe
  change A.card ≤ r k (top p k j) at cap
  have oldSize : old.card ≤ k-1-m := by simpa only [old,Nat.card_Icc,Nat.add_sub_cancel] using
    (card_image_le (s:=Icc 1 (k-1-m)) (f:=fun c : ℕ => c*p))
  have newSize : new.card ≤ j := by simpa only [new,Nat.card_Icc,Nat.add_sub_cancel] using
    (card_image_le (s:=Icc 1 j) (f:=s.site))
  have together := card_union_le old new
  have size := le_card_sdiff (old∪new) (Icc 1 (top p k j))
  change (Icc 1 (top p k j):Finset ℕ).card-_ ≤ A.card at size
  simp only [Nat.card_Icc,Nat.add_sub_cancel,top] at size
  have z := congrArg ((k-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one] at z
  omega

theorem either_side {a d i k x l r left right : ℕ} (ik : i < k) (at_ : a+i*d=x)
    (before : left+l*d=x) (after : right=x+r*d) (span : l+r ≤ k) :
    ∃ t,t < k ∧ (a+t*d=left ∨ a+t*d=right) := by
  by_cases enough : l ≤ i
  · have z := congrArg (·*d) (Nat.sub_add_cancel enough)
    simp only [Nat.add_mul] at z
    exact ⟨i-l,by omega,Or.inl (by omega)⟩
  · exact ⟨i+r,by omega,Or.inr (by rw [Nat.add_mul]; omega)⟩

#print axioms improves
end Erdos142ManyCenters
