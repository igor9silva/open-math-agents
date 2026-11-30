import Mathlib

/-! Finite arithmetic groups within a dyadic interval. Each group is
indexed by rank divided by its width and has its own least representative.
The product of the group is the multiple assigned to every member. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2400000

noncomputable def ordinal (S : Finset ℕ) (q : ℕ) :=
  if h : q∈S then ((S.orderIsoOfFin rfl).symm ⟨q,h⟩).val else 0

theorem ordinal_lt {S : Finset ℕ} {q : ℕ} (hq : q∈S) : ordinal S q < S.card := by
  simp only [ordinal,dif_pos hq];exact Fin.isLt _

theorem ordinal_inj {S : Finset ℕ} {q r : ℕ} (hq : q∈S) (hr : r∈S)
    (eq : ordinal S q=ordinal S r) : q=r := by
  rw [ordinal,dif_pos hq,ordinal,dif_pos hr] at eq
  exact Subtype.ext_iff.mp ((S.orderIsoOfFin rfl).symm.injective (Fin.ext eq))

noncomputable def chunk (S : Finset ℕ) (K b : ℕ) := S.filter (fun q => ordinal S q/K=b)
noncomputable def firstPrime (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0
noncomputable def representative (S : Finset ℕ) (K q : ℕ) := firstPrime (chunk S K (ordinal S q/K))

theorem chunk_size (S : Finset ℕ) {K : ℕ} (kp : 0 < K) (b : ℕ) : (chunk S K b).card ≤ K := by
  let f:=fun q => ordinal S q%K
  have inj : Set.InjOn f (chunk S K b:Set ℕ) := by
    intro q hq r hr same
    obtain ⟨qS,qb⟩ := mem_filter.mp hq
    obtain ⟨rS,rb⟩ := mem_filter.mp hr
    have u:=Nat.mod_add_div (ordinal S q) K
    have v:=Nat.mod_add_div (ordinal S r) K
    rw [qb] at u;rw [rb] at v
    apply ordinal_inj qS rS;dsimp only [f] at same;omega
  have maps : (chunk S K b).image f⊆range K := by
    intro n hn;obtain ⟨q,_,rfl⟩:=mem_image.mp hn;exact mem_range.mpr (Nat.mod_lt _ kp)
  simpa [card_image_of_injOn inj] using card_le_card maps

theorem representative_spec {S : Finset ℕ} {K q : ℕ} (hq : q∈S) :
    let r:=representative S K q
    r∈S ∧ ordinal S r/K=ordinal S q/K ∧ r ≤ q := by
  let C:=chunk S K (ordinal S q/K)
  have qc : q∈C := mem_filter.mpr ⟨hq,rfl⟩
  have ne : C.Nonempty := ⟨q,qc⟩
  dsimp only [representative,firstPrime]
  rw [dif_pos ne]
  exact ⟨(mem_filter.mp (min'_mem C ne)).1,(mem_filter.mp (min'_mem C ne)).2,min'_le C q qc⟩

theorem representative_count (S : Finset ℕ) (K : ℕ) :
    (S.image (representative S K)).card ≤ S.card/K+1 := by
  have inc : S.image (representative S K)⊆(range (S.card/K+1)).image (fun b => firstPrime (chunk S K b)) := by
    intro r hr;obtain ⟨q,hq,rfl⟩:=mem_image.mp hr
    exact mem_image.mpr ⟨ordinal S q/K,mem_range_succ_iff.mpr (Nat.div_le_div_right (ordinal_lt hq).le),rfl⟩
  simpa using (card_le_card inc).trans card_image_le

theorem chunk_product {S : Finset ℕ} {h K q : ℕ} (hq : q∈S) (kp : 0 < K)
    (band : ∀ t∈S,t ≤ 2^(h+1)) :
    let C:=chunk S K (ordinal S q/K)
    ∃ u,(∏ t∈C,t)=q*u ∧ u ≤ 2^((h+1)*(K-1)) := by
  let C:=chunk S K (ordinal S q/K)
  have qc : q∈C := mem_filter.mpr ⟨hq,rfl⟩
  refine ⟨∏ t∈C.erase q,t,(mul_prod_erase C id qc).symm,?_⟩
  have length_ := chunk_size S kp (ordinal S q/K)
  have lim : (C.erase q).card ≤ K-1 := by rw [card_erase_of_mem qc];exact Nat.sub_le_sub_right length_ 1
  calc
    _ ≤ ∏ _t∈C.erase q,2^(h+1) := prod_le_prod' (fun t ht => band t (mem_filter.mp (mem_of_mem_erase ht)).1)
    _ = (2^(h+1))^(C.erase q).card := by simp
    _ ≤ (2^(h+1))^(K-1) := Nat.pow_le_pow_right (by positivity) lim
    _ = _ := (pow_mul ..).symm

#print axioms representative_count
#print axioms chunk_product
end Erdos142Adaptive
