import CoberturaDeTodosOsRotulos

/-! The genuinely arithmetic count in log 9. The number of distinct
divisibility labels is bounded by an absolute constant times p/L. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2800000

noncomputable def weightTerm (n : ℕ) : ℝ := ((n:ℝ)+1)^33/2^n

theorem weights_summable : Summable weightTerm := by
  let f (n : ℕ) : ℝ := (n:ℝ)^33*(1/2:ℝ)^n
  have basic : Summable f := summable_pow_mul_geometric_of_norm_lt_one _ (by norm_num)
  have shifted := (summable_nat_add_iff (f:=f) 1).mpr basic
  apply (shifted.mul_left 2).congr
  intro n;dsimp only [f,weightTerm]
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  simp only [div_eq_mul_inv,one_mul,←inv_pow];ring

theorem count_groups : ∃ C : ℕ,1 ≤ C ∧ ∀ p L : ℕ,8192 ≤ L → L ≤ p → p ≤ 2^L →
    L*(labels p (adaptiveLabel p L)).card ≤ C*p := by
  classical
  let B:ℝ:=10240*Real.exp 20512
  obtain ⟨c,hc⟩:=exists_nat_ge (4097+B*(∑' n,weightTerm n))
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro p L large lp height
  let I:=lengths p L
  let E:=exceptional (p-1) (L/2048)
  have yp : 0 < L/2048 := by omega
  have ex:=exceptional_count (p-1) yp
  have split:=Nat.mod_add_div L 2048
  have rem:=Nat.mod_lt L (by decide : 0 < 2048)
  have eb : L*E.card ≤ 4096*p := calc
    _ ≤ (4096*(L/2048))*E.card := Nat.mul_le_mul_right _ (by omega)
    _ = 4096*((L/2048)*E.card) := by ring
    _ ≤ 4096*(p-1) := Nat.mul_le_mul_left _ ex
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have inclusion := card_le_card (covers_labels height)
  have union_ := card_union_le (α:=ℕ) E (insert (seed L) (I.biUnion (classes p L)))
  have inserted:=card_insert_le (seed L) (I.biUnion (classes p L))
  have uni:=card_biUnion_le (s:=I) (t:=classes p L)
  have count : (labels p (adaptiveLabel p L)).card ≤ E.card+1+∑ n∈I,(classes p L n).card := by
    change _ ≤ (E∪insert (seed L) (I.biUnion (classes p L))).card at inclusion
    omega
  have natcost:=Nat.mul_le_mul_left L count
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,mul_sum] at natcost
  have cast_ : (L:ℝ)*(labels p (adaptiveLabel p L)).card ≤ 4097*p+∑ n∈I,(L:ℝ)*(classes p L n).card := by
    exact_mod_cast (show L*(labels p (adaptiveLabel p L)).card ≤ 4097*p+∑ n∈I,L*(classes p L n).card by omega)
  have per (n : ℕ) (hn : n∈I) : (L:ℝ)*(classes p L n).card ≤ (B*p)*weightTerm n := by
    have ck:=class_card (p:=p) large n (seed L) (factorLabel p L (n+1))
    change (L:ℝ)*(classes p L n).card*2^n ≤ B*p*((n:ℝ)+1)^33 at ck
    dsimp only [weightTerm];rw [←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr ck
  have cost:=weights_summable.sum_le_tsum I (fun n _ => by dsimp [weightTerm];positivity)
  have pay : (∑ n∈I,(L:ℝ)*(classes p L n).card) ≤ B*p*∑' n,weightTerm n := by
    calc
      _ ≤ ∑ n∈I,B*p*weightTerm n := sum_le_sum per
      _ = B*p*(∑ n∈I,weightTerm n) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left cost (by dsimp only [B];positivity)
  have bigC : 4097+B*(∑' n,weightTerm n) ≤ (max 1 c:ℕ) := hc.trans (by exact_mod_cast le_max_right 1 c)
  have lim:=mul_le_mul_of_nonneg_right bigC (Nat.cast_nonneg p)
  exact_mod_cast (show (L:ℝ)*(labels p (adaptiveLabel p L)).card ≤ (max 1 c:ℕ)*(p:ℝ) by
    nlinarith only [cast_,pay,lim])

#print axioms count_groups
end Erdos142Adaptive
