import DensidadeDosRepresentantes
import MassaDosMulticonjuntos

/-! For k+1 representative factors, retain one distinguished factor
and record a multiset of size k for the rest. The labels need neither
be prime nor injective. Only the representative product is bounded. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2500000

def representedProduct {P : Finset ℕ} {n : ℕ} (e : P → Fin (n+1)) := ∏ i : P,i.val^(e i).val
noncomputable def labelClass (p L n base : ℕ) (label : ℕ → ℕ) :=
  let P:=pool p L (n+1)
  (vectors (ι:=P) n).biUnion fun e =>
    (P.filter (fun r => r ≤ p/representedProduct e)).image
      (fun r => base*label r*(∏ i : P,label i.val^(e i).val))

theorem class_contains {p L n base a : ℕ} {label : ℕ → ℕ} {rest : List ℕ}
    (head_in : a∈pool p L (n+1)) (subs : rest.toFinset⊆pool p L (n+1))
    (len : rest.length=n) (positive : 0 < rest.prod) (fit : a*rest.prod ≤ p) :
    base*label a*(rest.map label).prod∈labelClass p L n base label := by
  classical
  let P:=pool p L (n+1)
  let e (i : P) : Fin (n+1) := ⟨rest.count i.val,by have:=List.count_le_length (a:=i.val) (l:=rest);omega⟩
  have weight : ∑ i : P,(e i).val=n := by
    change (∑ i : P,rest.count i.val)=n
    rw [sum_coe_sort P (fun t => rest.count t),←len,←List.sum_toFinset_count_eq_length rest]
    symm;apply sum_subset subs
    intro t _ ht;exact List.count_eq_zero_of_not_mem (fun h => ht (List.mem_toFinset.mpr h))
  have cost : representedProduct e=rest.prod := by
    change (∏ i : P,i.val^rest.count i.val)=rest.prod
    rw [prod_coe_sort P (fun t => t^rest.count t)];exact (prod_list_count_of_subset rest P subs).symm
  have value : (∏ i : P,label i.val^(e i).val)=(rest.map label).prod := by
    change (∏ i : P,label i.val^rest.count i.val)=_
    rw [prod_coe_sort P (fun t => label t^rest.count t),prod_list_map_count]
    symm;apply prod_subset subs
    intro i _ hi;rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)),pow_zero]
  apply mem_biUnion.mpr;refine ⟨e,mem_filter.mpr ⟨mem_univ _,weight⟩,?_⟩
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨head_in,cost ▸ (Nat.le_div_iff_mul_le positive).mpr fit⟩,by rw [value]⟩

theorem class_card {p L : ℕ} (large : 8192 ≤ L) (n base : ℕ) (label : ℕ → ℕ) :
    (L:ℝ)*(labelClass p L n base label).card*(2:ℝ)^n ≤
      10240*Real.exp 20512*(p:ℝ)*((n:ℝ)+1)^33 := by
  classical
  let P:=pool p L (n+1)
  let V:=vectors (ι:=P) n
  let w (i : P) : ℝ := 1/i.val
  have low (i : P) : 4 ≤ i.val := by
    obtain ⟨h,_,hi⟩:=mem_biUnion.mp i.2
    have lower:=(shell_info (leader_info hi)).2.1
    omega
  have wp (i : P) : 0 ≤ w i := by dsimp only [w];positivity
  have small (i : P) : 4*w i ≤ 1 := by
    have pos : 0 < (i.val:ℝ) := by exact_mod_cast (by have:=low i;omega : 0 < i.val)
    dsimp only [w];rw [mul_one_div,div_le_iff₀ pos,one_mul];exact_mod_cast low i
  let fiber (e : P → Fin (n+1)) := P.filter (fun r => r ≤ p/representedProduct e)
  have cost (e : P → Fin (n+1)) : 0 < representedProduct e :=
    prod_pos (fun i _ => pow_pos (by have:=low i;omega) _)
  have reciprocal (e : P → Fin (n+1)) : (1:ℝ)/representedProduct e=∏ i,w i^(e i).val := by
    simp [representedProduct,w,one_div,inv_pow,prod_inv_distrib]
  let C:ℝ:=10240*((n:ℝ)+1)*p
  have per (e : P → Fin (n+1)) (he : e∈V) : (L:ℝ)*(fiber e).card ≤ C*(∏ i,w i^(e i).val) := by
    have dens:=pool_density p L (p/representedProduct e) (Nat.succ_pos n)
    change L*(fiber e).card ≤ 10240*(n+1)*(p/representedProduct e) at dens
    have divR : ((p/representedProduct e:ℕ):ℝ) ≤ (p:ℝ)/representedProduct e := by
      apply (le_div_iff₀ (by exact_mod_cast cost e)).mpr
      exact_mod_cast Nat.div_mul_le_self p (representedProduct e)
    have cast_ : (L:ℝ)*(fiber e).card ≤ 10240*((n:ℝ)+1)*(p/representedProduct e:ℕ) := by exact_mod_cast dens
    rw [←reciprocal];dsimp only [C]
    calc
      _ ≤ 10240*((n:ℝ)+1)*(p/representedProduct e:ℕ) := cast_
      _ ≤ 10240*((n:ℝ)+1)*((p:ℝ)/representedProduct e) := mul_le_mul_of_nonneg_left divR (by positivity)
      _ = _ := by ring
  have count : (labelClass p L n base label).card ≤ ∑ e∈V,(fiber e).card := by
    unfold labelClass;exact card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have raw : (L:ℝ)*(labelClass p L n base label).card ≤ C*(∑ e∈V,∏ i,w i^(e i).val) := by
    have facts:=sum_le_sum per
    rw [←mul_sum,←mul_sum] at facts
    apply le_trans _ facts;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    exact_mod_cast count
  have expb:= exponential_mass n w wp small
  have harmonic := pool_reciprocals p (by omega : 0 < L) (Nat.succ_pos n)
  have wh : ∑ i : P,w i ≤ 5120+8*(1+Real.log (n+1)) := by
    dsimp only [w];rw [sum_coe_sort P (fun r => (1:ℝ)/r)];exact_mod_cast harmonic
  have exponent : Real.exp (4*∑ i,w i) ≤ Real.exp 20512*((n:ℝ)+1)^32 := by
    have bound : 4*∑ i,w i ≤ 20512+32*Real.log ((n:ℝ)+1) := by linarith
    apply (Real.exp_le_exp.mpr bound).trans_eq
    rw [Real.exp_add,show (32:ℝ)=((32:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have first:=mul_le_mul_of_nonneg_right raw (show (0:ℝ) ≤ 2^n by positivity)
  have second:=mul_le_mul_of_nonneg_left (expb.trans exponent) (show 0 ≤ C by dsimp [C];positivity)
  dsimp only [C,V] at first second
  rw [show ((n:ℝ)+1)^33=((n:ℝ)+1)*((n:ℝ)+1)^32 by ring]
  nlinarith only [first,second]

#print axioms class_card
end Erdos142Adaptive
