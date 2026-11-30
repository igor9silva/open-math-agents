import RotulosDosPassos

/-! Every adaptive label occurs either as an exceptional step, as the
small-prime reservoir alone, or in one of the counted multiset classes. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2600000

def lengths (p L : ℕ) := (steps p).image (fun d => (roughPart L d).primeFactorsList.length-1)
noncomputable def classes (p L n : ℕ) := labelClass p L n (seed L) (factorLabel p L (n+1))

theorem covers_labels {p L : ℕ} (height : p ≤ 2^L) : labels p (adaptiveLabel p L) ⊆
    exceptional (p-1) (L/2048) ∪ insert (seed L) ((lengths p L).biUnion (classes p L)) := by
  intro s hs
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hs
  by_cases bad : d∈exceptional (p-1) (L/2048)
  · rw [adaptiveLabel,if_pos bad];exact mem_union_left _ bad
  apply mem_union_right
  rw [adaptiveLabel,if_neg bad]
  let u:=roughPart L d
  have dp : 0 < d := by have:= (mem_Icc.mp hd).1;omega
  have up : 0 < u := Nat.div_gcd_pos_of_pos_left _ dp
  have ud : u ≤ d := Nat.div_le_self ..
  have size : u ≤ p := ud.trans ((mem_Icc.mp hd).2.trans (Nat.sub_le _ _))
  cases eq : u.primeFactorsList with
  | nil =>
    simp [replacement,show (roughPart L d).primeFactorsList=[] from eq]
  | cons a rest =>
    let k:=rest.length+1
    let R:=factorRep p L k
    let B:=factorLabel p L k
    have facts (q : ℕ) (hq : q∈a::rest) : R q∈pool p L k ∧ R q ≤ q ∧ B (R q)=B q := by
      have original : q∈u.primeFactorsList := eq ▸ hq
      have sh:=rough_factor hd bad original
      have high : q < p := by
        have q0:=(shell_info sh).1.pos
        have bound:= (Nat.mem_primesLE.mp (mem_filter.mp sh).1).1;omega
      have lit : q.log2 < L := by
        by_contra! ge;have power:=(Nat.pow_le_pow_right (n:=2) (by decide) ge).trans (Nat.log2_self_le (shell_info sh).1.ne_zero)
        omega
      exact factor_representation sh lit
    have tail : (rest.map R).toFinset ⊆ pool p L k := by
      intro r hr;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
      exact (facts q (List.mem_cons_of_mem a hq)).1
    have positive : 0 < (rest.map R).prod := by
      apply List.prod_pos_iff_forall_pos_nat.mpr
      intro r hr;obtain ⟨h,_,rh⟩:=mem_biUnion.mp (tail (List.mem_toFinset.mpr hr))
      exact (shell_info (leader_info rh)).1.pos
    have cmp := List.prod_le_prod' (g:=id) (fun q hq => (facts q hq).2.1)
    have whole : (a::rest).prod=u := eq ▸ (Nat.prod_primeFactorsList up.ne')
    have limit : R a*(rest.map R).prod ≤ p := by
      change ((a::rest).map R).prod ≤ p
      apply le_trans cmp
      simpa only [List.map_id_fun,id_eq,List.map_id,whole] using size
    have target := class_contains (base:=seed L) (label:=B) (facts a List.mem_cons_self).1 tail
      (List.length_map (f:=R)) positive limit
    have same : (rest.map R).map B=rest.map B := by
      rw [List.map_map];apply List.map_congr_left;intro q hq
      exact (facts q (List.mem_cons_of_mem a hq)).2.2
    rw [same,(facts a List.mem_cons_self).2.2] at target
    apply mem_insert_of_mem
    apply mem_biUnion.mpr;refine ⟨rest.length,mem_image.mpr ⟨d,hd,by change u.primeFactorsList.length-1=rest.length;rw [eq];simp⟩,?_⟩
    change seed L*replacement p L d∈labelClass p L rest.length (seed L) B
    change seed L*(u.primeFactorsList.map (factorLabel p L u.primeFactorsList.length)).prod∈_
    rw [eq];simpa [B,k,mul_assoc] using target

#print axioms covers_labels
end Erdos142Adaptive
