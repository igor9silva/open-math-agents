import CatalogoDoQuarto
import ColoracoesEmParalelo

/-! Canonical binary representatives for exact intersections with the quartic
subgroup. Both density conditions survive the normalization. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142Reduction Erdos142ParallelColors
set_option maxHeartbeats 3000000

def quarterWord (A : Finset K) : ℕ :=
  unionWords (fun i : ℕ => 2^i) ((List.range 25).filter (fun i => point i ∈ A))

theorem word_bit (A : Finset K) (i : ℕ) :
    (quarterWord A).testBit i=true ↔ i<25 ∧ point i∈A := by
  simp [quarterWord,union_bit,Nat.testBit_two_pow]

theorem word_bounded (A : Finset K) : quarterWord A < 2^25 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h : (quarterWord A).testBit i with
  | false => rfl
  | true => have := (word_bit _ _).mp h;omega

theorem core_word (A : Finset K) : core (quarterWord A)=quarter∩A := by
  have cover : (range 25).image point=quarter := by decide +kernel
  ext x
  simp only [core,mem_image,mem_filter,mem_range,mem_inter,word_bit]
  constructor
  · rintro ⟨i,⟨hi,_,hx⟩,rfl⟩
    exact ⟨cover ▸ mem_image_of_mem point (mem_range.mpr hi),hx⟩
  · rintro ⟨hq,hx⟩
    rw [←cover] at hq
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    exact ⟨i,⟨mem_range.mp hi,mem_range.mp hi,hx⟩,rfl⟩

theorem rotated_bit {w h i : ℕ} (small : w<2^25) (hh : h<25) (hi : i<25) :
    (rotate25 w h).testBit i=w.testBit ((i+25-h)%25) := by
  simp only [rotate25,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,hi,decide_true,Bool.true_and]
  by_cases hle : h ≤ i
  · have high := Nat.testBit_lt_two_pow (small.trans_le
        (Nat.pow_le_pow_right (by decide : 0<2) (show 25≤25-h+i by omega)))
    have loc : (i+25-h)%25=i-h := by omega
    simp [hle,high,loc]
  · have loc : (i+25-h)%25=25-h+i := by omega
    simp [hle,loc]

theorem rotation_bounded {w : ℕ} (small : w<2^25) (h : ℕ) : rotate25 w h<2^25 := by
  apply Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_le_self _ _).trans_lt small

private theorem invariant_templates : ∀ h : Fin 25,
    dilate ((16:K)^h.val) half=half ∧ dilate ((16:K)^h.val) quarter=quarter := by
  decide +kernel

theorem normalize {m k l : ℕ} (A : Finset K) (sz : A.card=m) (safe : Free A)
    (large : k≤(half∩A).card) (many : l≤(quarter∩A).card) :
    ∃ B : Finset K,B.card=m ∧ Free B ∧ k≤(half∩B).card ∧ l≤(quarter∩B).card ∧
      ∀ h : Fin 25,quarterWord B≤rotate25 (quarterWord B) h.val := by
  classical
  let P (w : ℕ) := ∃ C : Finset K,C.card=m ∧ Free C ∧ k≤(half∩C).card ∧
    l≤(quarter∩C).card ∧ quarterWord C=w
  have exists_ : ∃ w,P w := ⟨_,A,sz,safe,large,many,rfl⟩
  obtain ⟨B,hsize,hfree,hh,hq,hw⟩ := Nat.find_spec exists_
  refine ⟨B,hsize,hfree,hh,hq,fun h => ?_⟩
  let r : Fin 25:=⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
  have nz : (16:K)^r.val≠0 := pow_ne_zero _ (by decide)
  let C:=pull B ((16:K)^r.val) 0 nz
  have label : quarterWord C=rotate25 (quarterWord B) h.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<25
    · rw [rotated_bit (word_bounded B) h.isLt hi,Bool.eq_iff_iff,word_bit,word_bit]
      have loc : (i+25-h.val)%25=(i+r.val)%25 := by dsimp [r];omega
      rw [loc,mem_pull,add_zero,←rotation_facts.2.1 r ⟨i,hi⟩]
      simp [hi,Nat.mod_lt _ (by decide : 0<25)]
    · have high : 2^25≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bounded C).trans_le high),
        Nat.testBit_lt_two_pow ((rotation_bounded (word_bounded B) _).trans_le high)]
  rw [hw]
  apply Nat.find_min' exists_
  refine ⟨C,(card_map _).trans hsize,free_pull B hfree _ _ _,?_,?_,?_⟩
  · simpa only [C,overlap_dilate,(invariant_templates r).1] using hh
  · simpa only [C,overlap_dilate,(invariant_templates r).2] using hq
  · rwa [←hw]

theorem global_thirty_two_start (A : Finset K) (sz : A.card=32) (safe : Free A) :
    ∃ B : Finset K,B.card=32 ∧ Free B ∧ 19≤(half∩B).card ∧ 10≤(quarter∩B).card ∧
      ∀ h : Fin 25,quarterWord B≤rotate25 (quarterWord B) h.val := by
  obtain ⟨B,bsize,bsafe,bh,bq⟩:=quarter_reduction (k:=19) (l:=10)
    (by decide) (by decide) (by decide) A sz safe
  exact normalize B bsize bsafe bh bq

#print axioms global_thirty_two_start
end Erdos142QuarterAtlas
