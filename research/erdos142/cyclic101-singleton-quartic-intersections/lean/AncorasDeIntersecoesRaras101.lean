import CoberturaForaDeUmQuarto101
import CinquentaModelosDeUmQuarto101

/-! A sparse intersection has a heavy anchor at one of the other three
scales. Choose the rotation inside the orbit of the given set so that
classification information, in addition to cardinality bounds, can be transferred back. -/
namespace Erdos142SparseFrames
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142EmptyQuartic Erdos142QuarterAtlas
open Erdos142SingleQuarticSite (Q)
open Erdos142SingleModels (firstSet secondSet normalizedCensus)
set_option maxHeartbeats 2600000
set_option maxRecDepth 90000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem covers : ∀x : K,x=0 ∨ x∈dilate 1 quarter ∨ x∈dilate 2 quarter ∨
    x∈dilate 4 quarter ∨ x∈Q := by decide +kernel

theorem heavy_anchor (A : Finset K) (sparse : 28+level 8 A<A.card) :
    ∃r : K,scale r ∧ 10≤level r A := by
  let C (r:K) := dilate r quarter∩A
  let S : Finset K := {0}
  have sub : A⊆S∪C 1∪C 2∪C 4∪C 8 := by
    intro x hx
    rcases covers x with h|h|h|h|h <;> simp only [mem_union]
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_singleton.mpr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_inter.mpr ⟨h,hx⟩))))
    · exact Or.inl (Or.inl (Or.inr (mem_inter.mpr ⟨h,hx⟩)))
    · exact Or.inl (Or.inr (mem_inter.mpr ⟨h,hx⟩))
    · exact Or.inr (mem_inter.mpr ⟨h,hx⟩)
  have bound := card_le_card sub
  have a:=card_union_le S (C 1)
  have b:=card_union_le (S∪C 1) (C 2)
  have c:=card_union_le (S∪C 1∪C 2) (C 4)
  have d:=card_union_le (S∪C 1∪C 2∪C 4) (C 8)
  have one : S.card=1 := card_singleton _
  change 28+(C 8).card<A.card at sparse
  have pick : 10≤(C 1).card ∨ 10≤(C 2).card ∨ 10≤(C 4).card := by omega
  rcases pick with x|x|x
  · exact ⟨1,Or.inl rfl,x⟩
  · exact ⟨2,Or.inr (Or.inl rfl),x⟩
  · exact ⟨4,Or.inr (Or.inr rfl),x⟩

private theorem stable : ∀g : K,g∈quarter → dilate g quarter=quarter := by decide +kernel
private theorem group : ∀a b : K,a∈quarter → b∈quarter → a*b∈quarter := by decide +kernel
private theorem powers : ∀i : Fin 25,(16:K)^i.val∈quarter := by decide +kernel

theorem weight_keep (A : Finset K) (r g : K) (hg : g∈quarter) (ng : g≠0) :
    level r (pull A g 0 ng)=level r A := by
  have comm : dilate g (dilate r quarter)=dilate r (dilate g quarter) := by
    simp [dilate,image_image,Function.comp_def,mul_left_comm]
  rw [level,overlap_dilate,comm,stable g hg]
  rfl

private theorem composition (A : Finset K) (g t : K) (ng : g≠0) (nt : t≠0) :
    pull (pull A g 0 ng) t 0 nt=pull A (g*t) 0 (mul_ne_zero ng nt) := by
  ext x
  simp only [mem_pull,add_zero,mul_assoc]

private theorem backwards (A : Finset K) (h : Fin 25) :
    let k : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
    let nz : (16:K)^k.val≠0 := pow_ne_zero _ (by decide)
    quarterWord (pull A ((16:K)^k.val) 0 nz)=rotate25 (quarterWord A) h.val := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<25
  · rw [rotated_bit (word_bounded A) h.isLt hi,Bool.eq_iff_iff,word_bit,word_bit]
    let k : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
    have place : (i+25-h.val)%25=(i+k.val)%25 := by dsimp [k];omega
    rw [place,mem_pull,add_zero,←rotation_facts.2.1 k ⟨i,hi⟩]
    simp [hi,Nat.mod_lt _ (by decide : 0<25)]
  · have high : 2^25≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((word_bounded _).trans_le high),
      Nat.testBit_lt_two_pow ((rotation_bounded (word_bounded A) _).trans_le high)]

theorem in_same_orbit (A : Finset K) (sparse : 28+level 8 A<A.card) :
    ∃r : K,scale r ∧ ∃nr : r≠0, ∃g : K, g∈quarter ∧ ∃ng : g≠0,
      let B := pull A g 0 ng
      10≤level r B ∧ ∀h : Fin 25,anchorWord r nr B≤rotate25 (anchorWord r nr B) h.val := by
  obtain ⟨r,scale_,dense⟩:=heavy_anchor A sparse
  have nr : r≠0 := by rcases scale_ with eq|eq|eq <;> rw [eq] <;> decide
  let P (w:ℕ) := ∃g : K,g∈quarter ∧ ∃ng : g≠0,anchorWord r nr (pull A g 0 ng)=w
  have init_ : ∃w,P w := ⟨_,1,by decide,by decide,rfl⟩
  obtain ⟨g,hg,ng,minimum⟩:=Nat.find_spec init_
  let B:=pull A g 0 ng
  refine ⟨r,scale_,nr,g,hg,ng,by rwa [weight_keep A r g hg ng],?_⟩
  intro h
  let k : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
  let t : K:=(16:K)^k.val
  have nt : t≠0 := pow_ne_zero _ (by decide)
  have comm : pull (pull B t 0 nt) r 0 nr=pull (pull B r 0 nr) t 0 nt := by
    ext x
    simp only [mem_pull,add_zero,mul_left_comm t r]
  have rot : anchorWord r nr (pull B t 0 nt)=rotate25 (anchorWord r nr B) h.val := by
    unfold anchorWord
    rw [comm]
    exact backwards (pull B r 0 nr) h
  have next : P (rotate25 (anchorWord r nr B) h.val) := by
    refine ⟨g*t,group g t hg (powers k),mul_ne_zero ng nt,?_⟩
    rw [←composition A g t ng nt]
    exact rot
  change anchorWord r nr B≤_
  exact minimum.le.trans (Nat.find_min' init_ next)

def oneRootCensus : Prop := ∀(r : K) (nr : r≠0) (B : Finset K), scale r → B.card=31 →
    Free B → level 8 B=1 → 10≤level r B →
    (∀h : Fin 25,anchorWord r nr B≤rotate25 (anchorWord r nr B) h.val) →
    ∀g∈quarter,Q∩dilate g B={8} → dilate g B=firstSet ∨ dilate g B=secondSet

theorem normalize_singletons (census : oneRootCensus) : normalizedCensus := by
  intro A size free normalized
  have single : level 8 A=1 := by change (Q∩A).card=1;rw [normalized,card_singleton]
  obtain ⟨r,scale_,nr,g,hg,ng,dense,minimal⟩ := in_same_orbit A (by omega)
  let B:=pull A g 0 ng
  have inverse : dilate g B=A := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      simpa only [B,mem_pull,add_zero] using hy
    · intro h
      have eq : g*(g⁻¹*x)=x := by simp [←mul_assoc,ng]
      exact mem_image.mpr ⟨g⁻¹*x,by simpa only [B,mem_pull,add_zero,eq] using h,eq⟩
  have found:=census r nr B scale_ ((card_map _).trans size) (free_pull A free _ _ _)
    ((weight_keep A 8 g hg ng).trans single) dense minimal g hg (by rwa [inverse])
  rwa [inverse] at found

#print axioms in_same_orbit
#print axioms normalize_singletons
end Erdos142SparseFrames
