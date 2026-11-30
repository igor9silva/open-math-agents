import ExemploLivreForaDoQuarto101
import QuatroBlocosDeVinteECinco101
import PalavraCanonicaDoQuarto

/-! Reduce the maximum outside a quartic class to the exact catalogue of
complete, rotation-minimal intersections of size at least ten with H, 2H or 4H. -/
namespace Erdos142EmptyQuartic
open Finset Erdos142DenseHalves Erdos142Reduction Erdos142QuarterAtlas Erdos142FourClasses
set_option maxHeartbeats 2400000
set_option maxRecDepth 60000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def parts : Partition := by
  refine ⟨0,quarter,dilate 2 quarter,dilate 4 quarter,dilate 8 quarter,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def missed (B : Finset K) := (dilate 8 quarter∩B).card=0
def level (r : K) (B : Finset K) := (dilate r quarter∩B).card
def scale (r : K) : Prop := r=1 ∨ r=2 ∨ r=4

private theorem seed {B : Finset K} (size : B.card=31) (empty : missed B) :
    ∃ r : K, scale r ∧ 10≤level r B := by
  have total:=partition_total parts B size
  change (quarter∩B).card+(dilate 2 quarter∩B).card+(dilate 4 quarter∩B).card+
    (dilate 8 quarter∩B).card=30 ∨ (quarter∩B).card+(dilate 2 quarter∩B).card+
    (dilate 4 quarter∩B).card+(dilate 8 quarter∩B).card=31 at total
  change (dilate 8 quarter∩B).card=0 at empty
  have some : 10≤(quarter∩B).card ∨ 10≤(dilate 2 quarter∩B).card ∨ 10≤(dilate 4 quarter∩B).card := by omega
  rcases some with a|b|c
  · exact ⟨1,Or.inl rfl,by simpa [level,dilate] using a⟩
  · exact ⟨2,Or.inr (Or.inl rfl),b⟩
  · exact ⟨4,Or.inr (Or.inr rfl),c⟩

def anchorWord (r : K) (nr : r≠0) (B : Finset K) := quarterWord (pull B r 0 nr)

def closes : Prop := ∀ (r : K) (nr : r≠0) (B : Finset K), scale r → B.card=31 →
  Free B → missed B → 10≤level r B →
  (∀h : Fin 25,anchorWord r nr B≤rotate25 (anchorWord r nr B) h.val) → False

private theorem dilate_mul (a b : K) (S : Finset K) : dilate (a*b) S=dilate a (dilate b S) := by
  simp [dilate,image_image,mul_assoc,Function.comp_def]

private theorem stable (i : ℕ) : dilate ((16:K)^i) quarter=quarter := by
  induction i with
  | zero => simp [dilate]
  | succ i ih => rw [pow_succ,dilate_mul,show dilate 16 quarter=quarter by decide,ih]

private theorem coset_stable (i : ℕ) (a : K) : dilate ((16:K)^i) (dilate a quarter)=dilate a quarter := by
  rw [←dilate_mul,mul_comm _ a,dilate_mul,stable]

private theorem rotated (B : Finset K) (h : Fin 25) :
    let r : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
    let nz : (16:K)^r.val≠0 := pow_ne_zero _ (by decide)
    quarterWord (pull B ((16:K)^r.val) 0 nz)=rotate25 (quarterWord B) h.val := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<25
  · rw [rotated_bit (word_bounded B) h.isLt hi,Bool.eq_iff_iff,word_bit,word_bit]
    let r : Fin 25:=⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
    have loc : (i+25-h.val)%25=(i+r.val)%25 := by dsimp [r];omega
    rw [loc,mem_pull,add_zero,←rotation_facts.2.1 r ⟨i,hi⟩]
    simp [hi,Nat.mod_lt _ (by decide : 0<25)]
  · have high : 2^25≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((word_bounded _).trans_le high),
      Nat.testBit_lt_two_pow ((rotation_bounded (word_bounded B) _).trans_le high)]


private theorem swap (B : Finset K) (s r : K) (ns : s≠0) (nr : r≠0) :
    pull (pull B s 0 ns) r 0 nr=pull (pull B r 0 nr) s 0 ns := by
  ext x
  simp only [mem_pull,add_zero,←mul_assoc,mul_comm s r]

theorem bound_of_census (complete : closes) (A : Finset K) (safe : Free A) (empty : missed A) :
    A.card≤30 := by
  classical
  by_contra! large
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show 31≤A.card by omega)
  have free : Free S := by
    rintro a d nz ⟨x,y,z,w⟩
    exact safe a d nz ⟨sub x,sub y,sub z,sub w⟩
  have hole : missed S := by
    have le:=card_le_card (inter_subset_inter (Subset.rfl : dilate 8 quarter⊆dilate 8 quarter) sub)
    unfold missed at *
    omega
  obtain ⟨r,good,dense⟩ := seed sz hole
  have nr : r≠0 := by rcases good with h|h|h <;> rw [h] <;> decide
  let P (w : ℕ) := ∃ B : Finset K,B.card=31 ∧ Free B ∧ missed B ∧ 10≤level r B ∧ anchorWord r nr B=w
  have ex : ∃ w,P w := ⟨_,_,sz,free,hole,dense,rfl⟩
  obtain ⟨B,bs,bf,bh,bd,bw⟩:=Nat.find_spec ex
  apply complete r nr B good bs bf bh bd
  intro h
  let k : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
  let s : K := (16:K)^k.val
  have ns : s≠0 := pow_ne_zero _ (by decide)
  have keep (a : K) : level a (pull B s 0 ns)=level a B := by
    simp only [level,overlap_dilate,coset_stable,s]
  have same : anchorWord r nr (pull B s 0 ns)=rotate25 (anchorWord r nr B) h.val := by
    unfold anchorWord
    rw [swap]
    exact rotated (pull B r 0 nr) h
  have other : P (rotate25 (anchorWord r nr B) h.val) :=
    ⟨pull B s 0 ns,(card_map _).trans bs,free_pull B bf _ _ _,
     (show level 8 (pull B s 0 ns)=0 from (keep 8).trans bh),by rwa [keep],same⟩
  rw [bw]
  exact Nat.find_min' ex (bw ▸ other)

theorem exact_of_census (complete : closes) :
    IsGreatest {n : ℕ | ∃ A : Finset K,Free A ∧ missed A ∧ A.card=n} 30 := by
  refine ⟨⟨avoiding,witness.2.1,?_,witness.1⟩,?_⟩
  · unfold missed
    rw [Finset.disjoint_iff_inter_eq_empty.mp witness.2.2.symm]
    rfl
  · rintro n ⟨A,free,empty,rfl⟩
    exact bound_of_census complete A free empty

theorem every_affine_copy (complete : closes) (A : Finset K) (free : Free A) (size : 31≤A.card)
    (u v : K) (nz : u≠0) : (dilate 8 quarter∩pull A u v nz).Nonempty := by
  by_contra no
  have hole : missed (pull A u v nz) := by
    unfold missed
    rw [Finset.not_nonempty_iff_eq_empty.mp no]
    rfl
  have small:=bound_of_census complete _ (free_pull A free u v nz) hole
  have same : (pull A u v nz).card=A.card := card_map _
  omega

#print axioms bound_of_census
#print axioms exact_of_census
#print axioms every_affine_copy
end Erdos142EmptyQuartic
