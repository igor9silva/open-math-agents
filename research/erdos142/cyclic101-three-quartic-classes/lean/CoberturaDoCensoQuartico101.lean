import TresQuartosSaturados101
import NoveTestemunhasDeDensidade101
import PalavraCanonicaDoQuarto

/-! The exact finite hypothesis needed to eliminate the nine-point quartic branch.
Only rotation-minimal words in the 9,9,9,4 slice need to be classified. -/
namespace Erdos142QuarticCensus
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142NineQuarticRecords (member dense_quarter)
set_option maxRecDepth 45000
set_option maxHeartbeats 2400000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def slice (A : Finset K) : Prop := 0∉A ∧ (quarter∩A).card=9 ∧
  (dilate 2 quarter∩A).card=9 ∧ (dilate 4 quarter∩A).card=9 ∧ (dilate 8 quarter∩A).card=4

def hasTen (A : Finset K) : Prop := ∃u v : K,∃ nz : u≠0,10≤(quarter∩pull A u v nz).card

def coversSlice : Prop := ∀ B : Finset K, B.card=31 → Free B → slice B →
  (∀h : Fin 25,quarterWord B≤rotate25 (quarterWord B) h.val) → member B

private theorem composePull (A : Finset K) (u v s t : K) (nu : u≠0) (ns : s≠0) :
    pull (pull A u v nu) s t ns = pull A (u*s) (u*t+v) (mul_ne_zero nu ns) := by
  ext x
  simp only [mem_pull,mul_add,mul_assoc,add_assoc]

private theorem tenBack {A : Finset K} {u v : K} {nu : u≠0} (h : hasTen (pull A u v nu)) : hasTen A := by
  obtain ⟨s,t,ns,heavy⟩ := h
  exact ⟨u*s,u*t+v,mul_ne_zero nu ns,composePull A u v s t nu ns ▸ heavy⟩

private theorem dilate_mul (a b : K) (S : Finset K) : dilate (a*b) S=dilate a (dilate b S) := by
  simp [dilate,image_image,mul_assoc,Function.comp_def]

private theorem stable (i : ℕ) : dilate ((16:K)^i) quarter=quarter := by
  induction i with
  | zero => simp [dilate]
  | succ i ih => rw [pow_succ,dilate_mul,show dilate 16 quarter=quarter by decide,ih]

private theorem coset_stable (i : ℕ) (a : K) : dilate ((16:K)^i) (dilate a quarter)=dilate a quarter := by
  rw [←dilate_mul,mul_comm _ a,dilate_mul,stable]

private theorem keepSlice {A : Finset K} (h : slice A) (i : ℕ) (unit : (16:K)^i≠0) :
    slice (pull A ((16:K)^i) 0 unit) := by
  simpa only [slice,mem_pull,mul_zero,add_zero,overlap_dilate,stable,coset_stable] using h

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

/-- This implication is unconditional. Discharging its finite hypothesis requires
checking the actual search over all eligible words and all their completions. -/
theorem ten_of_census (complete : coversSlice) (A : Finset K) (sz : A.card=31) (free : Free A) : hasTen A := by
  classical
  by_contra noTen
  obtain ⟨u,v,nu,dense|profile⟩ := Erdos142QuarterPeaks.normalize A sz
  · exact noTen ⟨u,v,nu,dense⟩
  let P (w : ℕ) := ∃ B : Finset K,B.card=31 ∧ Free B ∧ slice B ∧ ¬hasTen B ∧ quarterWord B=w
  have exists_ : ∃w,P w := ⟨_,_,(card_map _).trans sz,free_pull A free _ _ _,profile,
    (fun ten => noTen (tenBack ten)),rfl⟩
  obtain ⟨B,bs,bf,shape,none,label⟩ := Nat.find_spec exists_
  have minimum (h : Fin 25) : quarterWord B≤rotate25 (quarterWord B) h.val := by
    let r : Fin 25:=⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
    have nz : (16:K)^r.val≠0 := pow_ne_zero _ (by decide)
    have candidate : P (rotate25 (quarterWord B) h.val) :=
      ⟨pull B _ 0 nz,(card_map _).trans bs,free_pull B bf _ _ _,keepSlice shape _ nz,
       (fun ten => none (tenBack ten)),rotated B h⟩
    rw [label]
    exact Nat.find_min' exists_ (label ▸ candidate)
  obtain ⟨s,t,unit,heavy⟩ := dense_quarter B (complete B bs bf shape minimum)
  exact none ⟨s,t,unit,by omega⟩

#print axioms ten_of_census
end Erdos142QuarticCensus
