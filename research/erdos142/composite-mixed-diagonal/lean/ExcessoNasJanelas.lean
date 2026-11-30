import JanelasCheiasDeResiduos

namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 1950000

def row (p x : ℕ) := (x-1)/p
def window (p a d : ℕ) (H : Finset ℕ) := H ∩ Icc (a*p+1) ((a+d)*p)
def rowHoles (p i : ℕ) (H : Finset ℕ) := window p i 1 H

theorem row_iff {p x i : ℕ} (pp : 0 < p) (x1 : 1 ≤ x) :
    row p x=i ↔ i*p < x ∧ x ≤ (i+1)*p := by
  constructor
  · intro eq
    have ar := Nat.mod_add_div (x-1) p
    have rem := Nat.mod_lt (x-1) pp
    rw [mul_comm p,show (x-1)/p=i from eq] at ar
    rw [Nat.succ_mul]; omega
  · rintro ⟨lo,hi⟩
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem window_iff {p a d x : ℕ} {H : Finset ℕ} (pp : 0 < p) (x1 : 1 ≤ x) :
    x∈window p a d H ↔ x∈H ∧ a ≤ row p x ∧ row p x < a+d := by
  have r := (row_iff (i:=row p x) pp x1).mp rfl
  simp only [window,mem_inter,mem_Icc]
  constructor
  · rintro ⟨hx,lo,hi⟩
    refine ⟨hx,?_,?_⟩
    · by_contra! low
      have z := Nat.mul_le_mul_right p (show row p x+1 ≤ a by omega)
      omega
    · by_contra! high
      have z := Nat.mul_le_mul_right p high
      omega
  · rintro ⟨hx,lo,hi⟩
    have z := Nat.mul_le_mul_right p lo
    have z' := Nat.mul_le_mul_right p (show row p x+1 ≤ a+d by omega)
    exact ⟨hx,by omega,by omega⟩

theorem window_budget {p R N a d J : ℕ} {H : Finset ℕ} (pp : 0 < p)
    (fits : R*p ≤ N) (rows_ : a+d ≤ R) (hit : hits p N H) (budget : H.card ≤ R+J) :
    (window p a d H).card ≤ d+J := by
  classical
  have pick (i : ℕ) (hi : i < R) : ∃ y∈H,1 ≤ y ∧ row p y=i := by
    have limit := (Nat.mul_le_mul_right p (show i+1 ≤ R by omega)).trans fits
    rw [Nat.succ_mul] at limit
    have ok : valid p N (i*p+1,1) := by
      change 1 ≤ i*p+1 ∧ 0 < 1 ∧ i*p+1+(p-1)*1 ≤ N
      simp only [Nat.mul_one]; omega
    obtain ⟨t,tp,ht⟩ := hit _ ok
    refine ⟨i*p+1+t,by simpa [sites] using ht,by omega,(row_iff pp (by omega)).mpr ?_⟩
    rw [Nat.succ_mul]; omega
  let X := range R \ Ico a (a+d)
  let f (i : ℕ) := if hi : i < R then (pick i hi).choose else 0
  have spec {i : ℕ} (hi : i∈X) : f i∈H ∧ 1 ≤ f i ∧ row p (f i)=i := by
    have ir := mem_range.mp (mem_sdiff.mp hi).1
    simpa only [f,dif_pos ir] using (pick i ir).choose_spec
  have inj : Set.InjOn f (X:Set ℕ) := by
    intro i hi j hj eq
    rw [←(spec hi).2.2,eq,(spec hj).2.2]
  have disjoint_ : Disjoint (window p a d H) (X.image f) := by
    apply disjoint_left.mpr
    intro y hy hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨_,lo,up⟩ := (window_iff pp (spec hi).2.1).mp hy
    rw [(spec hi).2.2] at lo up
    exact (mem_sdiff.mp hi).2 (mem_Ico.mpr ⟨lo,up⟩)
  have sub : window p a d H ∪ X.image f ⊆ H := by
    apply union_subset inter_subset_left
    intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (spec hi).1
  have cost := card_le_card sub
  rw [card_union_of_disjoint disjoint_,card_image_of_injOn inj] at cost
  have included : Ico a (a+d) ⊆ range R := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le rows_)
  have outside := card_sdiff_add_card_eq_card included
  change X.card+(Ico a (a+d)).card=(range R).card at outside
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,card_range] at outside
  omega

theorem duplicate_cost {p N a d : ℕ} {H S : Finset ℕ} (pp : 0 < p) (dp : 0 < d)
    (fits : (a+d)*p ≤ N) (hit : hits p N H) (sub : S ⊆ window p a d H)
    (duplicate : ∀ x∈S,∃ y∈window p a d H \ S,y%d=x%d) : d+S.card ≤ (window p a d H).card := by
  classical
  let W := window p a d H
  have eq : (a+d)*p=a*p+p*d := by ring
  have all : W.image (·%d)=range d := by
    simpa only [W,window,eq] using full_residues pp dp (by rwa [←eq]) hit
  have cover : W.image (·%d) ⊆ (W\S).image (·%d) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases xs : x∈S
    · obtain ⟨y,hy,he⟩ := duplicate x xs; exact mem_image.mpr ⟨y,hy,he⟩
    · exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,xs⟩,rfl⟩
  have fee := (card_le_card cover).trans card_image_le
  rw [all,card_range] at fee
  have diff := card_sdiff_add_card_eq_card sub
  change (W\S).card+S.card=W.card at diff
  change d+S.card ≤ W.card; omega

#print axioms window_budget
#print axioms duplicate_cost
end Erdos142PrimeRigidity
