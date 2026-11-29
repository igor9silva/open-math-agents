import BlocosComLacunas
import UmaTestemunhaParaTodosOsIntervalos

namespace Erdos142NarrowGaps
open Finset Erdos142Seven Erdos142ScaleLoss
open Erdos142TernaryAssembly (count prefixSet in_prefix prefix_mono)
set_option maxHeartbeats 2400000
/-- The counting function just before the next block starts. -/
noncomputable def baseline (b k : ℕ) : ℕ→ℕ
  | 0 => b+1
  | j+1 => baseline b k j+r k (b*2^j)

theorem profile_top {b : ℕ} {F : ℕ→Finset ℕ} {k : ℕ} (fit : Fits b F) (sizes : ∀ j,(F j).card=r k (b*2^j)) (j : ℕ) :
    count (unionSet b F) ((b+1)*2^j)=baseline b k j := by
  classical
  have earlier_piece (q n : ℕ) (h : q≤n) : piece b F q⊆prefixSet (unionSet b F) ((b+1)*2^n) := by
    intro x hx
    obtain ⟨xp,xu⟩ := top fit hx
    exact in_prefix.mpr ⟨⟨xp,xu.trans (Nat.mul_le_mul_left (b+1) (Nat.pow_le_pow_right (by decide) h))⟩,q,hx⟩
  induction j with
  | zero =>
    have eq : prefixSet (unionSet b F) ((b+1)*2^0)=Icc 1 (b+1) := by
      ext x
      constructor
      · intro hx; exact mem_Icc.mpr (by simpa using (in_prefix.mp hx).1)
      · intro hx; exact in_prefix.mpr ⟨by simpa using mem_Icc.mp hx,0,hx⟩
    change (prefixSet _ _).card=_
    rw [eq]
    simp [baseline]
  | succ j ih =>
    have eq : prefixSet (unionSet b F) ((b+1)*2^(j+1))=prefixSet (unionSet b F) ((b+1)*2^j) ∪ piece b F (j+1) := by
      ext x
      constructor
      · intro h
        obtain ⟨⟨lo,up⟩,q,hq⟩ := in_prefix.mp h
        rcases lt_trichotomy q (j+1) with lt|eq|gt
        · exact mem_union_left _ (earlier_piece _ _ (by omega) hq)
        · exact mem_union_right _ (eq ▸ hq)
        · cases q with
          | zero => omega
          | succ q =>
            have big := bottom fit hq
            have m := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : j+1≤q)
            have le := Nat.mul_le_mul_left (b+1) m
            have le' : (b+1)*2^q ≤ (b+2)*2^q := Nat.mul_le_mul_right _ (by omega)
            omega
      · intro h
        rcases mem_union.mp h with h|h
        · obtain ⟨⟨lo,up⟩,mem⟩ := in_prefix.mp h
          exact in_prefix.mpr ⟨⟨lo,up.trans (Nat.mul_le_mul_left (b+1) (Nat.pow_le_pow_right (by decide) (by omega)))⟩,mem⟩
        · exact earlier_piece _ _ le_rfl h
    have dis : Disjoint (prefixSet (unionSet b F) ((b+1)*2^j)) (piece b F (j+1)) := by
      apply disjoint_left.mpr
      intro x p q; have := (in_prefix.mp p).1.2; have := bottom fit q
      have le : (b+1)*2^j ≤ (b+2)*2^j := Nat.mul_le_mul_right _ (by omega)
      omega
    have sz : (piece b F (j+1)).card=r k (b*2^j) := (card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).trans (sizes j)
    change (prefixSet _ _).card=_
    rw [eq,card_union_of_disjoint dis,sz]
    exact congrArg (·+_) ih

theorem top_bound (b k j : ℕ) : r k (b*2^j) ≤ baseline b k j := by
  induction j with
  | zero => simpa [baseline] using (interval_cap k b).trans (Nat.le_succ b)
  | succ j ih =>
    let W := b*2^j
    have h : r k (W+W) ≤ r k W+r k W := ProgressionProduct.maxCard_add_le k _ _
    rw [show W+W=b*2^(j+1) by dsimp [W]; rw [pow_succ]; ring] at h
    change r k _ ≤ baseline b k j+r k W
    change r k W ≤ _ at ih
    omega

theorem complementary (b k j x y : ℕ) (eq : x+y+1=b*2^j) : r k x+r k y+2 ≤ baseline b k j := by
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at eq
    have a := interval_cap k x
    have u := interval_cap k y
    change _ ≤ b+1
    omega
  | succ j ih =>
    let W := b*2^j
    have eq' : x+y+1=2*W := eq.trans (by dsimp [W]; rw [pow_succ]; ring)
    change _ ≤ baseline b k j+r k W
    by_cases xx : W ≤ x
    · have cost : r k (W+(x-W)) ≤ r k W+r k (x-W) := ProgressionProduct.maxCard_add_le k _ _
      rw [Nat.add_sub_of_le xx] at cost
      have h := ih (x-W) y (by change _=W; omega)
      omega
    · have yy : W ≤ y := by omega
      have cost : r k (W+(y-W)) ≤ r k W+r k (y-W) := ProgressionProduct.maxCard_add_le k _ _
      rw [Nat.add_sub_of_le yy] at cost
      have h := ih x (y-W) (by change _=W; omega)
      omega

#print axioms complementary
end Erdos142NarrowGaps
