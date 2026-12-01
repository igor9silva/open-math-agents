import BlocosDiadicosLivres
import UmaTestemunhaParaTodosOsIntervalos

namespace Erdos142DyadicAssembly
open Finset Erdos142Seven Erdos142ScaleLoss
open Erdos142TernaryAssembly (count prefixSet in_prefix prefix_mono)
set_option maxHeartbeats 2400000
/-- The counting function just before the next block starts. -/
noncomputable def baseCount (k : ℕ) : ℕ→ℕ
  | 0 => 2
  | j+1 => baseCount k j+r k (2^j)

theorem profile_top {F : ℕ→Finset ℕ} {k : ℕ} (fit : Fits F) (sizes : ∀ j,(F j).card=r k (2^j)) (j : ℕ) :
    count (glued F) (2*2^j)=baseCount k j := by
  classical
  have earlier_piece (q n : ℕ) (h : q≤n) : piece F q⊆prefixSet (glued F) (2*2^n) := by
    intro x hx
    obtain ⟨xp,xu⟩ := top fit hx
    exact in_prefix.mpr ⟨⟨xp,xu.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) h))⟩,q,hx⟩
  induction j with
  | zero =>
    have eq : prefixSet (glued F) (2*2^0)=Icc 1 2 := by
      ext x
      constructor
      · intro hx; exact mem_Icc.mpr (by simpa using (in_prefix.mp hx).1)
      · intro hx; exact in_prefix.mpr ⟨by simpa using mem_Icc.mp hx,0,hx⟩
    change (prefixSet _ _).card=_
    rw [eq]
    simp [baseCount]
  | succ j ih =>
    have eq : prefixSet (glued F) (2*2^(j+1))=prefixSet (glued F) (2*2^j) ∪ piece F (j+1) := by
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
            omega
      · intro h
        rcases mem_union.mp h with h|h
        · obtain ⟨⟨lo,up⟩,mem⟩ := in_prefix.mp h
          exact in_prefix.mpr ⟨⟨lo,up.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))⟩,mem⟩
        · exact earlier_piece _ _ le_rfl h
    have dis : Disjoint (prefixSet (glued F) (2*2^j)) (piece F (j+1)) := by
      apply disjoint_left.mpr
      intro x p q; have := (in_prefix.mp p).1.2; have := bottom fit q; omega
    have sz : (piece F (j+1)).card=r k (2^j) := (card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).trans (sizes j)
    change (prefixSet _ _).card=_
    rw [eq,card_union_of_disjoint dis,sz]
    exact congrArg (·+_) ih

theorem top_bound (k j : ℕ) : r k (2^j) ≤ baseCount k j := by
  induction j with
  | zero => simpa [baseCount] using (interval_cap k 1).trans (by decide : 1≤2)
  | succ j ih =>
    have h : r k (2^j+2^j) ≤ r k (2^j)+r k (2^j) := ProgressionProduct.maxCard_add_le k _ _
    rw [show 2^j+2^j=2^(j+1) by rw [pow_succ]; ring] at h
    rw [baseCount]
    omega

theorem complementary (k j x y : ℕ) (eq : x+y+1=2^j) : r k x+r k y+2 ≤ baseCount k j := by
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero] at eq
    have z : r k 0=0 := Nat.eq_zero_of_le_zero (interval_cap k 0)
    simp [show x=0 by omega,show y=0 by omega,z,baseCount]
  | succ j ih =>
    let L := 2^j
    have eq' : x+y+1=2*L := by simpa [pow_succ,L,Nat.mul_comm] using eq
    change _ ≤ baseCount k j+r k L
    by_cases xx : L ≤ x
    · have cost : r k (L+(x-L)) ≤ r k L+r k (x-L) := ProgressionProduct.maxCard_add_le k _ _
      rw [Nat.add_sub_of_le xx] at cost
      have prior := ih (x-L) y (by change _=L; omega)
      omega
    · have yy : L ≤ y := by omega
      have cost : r k (L+(y-L)) ≤ r k L+r k (y-L) := ProgressionProduct.maxCard_add_le k _ _
      rw [Nat.add_sub_of_le yy] at cost
      have prior := ih x (y-L) (by change _=L; omega)
      omega

#print axioms complementary
end Erdos142DyadicAssembly
