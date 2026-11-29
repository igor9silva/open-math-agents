import BlocosTernariosLivres

/-! One infinite k-progression-free set tracks the true extremal function
uniformly at every finite cutoff. The complementary ternary digits control
the partially filled last block. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven Erdos142ScaleLoss
set_option maxHeartbeats 2800000

noncomputable def prefixSet (A : Set ℕ) (n : ℕ) : Finset ℕ := by classical exact (Icc 1 n).filter (·∈A)
noncomputable def count (A : Set ℕ) (n : ℕ) := (prefixSet A n).card

theorem in_prefix {A : Set ℕ} {n x : ℕ} : x∈prefixSet A n ↔ (1≤x ∧ x≤n) ∧ x∈A := by
  classical
  simp [prefixSet]

theorem prefix_mono (A : Set ℕ) {m n : ℕ} (h : m≤n) : count A m≤count A n := by
  apply card_le_card
  intro x hx
  obtain ⟨⟨l,r⟩,a⟩ := in_prefix.mp hx
  exact in_prefix.mpr ⟨⟨l,r.trans h⟩,a⟩

/-- The counting function just before the next block starts. -/
noncomputable def baseCount (k : ℕ) : ℕ→ℕ
  | 0 => 1
  | j+1 => baseCount k j+r k (3^j)

theorem profile_top {F : ℕ→Finset ℕ} {k : ℕ} (fit : Fits F) (sizes : ∀ j,(F j).card=r k (3^j)) (j : ℕ) :
    count (glued F) (3^j)=baseCount k j := by
  classical
  have earlier_piece (q n : ℕ) (h : q≤n) : piece F q⊆prefixSet (glued F) (3^n) := by
    intro x hx
    obtain ⟨xp,xu⟩ := top fit hx
    exact in_prefix.mpr ⟨⟨xp,xu.trans (Nat.pow_le_pow_right (by decide) h)⟩,q,hx⟩
  induction j with
  | zero =>
    have eq : prefixSet (glued F) (3^0)={1} := by
      ext x
      constructor
      · intro h; have := (in_prefix.mp h).1; simp at this; simp; omega
      · intro h; exact earlier_piece 0 0 le_rfl (by simpa [piece] using h)
    change (prefixSet (glued F) (3^0)).card=1
    rw [eq,card_singleton]
  | succ j ih =>
    have eq : prefixSet (glued F) (3^(j+1))=prefixSet (glued F) (3^j) ∪ piece F (j+1) := by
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
            have m := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : j+1≤q)
            omega
      · intro h
        rcases mem_union.mp h with h|h
        · obtain ⟨⟨lo,up⟩,mem⟩ := in_prefix.mp h
          exact in_prefix.mpr ⟨⟨lo,up.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,mem⟩
        · exact earlier_piece _ _ le_rfl h
    have dis : Disjoint (prefixSet (glued F) (3^j)) (piece F (j+1)) := by
      apply disjoint_left.mpr
      intro x p q; have := (in_prefix.mp p).1.2; have := bottom fit q; omega
    have sz : (piece F (j+1)).card=r k (3^j) := (card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)).trans (sizes j)
    change (prefixSet _ _).card=_
    rw [eq,card_union_of_disjoint dis,sz]
    exact congrArg (·+_) ih

theorem top_double {k : ℕ} (hk : 3≤k) (j : ℕ) : r k (3^j)≤2*baseCount k j := by
  induction j with
  | zero => simpa [baseCount] using (interval_cap k 1).trans (by decide : 1≤2)
  | succ j ih =>
    have triple := multiple_upper k 3 (3^j) (by omega)
    rw [pow_succ,Nat.mul_comm (3^j) 3,baseCount]
    omega

/-- Complementary base-three digits sum to 2 in each of the j positions. -/
theorem complementary {k : ℕ} (j x y : ℕ) (h : x+y+1=3^j) :
    r k x+r k y+2≤2*baseCount k j := by
  induction j generalizing x y with
  | zero =>
    simp only [pow_zero] at h
    have zero : r k 0=0 := Nat.eq_zero_of_le_zero (interval_cap k 0)
    simp [show x=0 by omega,show y=0 by omega,baseCount,zero]
  | succ j ih =>
    let L := 3^j
    have eq : x+y+1=3*L := by simpa [pow_succ,L,Nat.mul_comm] using h
    have add (p : ℕ) : r k (L+p)≤r k L+r k p := ProgressionProduct.maxCard_add_le k L p
    have twice (p : ℕ) : r k (2*L+p)≤2*r k L+r k p := by
      have e := add (L+p)
      rw [show L+(L+p)=2*L+p by omega] at e
      have t := add p
      omega
    change _≤2*(baseCount k j+r k L)
    by_cases xx : x<L
    · have yc : 2*L+(y-2*L)=y := by omega
      have cost := twice (y-2*L)
      rw [yc] at cost
      have recur := ih x (y-2*L) (by change _=L; omega)
      omega
    by_cases yy : y<L
    · have xc : 2*L+(x-2*L)=x := by omega
      have cost := twice (x-2*L)
      rw [xc] at cost
      have recur := ih (x-2*L) y (by change _=L; omega)
      omega
    have a := add (x-L)
    have b := add (y-L)
    rw [show L+(x-L)=x by omega] at a
    rw [show L+(y-L)=y by omega] at b
    have recur := ih (x-L) (y-L) (by change _=L; omega)
    omega
end Erdos142TernaryAssembly
