import NumeroDeReparosNumaCadeia

/-! Exact minimum for a run of centers on a line truncated at either end. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1800000

def Clipped (p m L R : ℕ) (H : Finset ℕ) : Prop :=
  (∀ i < m,(i+1)*p ∉ H) ∧ ∀ i < m,∀ s, p-L ≤ s → s+p ≤ m*p+R+1 →
    s ≤ (i+1)*p → (i+1)*p < s+p → ∃ y∈H,s≤y ∧ y<s+p

def clippedCost (p m L R : ℕ) :=
  m-1 + (if p-1≤L+R then 1 else 0) + (if L=p-1 ∧ R=p-1 then 1 else 0)

def clippedColumn (p m L R h : ℕ) : Finset ℕ :=
  (Icc (p-L) (m*p+R)).filter (fun y => y%p=h)

theorem clipped_covers {p h : ℕ} (h0 : 0<h) (small : h<p) (m L R : ℕ) :
    Clipped p m L R (clippedColumn p m L R h) := by
  constructor
  · intro i _ mem
    have eq := (mem_filter.mp mem).2
    simp only [Nat.mul_mod_left] at eq
    omega
  · intro _ _ s low high _ _
    let q:=s/p
    let r:=s%p
    have qr : q*p+r=s := by simpa only [q,r,Nat.mul_comm] using Nat.div_add_mod s p
    have rp : r<p := Nat.mod_lt _ (by omega)
    have slot (k : ℕ) (ls : s≤k*p+h) (rs : k*p+h<s+p) :
        ∃ y∈clippedColumn p m L R h,s≤y ∧ y<s+p := by
      refine ⟨k*p+h,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,ls,rs⟩
      simp [Nat.add_mod,Nat.mod_eq_of_lt small]
    by_cases before : r≤h
    · exact slot q (by omega) (by omega)
    · apply slot (q+1) <;> rw [Nat.add_mul,Nat.one_mul] <;> omega

private theorem card_column {p m L R h : ℕ} (hp : h<p) (hr : R<p) :
    (clippedColumn p m L R h).card =
      (if R<h then m else m+1) - (if h<p-L then 1 else 0) := by
  let lo:=if h<p-L then 1 else 0
  let hi:=if R<h then m else m+1
  have coord (k : ℕ) : (p-L≤k*p+h ∧ k*p+h ≤ m*p+R) ↔ lo≤k ∧ k<hi := by
    have left : p-L≤k*p+h ↔ lo≤k := by
      cases k with
      | zero => simp only [Nat.zero_mul,Nat.zero_add,lo]; split <;> omega
      | succ k =>
        rw [Nat.succ_mul]
        dsimp only [lo];split <;> omega
    have right : k*p+h ≤ m*p+R ↔ k<hi := by
      rcases lt_trichotomy k m with less|rfl|more
      · have mult := Nat.mul_le_mul_right p (show k+1 ≤ m by omega)
        rw [Nat.add_mul,Nat.one_mul] at mult
        dsimp only [hi];split <;> omega
      · dsimp only [hi];split <;> omega
      · have mult := Nat.mul_le_mul_right p (show m+1≤k by omega)
        rw [Nat.add_mul,Nat.one_mul] at mult
        dsimp only [hi];split <;> omega
    exact and_congr left right
  have form : clippedColumn p m L R h=(Ico lo hi).image (fun k => k*p+h) := by
    ext y
    constructor
    · intro hy
      obtain ⟨within,res⟩:=mem_filter.mp hy
      have write:=Nat.div_add_mod y p
      rw [Nat.mul_comm p (y/p),res] at write
      refine mem_image.mpr ⟨y/p,mem_Ico.mpr ((coord _).mp ?_),write⟩
      rw [write]
      exact mem_Icc.mp within
    · intro hy
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hy
      exact mem_filter.mpr ⟨mem_Icc.mpr ((coord k).mpr (mem_Ico.mp hk)),by simp [Nat.add_mod,Nat.mod_eq_of_lt hp]⟩
  rw [form,card_image_of_injective, Nat.card_Ico]
  intro k j eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<p) (Nat.add_right_cancel eq)

private theorem tiled_lower {p m L R first n : ℕ} {H : Finset ℕ} (hit : Clipped p m L R H)
    (p0 : 0<p) (pos : 0<first) (left : p-L≤first) (start : first≤p)
    (number : n ≤ m) (fits : first+n*p ≤ m*p+R+1) : n≤H.card := by
  have sub : range n⊆H.image (fun y => (y-first)/p) := by
    intro i hi
    have small:=mem_range.mp hi
    have next:=Nat.mul_le_mul_right p (show i+1≤n by omega)
    rw [Nat.add_mul,Nat.one_mul] at next
    obtain ⟨y,hy,lo,up⟩:=hit.2 i (by omega) (first+i*p) (by omega)
      (by omega) (by rw [Nat.add_mul,Nat.one_mul];omega) (by rw [Nat.add_mul,Nat.one_mul];omega)
    exact mem_image.mpr ⟨y,hy,Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,Nat.one_mul];omega)⟩
  simpa only [card_range] using (card_le_card sub).trans card_image_le

theorem clipped_lower {p m L R : ℕ} (hp : 2≤p) (hm : 0 < m) (lp : L<p) (rp : R<p)
    {H : Finset ℕ} (hit : Clipped p m L R H) : clippedCost p m L R≤H.card := by
  by_cases full : L=p-1 ∧ R=p-1
  · obtain ⟨rfl,rfl⟩:=full
    have restores : Repairs p (range m) H := by
      intro i hi
      have small:=mem_range.mp hi
      refine ⟨hit.1 i small,?_⟩
      intro s lo up
      have cap:=Nat.mul_le_mul_right p (show i+1 ≤ m by omega)
      have mid : p≤(i+1)*p := by rw [Nat.add_mul,Nat.one_mul];omega
      exact hit.2 i small s (by omega) (by omega) lo up
    have bound:=lower hp restores
    rw [card_range,ends_range hm,card_singleton] at bound
    simp only [clippedCost, and_self, if_true]
    split <;> omega
  · by_cases far : p-1≤L+R
    · have bound:=tiled_lower (first:=p-L) (n:=m) hit (by omega) (by omega) le_rfl
        (by omega) le_rfl (by omega)
      simp only [clippedCost,if_pos far,if_neg full]
      omega
    · have fit : p+(m-1)*p=m*p := by
        conv_rhs => rw [show m=m-1+1 by omega,Nat.add_mul,Nat.one_mul]
        omega
      have bound:=tiled_lower (first:=p) (n:=m-1) hit (by omega) (by omega) (by omega)
        le_rfl (by omega) (by omega)
      simpa only [clippedCost,if_neg far,if_neg full,Nat.add_zero] using bound

/-- All p-windows through the m retained sites p,2p,...,mp inside
[p-L,mp+R] can be repaired optimally in one nonzero column. The formula
also covers lines shorter than p. -/
theorem exact_clipped {p m L R : ℕ} (hp : 2≤p) (hm : 0 < m) (lp : L<p) (rp : R<p) :
    ∃ h,0<h ∧ h<p ∧ Clipped p m L R (clippedColumn p m L R h) ∧
      (clippedColumn p m L R h).card=clippedCost p m L R ∧
      ∀ H,Clipped p m L R H → clippedCost p m L R≤H.card := by
  have choose (h : ℕ) (pos : 0<h) (small : h<p)
      (eq : (if R<h then m else m+1)-(if h<p-L then 1 else 0)=clippedCost p m L R) :
      Clipped p m L R (clippedColumn p m L R h) ∧
      (clippedColumn p m L R h).card=clippedCost p m L R ∧
      ∀ H,Clipped p m L R H → clippedCost p m L R≤H.card :=
    ⟨clipped_covers pos small _ _ _,(card_column small rp).trans eq,fun _ => clipped_lower hp hm lp rp⟩
  by_cases full : L=p-1 ∧ R=p-1
  · refine ⟨1,by omega,by omega,choose _ (by omega) (by omega) ?_⟩
    simp only [clippedCost,if_pos full]
    split_ifs <;> omega
  · by_cases far : p-1≤L+R
    · by_cases left : L=p-1
      · refine ⟨p-1,by omega,by omega,choose _ (by omega) (by omega) ?_⟩
        simp only [clippedCost,if_neg full,if_pos far]
        split_ifs <;> omega
      · refine ⟨1,by omega,by omega,choose _ (by omega) (by omega) ?_⟩
        simp only [clippedCost,if_neg full,if_pos far]
        split_ifs <;> omega
    · refine ⟨R+1,by omega,by omega,choose _ (by omega) (by omega) ?_⟩
      simp only [clippedCost,if_neg full,if_neg far]
      split_ifs <;> omega

#print axioms exact_clipped
end Erdos142ChainRepair
