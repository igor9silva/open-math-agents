import ContagemTipicaVerificada

/-! A covering family which can be refined an arbitrary number of times.
Each refinement charges the shorter fingerprint budget of its own parents. -/
namespace Erdos142ContainerFamilies
open Finset Real Erdos142Counting Erdos142CountingTransfer Erdos142VerifiedCounting
set_option maxHeartbeats 1800000

/-- H bounds the logarithm of the number of containers, U their cardinalities. -/
def Budget (k n : ℕ) (H U : ℝ) : Prop :=
  ∃ C : Finset (Finset ℕ), Covers k n C ∧
    (∀ B ∈ C, B ⊆ Icc 1 n ∧ (B.card:ℝ) ≤ U) ∧ log (C.card:ℝ) ≤ H

theorem initial (k n : ℕ) : Budget k n 0 n := by
  classical
  refine ⟨{Icc 1 n},?_,?_,by simp⟩
  · exact fun A ha => ⟨_,mem_singleton_self _,(mem_family.mp ha).1⟩
  · intro B hB
    obtain rfl := mem_singleton.mp hB
    simp

theorem enlarge {k n : ℕ} {H U H' U' : ℝ} (b : Budget k n H U)
    (h : H ≤ H') (u : U ≤ U') : Budget k n H' U' := by
  obtain ⟨C,cov,size,cnt⟩ := b
  exact ⟨C,cov,fun B hb => ⟨(size B hb).1,(size B hb).2.trans u⟩,cnt.trans h⟩

theorem refine_cover {k n : ℕ} (hk : 1 < k) {H A U p : ℝ} (prev : Budget k n H A)
    (hp : 0<p) (small : p ≤ 1/(8*(k:ℝ)^2))
    (upper : ∀ B ⊆ Icc 1 n, Cheap k p B → (B.card:ℝ) ≤ U) :
    Budget k n (H + (8*(k:ℝ)^2*p*A+1)*log ((n:ℝ)+1)) U := by
  classical
  obtain ⟨C,oldcover,oldsize,oldcnt⟩ := prev
  choose T f cover spec using fun W : Finset ℕ => finite_containers hk W hp small
  let child := fun W => (T W).image (f W)
  let D := C.biUnion child
  have covers : Covers k n D := by
    intro I hi
    obtain ⟨V,hv,iv⟩ := oldcover I hi
    obtain ⟨S,hs,_,is⟩ := cover V I iv (mem_family.mp hi).2
    exact ⟨f V S,mem_biUnion.mpr ⟨V,hv,mem_image_of_mem _ hs⟩,is⟩
  have size (B : Finset ℕ) (hb : B ∈ D) : B ⊆ Icc 1 n ∧ (B.card:ℝ) ≤ U := by
    obtain ⟨V,hv,hb⟩ := mem_biUnion.mp hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨_,_,sub,cheap⟩ := spec V S hs
    have inside := sub.trans (oldsize V hv).1
    exact ⟨inside,upper _ inside cheap⟩
  obtain ⟨I,hi,_⟩ := extremizer hk n
  obtain ⟨V,hv,_⟩ := oldcover I hi
  obtain ⟨B,hb,_⟩ := covers I hi
  have cp : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr (show C.Nonempty from ⟨V,hv⟩)
  have dp : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨B,hb⟩)
  let K := 8*(k:ℝ)^2*p*A
  have a₀ := (Nat.cast_nonneg V.card (α:=ℝ)).trans (oldsize V hv).2
  have k₀ : 0 ≤ K := by dsimp [K]; positivity
  let e := ⌊K⌋₊+1
  have countV (W : Finset ℕ) (hw : W ∈ C) : (child W).card ≤ (n+1)^e := by
    have wc := fingerprint_count (fun S hs => (spec W S hs).1.trans (oldsize W hw).1)
      (fun S hs => Nat.le_floor ((spec W S hs).2.1.trans
        (mul_le_mul_of_nonneg_left (oldsize W hw).2 (by positivity))))
    exact card_image_le.trans (wc.trans (Nat.pow_le_pow_right (by omega) (by dsimp [e,K]; omega)))
  have cnt : D.card ≤ C.card*(n+1)^e := calc
    _ ≤ ∑ W ∈ C, (child W).card := card_biUnion_le
    _ ≤ ∑ _W ∈ C, (n+1)^e := sum_le_sum countV
    _ = _ := by simp
  have logs := log_le_log dp (by exact_mod_cast cnt : (D.card:ℝ) ≤ (C.card:ℝ)*((n:ℝ)+1)^e)
  rw [log_mul cp.ne' (by positivity),log_pow] at logs
  have el : (e:ℝ) ≤ K+1 := by dsimp [e]; push_cast; linarith only [Nat.floor_le k₀]
  have ln : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨D,covers,size,logs.trans (add_le_add oldcnt (mul_le_mul_of_nonneg_right el ln))⟩

#print axioms refine_cover
end Erdos142ContainerFamilies
