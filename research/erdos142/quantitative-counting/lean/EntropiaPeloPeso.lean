import FamiliasDeRecipientes
import ContagemComPesos
import GradesDiadicas

/-! Entropy of sparse fingerprints measured on their own parent set.
Weighting every subset by p to the power of its size eliminates the ambient
alphabet and gives the usual p log(1/p) bound, including empty parents. -/
namespace Erdos142ContainerFamilies
open Finset Real Erdos142Counting Erdos142CountingTransfer Erdos142VerifiedCounting
  Erdos142DyadicGrid Erdos142WeightedCounting
set_option maxHeartbeats 2000000

theorem weighted_fingerprints {W : Finset ℕ} {T : Finset (Finset ℕ)} {k h : ℕ}
    (inside : ∀ S ∈ T, S⊆W) (size : ∀ S ∈ T, (S.card:ℝ) ≤ 8*(k:ℝ)^2*rate h*W.card) :
    (T.card:ℝ) ≤ exp ((W.card:ℝ)*rate h*(1+8*(k:ℝ)^2*h)) := by
  let p := rate h
  let M := 8*(k:ℝ)^2*p*W.card
  have pp : 0<p := by dsimp [p,rate]; positivity
  have pu : p≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have lp := log_nonpos pp.le pu
  have sub : T⊆W.powerset := fun S hs => mem_powerset.mpr (inside S hs)
  have weigh : (T.card:ℝ)*exp (M*log p) ≤ (1+p)^W.card := calc
    _ = ∑ _S ∈ T, exp (M*log p) := by simp
    _ ≤ ∑ S ∈ T,p^S.card := by
      apply sum_le_sum
      intro S hs
      rw [←exp_log (pow_pos pp S.card),log_pow]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (size S hs) lp)
    _ ≤ ∑ S ∈ W.powerset,p^S.card := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := weights_powerset W p
  have raw : (T.card:ℝ) ≤ exp ((W.card:ℝ)*log (1+p)-M*log p) := by
    rw [exp_sub,exp_nat_mul,exp_log (by positivity : 0<1+p)]
    exact (le_div_iff₀ (exp_pos _)).mpr weigh
  have logp : log p= -(h:ℝ)*log 2 := by
    dsimp [p,rate]; rw [log_div (by norm_num) (by positivity),log_one,log_pow]; ring
  have tiny : log (1+p)≤p := by linarith only [log_le_sub_one_of_pos (by positivity : 0<1+p)]
  apply raw.trans (exp_le_exp.mpr _)
  rw [logp]
  change (W.card:ℝ)*log (1+p)-M*(-(h:ℝ)*log 2) ≤ (W.card:ℝ)*p*(1+8*(k:ℝ)^2*h)
  have m₀ : 0≤M := by dsimp [M]; positivity
  have bill := mul_le_mul_of_nonneg_left log_two_bounds.2 (mul_nonneg m₀ (Nat.cast_nonneg (α:=ℝ) h))
  dsimp only [M] at bill ⊢
  nlinarith only [bill,mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg (α:=ℝ) W.card)]

theorem refine_rate {k n h : ℕ} (hk : 1<k) {H A U : ℝ} (prev : Budget k n H A)
    (small : rate h ≤ 1/(8*(k:ℝ)^2))
    (upper : ∀ B ⊆ Icc 1 n, Cheap k (rate h) B → (B.card:ℝ) ≤ U) :
    Budget k n (H+A*rate h*(1+8*(k:ℝ)^2*h)) U := by
  classical
  obtain ⟨C,oldcover,oldsize,oldcnt⟩ := prev
  choose T f cover spec using fun W : Finset ℕ => finite_containers hk W
    (show 0<rate h by dsimp [rate]; positivity) small
  let child := fun W => (T W).image (f W)
  let D := C.biUnion child
  let a := A*rate h*(1+8*(k:ℝ)^2*h)
  have covers : Covers k n D := by
    intro I hi
    obtain ⟨V,hv,iv⟩ := oldcover I hi
    obtain ⟨S,hs,_,inc⟩ := cover V I iv (mem_family.mp hi).2
    exact ⟨f V S,mem_biUnion.mpr ⟨V,hv,mem_image_of_mem _ hs⟩,inc⟩
  have size (B : Finset ℕ) (hb : B∈D) : B⊆Icc 1 n ∧ (B.card:ℝ)≤U := by
    obtain ⟨V,hv,hb⟩ := mem_biUnion.mp hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨_,_,s,c⟩ := spec V S hs
    have inc := s.trans (oldsize V hv).1
    exact ⟨inc,upper _ inc c⟩
  have each (W : Finset ℕ) (hw : W∈C) : ((child W).card:ℝ) ≤ exp a := calc
    _ ≤ ((T W).card:ℝ) := by exact_mod_cast (card_image_le (s:=T W) (f:=f W))
    _ ≤ _ := weighted_fingerprints (fun S hs => (spec W S hs).1) (fun S hs => (spec W S hs).2.1)
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (oldsize W hw).2 (by dsimp [rate]; positivity)) (by positivity))
  have sum : (D.card:ℝ) ≤ (C.card:ℝ)*exp a := calc
    _ ≤ ∑ W ∈ C, ((child W).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=C) (t:=child))
    _ ≤ ∑ _W ∈ C, exp a := sum_le_sum each
    _ = _ := by simp
  obtain ⟨I,hi,_⟩ := extremizer hk n
  obtain ⟨V,hv,_⟩ := oldcover I hi
  obtain ⟨B,hb,_⟩ := covers I hi
  have cp : 0<(C.card:ℝ) := by exact_mod_cast card_pos.mpr (show C.Nonempty from ⟨V,hv⟩)
  have dp : 0<(D.card:ℝ) := by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨B,hb⟩)
  have logs := log_le_log dp sum
  rw [log_mul cp.ne' (exp_pos _).ne',log_exp] at logs
  exact ⟨D,covers,size,logs.trans (add_le_add oldcnt le_rfl)⟩

#print axioms weighted_fingerprints
#print axioms refine_rate
end Erdos142ContainerFamilies
