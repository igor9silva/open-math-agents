import ComprimentoDaJanelaDiagonal
import JanelasCheiasDeResiduos
import Mathlib.Data.ZMod.Basic

/-! In 555tery's prefix continuation, matched values may lie in earlier
rows. The next value is forced by the primorial if too few unmatched
holes remain. Signed values permit a polynomial to leave the interval. -/
namespace Erdos142Continuation
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

def matched (p v k : ℕ) (H : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  Set.InjOn f (range k : Set ℕ) ∧
    ∀ i,i < k → ∃ y∈window p v (i+1) H,f i=(y:ℤ)

def available (p v k : ℕ) (H : Finset ℕ) (f : ℕ → ℤ) :=
  ((window p v (k+1) H).image (fun y : ℕ => (y:ℤ))) \ (range k).image f

theorem window_mono (p v : ℕ) {a b : ℕ} (ab : a ≤ b) (H : Finset ℕ) :
    window p v a H⊆window p v b H := by
  apply inter_subset_inter_left
  apply Icc_subset_Icc_right
  exact Nat.mul_le_mul_right p (Nat.add_le_add_left ab v)

theorem available_count {p v k : ℕ} {H : Finset ℕ} {f : ℕ → ℤ}
    (prev : matched p v k H f) : (available p v k H f).card ≤ 1+rowSurplus p v (k+1) H := by
  have incl : (range k).image f⊆(window p v (k+1) H).image (fun y : ℕ => (y:ℤ)) := by
    intro z hz;obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := prev.2 i (mem_range.mp hi)
    exact mem_image.mpr ⟨y,window_mono p v (a:=i+1) (b:=k+1) (by have := mem_range.mp hi;omega) H hy,eq.symm⟩
  have total := card_sdiff_add_card_eq_card incl
  change (available p v k H f).card+((range k).image f).card=_ at total
  rw [card_image_of_injOn prev.1,card_range] at total
  have cap := (card_image_le (f:=fun y : ℕ => (y:ℤ)) (s:=window p v (k+1) H)).trans (window_by_surplus p v (k+1) H)
  omega

theorem prime_witness {p N v k ell : ℕ} {H : Finset ℕ} {f : ℕ → ℤ}
    (pp : 0 < p) (room : (v+(k+1))*p ≤ N) (hit : hits p N H)
    (prev : matched p v k H f) (prime : ell.Prime) (ek : ell ≤ k)
    (separates : ∀ i,i < k → k < i+ell → (f i:ZMod ell)≠(f k:ZMod ell)) :
    ∃ y∈available p v k H f,(ell:ℤ) ∣ f k-y := by
  let t:=k+1-ell
  let start_:=(v+t)*p
  let : NeZero ell:=⟨prime.ne_zero⟩
  have ep := prime.pos
  have edge : start_+p*ell=(v+(k+1))*p := by
    rw [Nat.mul_comm p ell];dsimp only [start_];rw [←Nat.add_mul];congr 1;dsimp only [t];omega
  have all_ := full_residues pp ep (start:=start_) (edge ▸ room) hit
  have in_ : ((f k:ZMod ell).val)∈range ell := mem_range.mpr (ZMod.val_lt _)
  rw [←all_] at in_
  obtain ⟨y,hy,same⟩ := mem_image.mp in_
  obtain ⟨inh,loc⟩ := mem_inter.mp hy
  obtain ⟨low,high⟩ := mem_Icc.mp loc
  have eq : (y:ZMod ell)=(f k:ZMod ell) := ZMod.val_injective _ (by simpa only [ZMod.val_natCast] using same)
  have inc : y∈window p v (k+1) H := by
    have left_ : v*p ≤ start_ := Nat.mul_le_mul_right p (Nat.le_add_right ..)
    exact mem_inter.mpr ⟨inh,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have unused : (y:ℤ)∉(range k).image f := by
    intro present;obtain ⟨i,hi,value⟩ := mem_image.mp present
    have ik := mem_range.mp hi
    by_cases early : i+1 ≤ t
    · obtain ⟨z,hz,ez⟩ := prev.2 i ik
      have before := (mem_Icc.mp (mem_inter.mp hz).2).2
      have cap : (v+(i+1))*p ≤ start_ := Nat.mul_le_mul_right p (Nat.add_le_add_left early v)
      have same_ : z=y := by exact_mod_cast ez.symm.trans value
      omega
    · apply separates i ik (by dsimp only [t] at early;omega)
      rw [value,Int.cast_natCast];exact eq
  refine ⟨y,mem_sdiff.mpr ⟨mem_image_of_mem _ inc,unused⟩,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast;rw [eq];ring

theorem primorial_forces_next {p N v k M : ℕ} {H : Finset ℕ} {f : ℕ → ℤ}
    (pp : 0 < p) (room : (v+(k+1))*p ≤ N) (hit : hits p N H)
    (prev : matched p v k H f)
    (separates : ∀ ell,ell.Prime → ell ≤ k → ∀ i,i < k → k < i+ell → (f i:ZMod ell)≠(f k:ZMod ell))
    (height : ∀ y∈available p v k H f,(f k-y).natAbs ≤ M) (pos : 0 < M)
    (budget : M^(1+rowSurplus p v (k+1) H) < primorial k) :
    matched p v (k+1) H f := by
  classical
  let U:=available p v k H f
  let diff (y : ℤ) := (f k-y).natAbs
  have found : f k∈U := by
    by_contra missing
    let z := ∏ y∈U,diff y
    have positive : 0 < z := by
      apply prod_pos;intro y hy
      exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun e => missing (e ▸ hy)))
    have incl : Nat.primesLE k ⊆ z.primeFactors := by
      intro ell he
      obtain ⟨ek,prime⟩ := Nat.mem_primesLE.mp he
      obtain ⟨y,hy,div⟩ := prime_witness pp room hit prev prime ek (separates ell prime ek)
      have dv : ell∣z := (Int.ofNat_dvd_left.mp div).trans (dvd_prod_of_mem diff hy)
      exact Nat.mem_primeFactors.mpr ⟨prime,dv,positive.ne'⟩
    have div := (prod_dvd_prod_of_subset _ _ id incl).trans (Nat.prod_primeFactors_dvd z)
    have lower : primorial k ≤ z := Nat.le_of_dvd positive div
    have bound : z ≤ M^U.card := by
      calc
        _ ≤ ∏ _y∈U,M := Finset.prod_le_prod' (fun y hy => height y hy)
        _ = _ := by simp
    have scale := Nat.pow_le_pow_right pos (available_count prev)
    exact budget.not_ge (lower.trans (bound.trans scale))
  obtain ⟨site,unused⟩ := mem_sdiff.mp found
  obtain ⟨y,hy,eq⟩ := mem_image.mp site
  constructor
  · intro i hi t ht same
    have ik := mem_range_succ_iff.mp hi
    have tk := mem_range_succ_iff.mp ht
    by_cases ie : i=k
    · by_contra ne
      apply unused;exact mem_image.mpr ⟨t,mem_range.mpr (by omega),ie ▸ same.symm⟩
    by_cases te : t=k
    · exact False.elim (unused (mem_image.mpr ⟨i,mem_range.mpr (by omega),te ▸ same⟩))
    exact prev.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) same
  · intro i hi
    by_cases eqi : i=k
    · subst i;exact ⟨y,hy,eq.symm⟩
    · exact prev.2 i (by omega)

#print axioms primorial_forces_next
end Erdos142Continuation
