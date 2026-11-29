import ContagemTipicaVerificada

/-! Counting by two successive finite container families. Each second-stage
fingerprint is paid for on its own first-stage parent, as in Pollard's
two-stage strategy. The estimates here allow elementary alphabet counting. -/
namespace Erdos142TwoRounds
open Finset Real Erdos142Counting Erdos142CountingTransfer Erdos142Seven Erdos142VerifiedCounting
set_option maxHeartbeats 2700000

private theorem cardinal_cap {n : ℕ} (K : ℝ) {T : Finset (Finset ℕ)}
    (sub : ∀ S ∈ T, S ⊆ Icc 1 n) (size : ∀ S ∈ T, (S.card:ℝ) ≤ K) :
    T.card ≤ (n+1)^(⌊K⌋₊+1) := by
  have cnt := fingerprint_count sub (fun S hs => Nat.le_floor (size S hs))
  exact cnt.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem twice_count {n k : ℕ} (hk : 1 < k) {p q A U : ℝ}
    (pp : 0<p) (qp : 0<q) (a₀ : 0 ≤ A)
    (ps : p ≤ 1/(8*(k:ℝ)^2)) (qs : q ≤ 1/(8*(k:ℝ)^2))
    (outer : ∀ B ⊆ Icc 1 n, Cheap k p B → (B.card:ℝ) ≤ A)
    (inner : ∀ B ⊆ Icc 1 n, Cheap k q B → (B.card:ℝ) ≤ U) :
    (r k n:ℝ)*log 2 ≤ log ((family k n).card:ℝ) ∧
    log ((family k n).card:ℝ) ≤
      (8*(k:ℝ)^2*p*n+8*(k:ℝ)^2*q*A+2)*log ((n:ℝ)+1)+U*log 2 := by
  classical
  let V := Icc 1 n
  have Vsize : V.card=n := by simp [V]
  obtain ⟨T₀,f₀,cover₀,spec₀⟩ := finite_containers hk V pp ps
  choose T₁ f₁ cover₁ spec₁ using fun W : Finset ℕ => finite_containers hk W qp qs
  let K₀ := 8*(k:ℝ)^2*p*n
  let K₁ := 8*(k:ℝ)^2*q*A
  let allowed := V.powerset.filter (fun S => (S.card:ℝ) ≤ K₁)
  let pairs := (T₀ ×ˢ V.powerset).filter (fun z => z.2 ∈ T₁ (f₀ z.1))
  let container (z : Finset ℕ × Finset ℕ) := f₁ (f₀ z.1) z.2
  let C := pairs.image container
  have covers : Covers k n C := by
    intro I hi
    obtain ⟨inside,free⟩ := mem_family.mp hi
    obtain ⟨S,hs,_,inc⟩ := cover₀ I inside free
    obtain ⟨T,ht,tSub,final⟩ := cover₁ (f₀ S) I inc free
    have pr : (S,T)∈pairs := mem_filter.mpr
      ⟨mem_product.mpr ⟨hs,mem_powerset.mpr (tSub.trans inside)⟩,ht⟩
    exact ⟨container (S,T),mem_image_of_mem _ pr,final⟩
  have each (B : Finset ℕ) (hb : B ∈ C) : (B.card:ℝ) ≤ U := by
    obtain ⟨⟨S,T⟩,pr,rfl⟩ := mem_image.mp hb
    obtain ⟨both,ht⟩ := mem_filter.mp pr
    have hs := (mem_product.mp both).1
    have fs := spec₀ S hs
    have ft := spec₁ (f₀ S) T ht
    exact inner _ (ft.2.2.1.trans fs.2.2.1) ft.2.2.2
  have small₀ : T₀.card ≤ (n+1)^(⌊K₀⌋₊+1) :=
    cardinal_cap _ (fun S hs => (spec₀ S hs).1) (fun S hs => by
      have size := (spec₀ S hs).2.1
      simpa only [Vsize,K₀] using size)
  have small₁ : allowed.card ≤ (n+1)^(⌊K₁⌋₊+1) :=
    cardinal_cap _ (fun S hs => mem_powerset.mp (mem_filter.mp hs).1)
      (fun S hs => (mem_filter.mp hs).2)
  have boundPairs : pairs ⊆ T₀ ×ˢ allowed := by
    rintro ⟨S,T⟩ pr
    obtain ⟨both,ht⟩ := mem_filter.mp pr
    obtain ⟨hs,tv⟩ := mem_product.mp both
    have fs := spec₀ S hs
    have ft := spec₁ (f₀ S) T ht
    have cap := outer _ fs.2.2.1 fs.2.2.2
    exact mem_product.mpr ⟨hs,mem_filter.mpr ⟨tv,ft.2.1.trans
      (mul_le_mul_of_nonneg_left cap (by positivity))⟩⟩
  let e := (⌊K₀⌋₊+1)+(⌊K₁⌋₊+1)
  have cnt : C.card ≤ (n+1)^e := calc
    _ ≤ pairs.card := card_image_le
    _ ≤ (T₀ ×ˢ allowed).card := card_le_card boundPairs
    _ = T₀.card*allowed.card := card_product _ _
    _ ≤ (n+1)^(⌊K₀⌋₊+1)*(n+1)^(⌊K₁⌋₊+1) := Nat.mul_le_mul small₀ small₁
    _ = _ := (pow_add ..).symm
  obtain ⟨I,hi,_⟩ := extremizer hk n
  obtain ⟨B,hB,_⟩ := covers I hi
  have cp : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr (show C.Nonempty from ⟨B,hB⟩)
  have logs := log_le_log cp (by exact_mod_cast cnt : (C.card:ℝ) ≤ ((n:ℝ)+1)^e)
  rw [log_pow] at logs
  have ex : (e:ℝ) ≤ K₀+K₁+2 := by
    dsimp [e]
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ K₀ by dsimp [K₀]; positivity),
      Nat.floor_le (show 0 ≤ K₁ by dsimp [K₁]; positivity)]
  have ln : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have h := log_count_bounds hk covers U each
  exact ⟨h.1,h.2.trans (add_le_add (logs.trans (mul_le_mul_of_nonneg_right ex ln)) le_rfl)⟩

#print axioms twice_count
end Erdos142TwoRounds
