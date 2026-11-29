import FormulaDoPrimeiroHorizonte

/-! Exact values of the interval extremal function throughout the first qk
positions when a q-hole competitor exists at qk. -/
namespace Erdos142DivisorProfile
open Finset Erdos142Seven Erdos142FirstThreshold Erdos142FirstDivisor Erdos142TernaryAssembly
open Erdos142FirstExtension Erdos142EvenGrid
set_option maxHeartbeats 1400000

private theorem tail {k q h n M : ℕ} (hk : 1 < k) (qh : q ≤ h) (hn : h ≤ n) (fit : n ≤ M)
    (cost : r k h ≤ h-q) (competitor : M-q ≤ r k M) : r k n=n-q := by
  have hi := subadditive k h (n-h) hk
  have lo := subadditive k n (M-n) hk
  rw [show h+(n-h)=n by omega] at hi
  rw [show n+(M-n)=M by omega] at lo
  have s := Erdos142ScaleLoss.interval_cap k (n-h)
  have t := Erdos142ScaleLoss.interval_cap k (M-n)
  omega

theorem odd_profile {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (competitor : q*m-q ≤ r m (q*m))
    {n : ℕ} (fit : n ≤ q*m) : r m n=n-(if n ≤ q*(m-1) then n/m else q) := by
  split_ifs with early
  · obtain ⟨_,_,all⟩ := odd_exact hm hq units
    exact (all n early).2
  · have bound := Nat.le_mul_of_pos_right q (show 0 < m-1 by omega)
    exact tail hm (by omega) (by omega) fit (odd_threshold hm hq div) competitor

private theorem next_even {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) : r (m+1) (q*m+1)=q*m+1-(q-1) := by
  let S := extended m q
  let G := initial m q
  let M := markers m (q-1)
  have sub : S⊆Icc 1 (q*m+1) := by
    intro x hx
    rcases mem_insert.mp hx with e|h
    · rw [e]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩
    · have fit := mem_Icc.mp (mem_sdiff.mp h).1
      exact mem_Icc.mpr ⟨fit.1,by omega⟩
  have witness := ProgressionProduct.card_le_maxCard sub (extended_free hm hq div units)
  change S.card ≤ r (m+1) (q*m+1) at witness
  have outside : q*m+1∉G := fun h => by have v := (mem_Icc.mp (mem_sdiff.mp h).1).2; omega
  have plus : S.card=G.card+1 := card_insert_of_notMem outside
  have msize : M.card ≤ q-1 := by simpa [M,markers] using (card_image_le (s:=Icc 1 (q-1)) (f:=fun j : ℕ => 1+j*m))
  have keep := le_card_sdiff M (Icc 1 (q*m))
  change (Icc 1 (q*m):Finset ℕ).card-M.card ≤ G.card at keep
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at keep
  have a := congrArg (·*m) (show q-1+1=q by omega)
  simp only [Nat.add_mul,Nat.one_mul] at a
  have floor : (q*m-1)/m=q-1 := Nat.div_eq_of_lt_le (by omega) (by rw [show q-1+1=q by omega]; omega)
  have before := (even_exact hm hq units (q*m) le_rfl).2
  rw [floor] at before
  have one := Erdos142ScaleLoss.interval_cap (m+1) 1
  have upper := subadditive (m+1) (q*m) 1 (by omega)
  have size := Nat.le_mul_of_pos_right q (show 0 < m by omega)
  omega

theorem even_profile {m q : ℕ} (hm : 1 < m) (hq : 1 < q) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (competitor : q*(m+1)-q ≤ r (m+1) (q*(m+1)))
    {n : ℕ} (fit : n ≤ q*(m+1)) :
    r (m+1) n=n-(if n ≤ q*m then (n-1)/m else if n=q*m+1 then q-1 else q) := by
  split_ifs with early near
  · exact (even_exact hm hq units n early).2
  · subst n; exact next_even hm hq div units
  · have room := Nat.le_mul_of_pos_right q (show 0 < m by omega)
    exact tail (by omega) (by omega) (by omega) fit (even_threshold hm hq units) competitor

#print axioms odd_profile
#print axioms even_profile
end Erdos142DivisorProfile
