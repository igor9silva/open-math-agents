import MeiaLinhaNoQuadradoPrimo

/-! For a prime p the first incompatible prefix is the first failure of the
basic mixed van der Waerden lower bound, in the entire p-row of the table. -/
namespace Erdos142MixedPlateau
open Finset Erdos142Seven Erdos142PrimePlateau Erdos142FirstHorizon Erdos142PrimeSquare
set_option maxHeartbeats 1800000

noncomputable def holes (k n : ℕ) := n-r k n

theorem holes_are_minimal {k n : ℕ} (hk : 1 < k) (c : ℕ) :
    holes k n < c ↔ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧ (S:Set ℕ).IsAPOfLengthFree k ∧
      (Icc 1 n \ S).card < c := by
  constructor
  · intro few
    obtain ⟨S,fit,safe,size⟩ := ProgressionProduct.extremizer hk n
    refine ⟨S,fit,safe,?_⟩
    have part := card_sdiff_add_card_eq_card fit
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at part
    change S.card=r k n at size
    unfold holes at few
    omega
  · rintro ⟨S,fit,safe,few⟩
    have upper := ProgressionProduct.card_le_maxCard fit safe
    change S.card ≤ r k n at upper
    have part := card_sdiff_add_card_eq_card fit
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at part
    unfold holes; omega

theorem holes_mono {k : ℕ} (hk : 1 < k) : Monotone (holes k) := by
  intro m n mn
  have cmp := subadditive k m (n-m) hk
  rw [Nat.add_sub_of_le mn] at cmp
  have small := Erdos142ScaleLoss.interval_cap k (n-m)
  unfold holes; omega

private theorem exists_forced {k : ℕ} (hk : 1 < k) (c : ℕ) : ∃ n,c ≤ holes k n := by
  refine ⟨c*k,?_⟩
  have cap := block_upper hk (c*k)
  rw [Nat.mul_div_left _ (by omega : 0 < k)] at cap
  have size := Nat.le_mul_of_pos_right c (by omega : 0 < k)
  unfold holes
  omega

noncomputable def w₂ (k c : ℕ) : ℕ := by
  classical
  exact if h : 1 < k then Nat.find (exists_forced h c) else 0

theorem threshold {k c n : ℕ} (hk : 1 < k) : w₂ k c ≤ n ↔ c ≤ holes k n := by
  classical
  rw [w₂,dif_pos hk]
  exact ⟨fun h => (Nat.find_spec (exists_forced hk c)).trans (holes_mono hk h),fun v => Nat.find_min' (exists_forced hk c) v⟩

private theorem identities {p : ℕ} (hp : 1 < p) :
    (p-1)^2+(p-1)=start p ∧ start p+p=p^2 := by
  have a := congrArg ((p-1)*·) (show p-1+1=p by omega)
  have b := congrArg (·*p) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at a
  simp only [Nat.add_mul,Nat.one_mul,←pow_two] at b
  exact ⟨a,b⟩

theorem start_value {p : ℕ} (prime : p.Prime) : r p (start p)=(p-1)^2 := by
  have ar := (identities prime.one_lt).1
  have start_ := (exact_until_square prime (start p) le_rfl).2
  have div : start p/p=p-1 := Nat.mul_div_left _ prime.pos
  omega

theorem plateau_anywhere {p n : ℕ} (prime : p.Prime) (hp : 3 ≤ p) (lo : start p ≤ n) :
    firstFailure p ≤ n ↔ (p-1)^2 < r p n := by
  by_cases within : n ≤ p^2
  · exact criterion prime hp lo within
  have cap := first_le hp (fun _ safe => Erdos142UniversalDefect.square_horizon hp safe)
  have id_ := (identities prime.one_lt).2
  have top := (criterion prime hp (h:=p^2) (by omega) le_rfl).mp cap
  have monotone := ProgressionProduct.maxCard_monotone p (show p^2 ≤ n by omega)
  change r p (p^2) ≤ r p n at monotone
  exact ⟨fun _ => top.trans_le monotone,fun _ => by omega⟩

theorem sharp_range {p c : ℕ} (prime : p.Prime) (hp : 3 ≤ p) (pc : p ≤ c) :
    (p-1)^2+c ≤ w₂ p c ∧ (w₂ p c=(p-1)^2+c ↔ (p-1)^2+c < firstFailure p) := by
  let b := (p-1)^2
  let h := b+c
  have ar := (identities prime.one_lt).1
  change b+(p-1)=start p at ar
  have pos : 0 < h := by dsimp [h]; omega
  have before : start p ≤ h-1 := by dsimp [h]; omega
  have floor := start_value prime
  change r p (start p)=b at floor
  have mon := ProgressionProduct.maxCard_monotone p before
  change r p (start p) ≤ r p (h-1) at mon
  have small : holes p (h-1) < c := by unfold holes; dsimp [h] at *; omega
  have lower : h ≤ w₂ p c := by
    by_contra! below
    exact small.not_ge ((threshold prime.one_lt).mp (show w₂ p c ≤ h-1 by omega))
  refine ⟨lower,?_⟩
  have switch := plateau_anywhere prime hp (show start p ≤ h by omega)
  change firstFailure p ≤ h ↔ b < r p h at switch
  have decode := threshold (n:=h) (c:=c) prime.one_lt
  change w₂ p c ≤ h ↔ c ≤ h-r p h at decode
  change w₂ p c=h ↔ h < firstFailure p
  dsimp [h] at *
  omega

theorem strict_from_half_row {p c : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (room : p+p/2+1 ≤ c) :
    (p-1)^2+c < w₂ p c := by
  obtain ⟨bound,sharp⟩ := sharp_range prime (by omega) (by omega : p ≤ c)
  have top := Erdos142PrimeHalfRow.half_row_horizon prime hp
  change firstFailure p ≤ start p+p/2+2 at top
  have ar := (identities prime.one_lt).1
  omega

#print axioms sharp_range
#print axioms strict_from_half_row
end Erdos142MixedPlateau
