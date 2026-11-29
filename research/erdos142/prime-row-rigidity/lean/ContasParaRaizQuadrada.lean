import PlatoPelaPrimeiraPosicao

/-! Above an explicit fixed threshold, the bit length squared is much
smaller than the square root. The bound is checked at one dyadic index
and then propagated by doubling. -/
namespace Erdos142PrimeRigidity
set_option maxHeartbeats 1700000

theorem bits_square_small {p : ℕ} (large : 2^40≤p) : 128*(bits p)^2≤p.sqrt := by
  have pos : 0<p := by omega
  have k0 : 40≤p.log2 := (Nat.le_log2 (by omega : p≠0)).mpr large
  have dyadic (k : ℕ) (hk : 40≤k) : (128*(k+1)^2)^2≤2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have growth : (128*(k+2)^2)^2 ≤ (128*(k+1)^2)^2*2 := by
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
        ring_nf
        omega
      rw [pow_succ]
      exact growth.trans (Nat.mul_le_mul_right 2 ih)
  exact Nat.le_sqrt'.mpr ((dyadic _ k0).trans (Nat.log2_self_le (by omega)))

#print axioms bits_square_small
end Erdos142PrimeRigidity
