import ComprimentosConsecutivos

/-! At the first forcing length for c colors there are exactly c holes
in an extremizer. Consecutive-length gaps in r therefore lower-bound
the corresponding differences between mixed van der Waerden numbers. -/
namespace Erdos142Adjacent
open Erdos142MixedPlateau Erdos142Seven Erdos142PrimePlateau
set_option maxHeartbeats 2100000

theorem exact_holes {k : ℕ} (hk : 1 < k) (c : ℕ) : holes k (w₂ k c)=c := by
  let n:=w₂ k c
  have forced : c ≤ holes k n := (threshold hk).mp le_rfl
  by_cases zero : n=0
  · have z : holes k n=0 := by simp [zero,holes]
    change holes k n=c;omega
  have before : holes k (n-1) < c := by
    by_contra! reached
    have no:= (threshold hk).mpr reached
    change n ≤ n-1 at no;omega
  have mono : r k (n-1) ≤ r k n := ProgressionProduct.maxCard_monotone k (Nat.sub_le ..)
  change n-r k n=c;unfold holes at before forced;omega

theorem length_color_size {k : ℕ} (hk : 1 < k) (c : ℕ) : w₂ k c = c+r k (w₂ k c) := by
  have id_:=exact_holes hk c
  have cap:=Erdos142ScaleLoss.interval_cap k (w₂ k c)
  unfold holes at id_;omega

theorem different_colors {k : ℕ} (hk : 1 < k) : Function.Injective (w₂ k) := by
  intro c e eq
  have a:=exact_holes hk c;rw [eq,exact_holes hk e] at a;exact a.symm

theorem color_mono {k : ℕ} (hk : 1 < k) : Monotone (w₂ k) := by
  intro c d cd
  exact (threshold hk).mpr (cd.trans (exact_holes hk d).ge)

theorem length_color_cap {k : ℕ} (hk : 1 < k) (c : ℕ) : w₂ k c ≤ k*c := by
  apply (threshold hk).mpr
  have b:=Erdos142PrimeSquare.block_upper hk (c*k)
  rw [Nat.mul_div_left _ (by omega : 0 < k)] at b
  have paid:=Nat.le_mul_of_pos_right c (show 0 < k by omega)
  unfold holes;rw [Nat.mul_comm k];omega

theorem adjacent_comparison {k : ℕ} (hk : 1 < k) (c : ℕ) :
    w₂ k c + r (k+1) (w₂ k c) ≤ w₂ (k+1) c + r k (w₂ k c) := by
  let n:=w₂ k c
  let v:=w₂ (k+1) c
  have dk : 1 < k+1 := by omega
  have gap:=length_mono hk v
  have upper : n ≤ v := by
    apply (threshold hk).mpr
    have forced:=exact_holes dk c
    change v-r (k+1) v=c at forced
    unfold holes;omega
  have mono : r (k+1) n ≤ r (k+1) v := ProgressionProduct.maxCard_monotone _ upper
  have a:=length_color_size hk c;have b:=length_color_size dk c
  change n=c+r k n at a
  change v=c+r (k+1) v at b
  change n+r (k+1) n ≤ v+r k n
  omega

#print axioms adjacent_comparison
end Erdos142Adjacent
