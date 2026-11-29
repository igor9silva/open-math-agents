import CopiasEmIntervalosCurtos
import AproximacaoUniformeEmK
import PesosParaProgressoesLongas

namespace Erdos142NarrowGaps
open Finset Erdos142Seven Erdos142ScaleLoss
open Erdos142TernaryAssembly (count prefixSet in_prefix prefix_mono mass jumps count_jumps)
set_option maxHeartbeats 2600000

private theorem witness_of_gain (p k b : ℕ) (bp : 0 < b) (enough : 2*(b+1)+1 ≤ k)
    (gain_at : ∀ j,p*r k (2*2^j) ≤ r k (b*2^j)) :
    ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ ∀ N,p*r k N ≤ (p+1)*count A N := by
  choose F fit safe sizes using (fun j : ℕ => ProgressionProduct.extremizer (k:=k) (by omega) (b*2^j))
  have inf : (unionSet b F).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    have one : 1 ≤ r k 1 := ProgressionProduct.full_short (by omega) (by omega)
    have cap : r k 1 ≤ r k (b*2^n) := ProgressionProduct.maxCard_monotone k (Nat.mul_pos bp (pow_pos (by decide) _))
    have card : 0 < (F n).card := by rw [sizes n]; exact one.trans cap
    obtain ⟨x,hx⟩ := card_pos.mp card
    refine ⟨(b+2)*2^n+x,⟨n+1,mem_image_of_mem _ hx⟩,?_⟩
    have lt : n < 2^n := Nat.lt_two_pow_self
    have more : 2^n ≤ (b+2)*2^n := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^n) (show 1 ≤ b+2 by omega)
    omega
  refine ⟨unionSet b F,inf,union_free enough fit safe,?_⟩
  intro N
  by_cases early : N<b+1
  · have whole : prefixSet (unionSet b F) N=Icc 1 N := by
      ext x
      constructor
      · intro hx; exact mem_Icc.mpr (in_prefix.mp hx).1
      · intro hx
        obtain ⟨l,u⟩ := mem_Icc.mp hx
        exact in_prefix.mpr ⟨⟨l,u⟩,0,mem_Icc.mpr ⟨l,by omega⟩⟩
    have card : count (unionSet b F) N=N := by unfold count; rw [whole]; simp
    rw [card]
    exact (Nat.mul_le_mul_left p (interval_cap k N)).trans (Nat.mul_le_mul_right N (by omega))
  let j := Nat.log 2 (N/(b+1))
  let L := 2^j
  have np : 0<N/(b+1) := (Nat.div_pos (by omega) (by omega))
  have lower : L ≤ N/(b+1) := Nat.pow_log_le_self _ (by omega)
  have upper : N/(b+1) < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have lo : (b+1)*L ≤ N := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0<b+1)).mp lower
  have hi : N < (b+1)*2^(j+1) := by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0<b+1)).mp upper
  have loss := prefix_loss fit safe sizes j N lo hi
  have gain := gain_at j
  change p*r k (2*L) ≤ r k (b*L) at gain
  have old := (top_bound b k j).trans ((profile_top fit sizes j).symm.trans_le (prefix_mono _ lo))
  change r k (b*L) ≤ _ at old
  have mult := Nat.mul_le_mul_left p loss
  rw [Nat.mul_add] at mult
  change _ ≤ p*count (unionSet b F) N + p*r k (2*L) at mult
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- Gaps of half a scale between p test copies improve the required progression length. -/
theorem improved_threshold (p k : ℕ) (hp : 1 ≤ p) (hk : 2*((5*p)/2+1)+1 ≤ k) :
    ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ (∀ N,p*r k N ≤ (p+1)*count A N) ∧
    ∀ (w : ℕ→ℝ), (∀ n,0 ≤ w n) → Antitone w → ∀ N,
      (p:ℝ)*mass (jumps k) w N ≤ (p+1:ℝ)*mass A w N := by
  let b := 5*p/2
  have bp : 0<b := by dsimp [b]; omega
  have bl : 2*p ≤ b := by dsimp [b]; omega
  have kk : 5*p ≤ k := by omega
  have gain (j : ℕ) : p*r k (2*2^j) ≤ r k (b*2^j) := by
    cases j with
    | zero =>
      simp only [pow_zero,Nat.mul_one]
      have lower : b ≤ r k b := ProgressionProduct.full_short (by omega) (by dsimp [b]; omega)
      have cap := Nat.mul_le_mul_left p (interval_cap k 2)
      omega
    | succ j =>
      have rep := multicopy_lower (p:=p) (L:=2^j) hp (pow_pos (by decide) _) kk
      have id : 2*2^(j+1)=4*2^j := by rw [pow_succ]; ring
      rw [id]
      have lift : (5*p-1)*2^j ≤ b*2^(j+1) := by
        have h : 5*p-1 ≤ 2*b := by dsimp [b]; omega
        have m:=Nat.mul_le_mul_right (2^j) h
        convert m using 1 <;> rw [pow_succ] <;> ring
      exact rep.trans (ProgressionProduct.maxCard_monotone k lift)
  obtain ⟨A,inf,free,bound⟩ := witness_of_gain p k b bp hk gain
  refine ⟨A,inf,free,bound,?_⟩
  intro w hn hd n
  have h (i : ℕ) : p*count (jumps k) i ≤ (p+1)*count A i := by rw [count_jumps]; exact bound i
  simpa only [Nat.cast_add,Nat.cast_one] using scale_mass h w hn hd n

#print axioms improved_threshold
end Erdos142NarrowGaps
