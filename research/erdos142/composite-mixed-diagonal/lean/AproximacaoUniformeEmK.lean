import PerfilComLacunas
import FatorQuatroInfinito

namespace Erdos142NarrowGaps
open Finset Erdos142Seven Erdos142ScaleLoss
open Erdos142TernaryAssembly (count prefixSet in_prefix prefix_mono)
set_option maxHeartbeats 2500000
private theorem partial_count {b k : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F)
    (sizes : ∀ j,(F j).card=r k (b*2^j)) (j u : ℕ) :
    baseline b k j+((F j).filter (·≤u)).card≤count (unionSet b F) ((b+2)*2^j+u) := by
  classical
  let U := (F j).filter (·≤u)
  let P := U.image (fun x => (b+2)*2^j+x)
  let B := prefixSet (unionSet b F) ((b+1)*2^j)
  have dis : Disjoint B P := by
    apply disjoint_left.mpr
    intro x xb xp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp xp
    have lo := (mem_Icc.mp (fit j (mem_filter.mp hy).1)).1
    have hi := (in_prefix.mp xb).1.2
    have le : (b+1)*2^j ≤ (b+2)*2^j := Nat.mul_le_mul_right _ (by omega)
    omega
  have sub : B∪P⊆prefixSet (unionSet b F) ((b+2)*2^j+u) := by
    intro x hx
    rcases mem_union.mp hx with xb|xp
    · obtain ⟨⟨lo,hi⟩,mem⟩ := in_prefix.mp xb
      exact in_prefix.mpr ⟨⟨lo,by have h : (b+1)*2^j ≤ (b+2)*2^j := Nat.mul_le_mul_right _ (by omega); omega⟩,mem⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp xp
      obtain ⟨f,up⟩ := mem_filter.mp hy
      have room := mem_Icc.mp (fit j f)
      exact in_prefix.mpr ⟨⟨by omega,by omega⟩,j+1,mem_image_of_mem _ f⟩
  have both := card_le_card sub
  have sz : P.card=U.card := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  have bc : B.card=baseline b k j := profile_top fit sizes j
  rwa [card_union_of_disjoint dis,sz,bc] at both

/-- The loss incurred by the missing gap is bounded by the capacity at twice its width. -/
theorem prefix_loss {b k : ℕ} {F : ℕ→Finset ℕ} (fit : Fits b F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (sizes : ∀ j,(F j).card=r k (b*2^j))
    (j N : ℕ) (lo : (b+1)*2^j ≤ N) (hi : N < (b+1)*2^(j+1)) :
    r k N ≤ count (unionSet b F) N+r k (2*2^j) := by
  let L := 2^j
  let W := b*L
  let t := (b+2)*L
  have endpt : (b+1)*2^(j+1)=t+W := by dsimp [W,t,L]; rw [pow_succ]; ring
  have ts : t=W+2*L := by dsimp [t,W]; ring
  have atgap : r k t ≤ r k W+r k (2*L) := by rw [ts]; exact ProgressionProduct.maxCard_add_le k _ _
  have older : baseline b k j ≤ count (unionSet b F) N :=
    (profile_top fit sizes j).symm.trans_le (prefix_mono _ lo)
  have cap : r k W ≤ baseline b k j := top_bound b k j
  by_cases gap : N ≤ t
  · have h : r k N ≤ r k t := ProgressionProduct.maxCard_monotone k gap
    change _ ≤ _+r k (2*L); omega
  · let u := N-t
    have ur : 0<u ∧ u<W ∧ t+u=N := by dsimp [u]; omega
    have inc : r k (t+u) ≤ r k t+r k u := ProgressionProduct.maxCard_add_le k _ _
    rw [ur.2.2] at inc
    have budget := complementary b k j u (W-u-1) (by change _=W; omega)
    have add : r k (W-u-1+1) ≤ r k (W-u-1)+r k 1 := ProgressionProduct.maxCard_add_le k _ _
    rw [show W-u-1+1=W-u by omega] at add
    have one := interval_cap k 1
    have tail := Erdos142TernaryAssembly.tail_cap (u:=u) (fit j) (safe j)
    rw [sizes j] at tail
    change r k W ≤ _+r k (W-u) at tail
    have pc := partial_count fit sizes j u
    change _ ≤ count (unionSet b F) (t+u) at pc
    rw [ur.2.2] at pc
    change _ ≤ _+r k (2*L)
    omega

/-- For every p ≥ 1 and k ≥ 8p−1 there is one infinite k-free set that attains
at least p/(p+1) of the actual interval optimum at every cutoff simultaneously. -/
theorem near_optimal (p k : ℕ) (hp : 1 ≤ p) (hk : 8*p-1 ≤ k) :
    ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧ ∀ N,p*r k N ≤ (p+1)*count A N := by
  let b := 2*(2*p-1)
  have bp : 0<b := by dsimp [b]; omega
  have enough : 2*(b+1)+1 ≤ k := by dsimp [b]; omega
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
  have capacity := ProgressionProduct.product_lower (k:=k) (by omega) p (2*L)
  have exactWidth : (2*p-1)*(2*L)=b*L := by dsimp [b];ring
  rw [exactWidth] at capacity
  have sp : p ≤ ProgressionProduct.r k p := ProgressionProduct.full_short (by omega) (by omega)
  have gain : p*r k (2*L) ≤ r k (b*L) := (Nat.mul_le_mul_right _ sp).trans capacity
  have old := (top_bound b k j).trans ((profile_top fit sizes j).symm.trans_le (prefix_mono _ lo))
  change r k (b*L) ≤ _ at old
  have mult := Nat.mul_le_mul_left p loss
  rw [Nat.mul_add] at mult
  change _ ≤ p*count (unionSet b F) N + p*r k (2*L) at mult
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms near_optimal
end Erdos142NarrowGaps
