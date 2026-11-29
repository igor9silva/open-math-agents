import PerfilDiadicoInfinito
import FatorQuatroInfinito

/-! When k ≥ 4 a denser dyadic placement improves the simultaneous factor to three. -/
namespace Erdos142DyadicAssembly
open Finset Erdos142Seven Erdos142ScaleLoss
open Erdos142TernaryAssembly (count prefixSet in_prefix prefix_mono)
set_option maxHeartbeats 2400000
theorem count_gap {F : ℕ→Finset ℕ} (fit : Fits F) (j : ℕ) :
    count (glued F) (3*2^j)=count (glued F) (2*2^j) := by
  apply le_antisymm _ (prefix_mono _ (by omega))
  apply card_le_card
  intro x hx
  obtain ⟨⟨lo,hi⟩,i,mem⟩ := in_prefix.mp hx
  by_cases order : i≤j
  · exact in_prefix.mpr ⟨⟨lo,(top fit mem).2.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) order))⟩,i,mem⟩
  · cases i with
    | zero => omega
    | succ q =>
      have bound := bottom fit mem
      have small := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : j≤q)
      omega

private theorem partial_count {k : ℕ} {F : ℕ→Finset ℕ} (fit : Fits F)
    (sizes : ∀ j,(F j).card=r k (2^j)) (j u : ℕ) :
    baseCount k j+((F j).filter (·≤u)).card≤count (glued F) (3*2^j+u) := by
  classical
  let U := (F j).filter (·≤u)
  let P := U.image (fun x => 3*2^j+x)
  let B := prefixSet (glued F) (2*2^j)
  have dis : Disjoint B P := by
    apply disjoint_left.mpr
    intro x xb xp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp xp
    have lo := (mem_Icc.mp (fit j (mem_filter.mp hy).1)).1
    have hi := (in_prefix.mp xb).1.2
    omega
  have sub : B∪P⊆prefixSet (glued F) (3*2^j+u) := by
    intro x hx
    rcases mem_union.mp hx with xb|xp
    · obtain ⟨⟨lo,hi⟩,mem⟩ := in_prefix.mp xb
      exact in_prefix.mpr ⟨⟨lo,by omega⟩,mem⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp xp
      obtain ⟨f,up⟩ := mem_filter.mp hy
      have room := mem_Icc.mp (fit j f)
      exact in_prefix.mpr ⟨⟨by omega,by omega⟩,j+1,mem_image_of_mem _ f⟩
  have both := card_le_card sub
  have sz : P.card=U.card := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  have bc : B.card=baseCount k j := profile_top fit sizes j
  rwa [card_union_of_disjoint dis,sz,bc] at both

theorem all_prefixes {k : ℕ} (hk : 4 ≤ k) {F : ℕ→Finset ℕ} (fit : Fits F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (sizes : ∀ j,(F j).card=r k (2^j)) (N : ℕ) :
    r k N ≤ 3*count (glued F) N := by
  by_cases small : N<2
  · have cap := interval_cap k N
    by_cases z : N=0
    · omega
    have eq : N=1 := by omega
    subst N
    have first : 1∈prefixSet (glued F) 1 := in_prefix.mpr ⟨by decide,0,by change 1∈Icc 1 2; decide⟩
    have nonempty : 0<count (glued F) 1 := card_pos.mpr ⟨_,first⟩
    omega
  let j := Nat.log 2 (N/2)
  let L := 2^j
  have lower : L ≤ N/2 := Nat.pow_log_le_self _ (by omega)
  have upper : N/2 < L*2 := by
    simpa only [L,j,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) (N/2)
  have base := profile_top fit sizes j
  have older : baseCount k j ≤ count (glued F) N := base ▸ prefix_mono (glued F) (by change 2*L ≤ N; omega)
  have bound : r k L ≤ baseCount k j := top_bound k j
  have triple : r k (3*L) ≤ 3*r k L := multiple_upper k 3 L (by omega)
  by_cases gap : N ≤ 3*L
  · have cap : r k N ≤ r k (3*L) := ProgressionProduct.maxCard_monotone k gap
    omega
  · let u := N-3*L
    have room : 0<u ∧ u<L ∧ 3*L+u=N := by dsimp [u]; omega
    have inc : r k (3*L+u) ≤ r k (3*L)+r k u := ProgressionProduct.maxCard_add_le k _ _
    rw [room.2.2] at inc
    have budget := complementary k j u (L-u-1) (by change _=L; omega)
    have add : r k (L-u-1+1) ≤ r k (L-u-1)+r k 1 := ProgressionProduct.maxCard_add_le k _ _
    rw [show L-u-1+1=L-u by omega] at add
    have one := interval_cap k 1
    have tail := Erdos142TernaryAssembly.tail_cap (u:=u) (fit j) (safe j)
    rw [sizes j] at tail
    change r k L ≤ _+r k (L-u) at tail
    have pc := partial_count fit sizes j u
    change _ ≤ count (glued F) (3*L+u) at pc
    rw [room.2.2] at pc
    omega

theorem universal {k : ℕ} (hk : 4 ≤ k) : ∃ A : Set ℕ, A.Infinite ∧ A.IsAPOfLengthFree k ∧
    (∀ N : ℕ,r k N ≤ 3*count A N) ∧ ∀ j : ℕ,count A (3*2^j)=baseCount k j := by
  choose F fit safe sizes using (fun j : ℕ => ProgressionProduct.extremizer (k:=k) (by omega) (2^j))
  have inf : (glued F).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    have one : 1 ≤ r k 1 := ProgressionProduct.full_short (by omega) (by omega)
    have cap : r k 1 ≤ r k (2^n) := ProgressionProduct.maxCard_monotone k (Nat.one_le_pow _ _ (by decide))
    have card : 0 < (F n).card := by rw [sizes n]; exact one.trans cap
    obtain ⟨x,hx⟩ := card_pos.mp card
    refine ⟨3*2^n+x,⟨n+1,mem_image_of_mem _ hx⟩,?_⟩
    have lt : n<2^n := Nat.lt_two_pow_self
    omega
  exact ⟨glued F,inf,glued_free hk fit safe,all_prefixes hk fit safe sizes, fun j =>
    (count_gap fit j).trans (profile_top fit sizes j)⟩

#print axioms universal
end Erdos142DyadicAssembly
