import LimiarDeMaranNoPlato
import CoberturaPorAusencias
import PrimeiraPosicaoLivre

/-! Finite hitting-set characterizations and the explicit lower-bound
coloring of Maran et al., Theorem 2.1, specialized to k=p+2. -/
namespace Erdos142Composite
open Finset Erdos142Seven Erdos142MixedPlateau Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2400000

theorem mixed_le_of_no_hit {k n c : ℕ} (hk : 1 < k) (cn : c ≤ n)
    (no : ∀ H : Finset ℕ,H⊆Icc 1 n → hits k n H → H.card<c → False) : w₂ k c ≤ n := by
  apply (threshold hk).mpr
  have cap : r k n ≤ n-c := by
    apply upper hk
    intro S hit _
    by_contra! few
    let H:=S∩Icc 1 n
    apply no H inter_subset_right _ ((card_le_card inter_subset_left).trans_lt few)
    rintro ⟨a,d⟩ ok
    obtain ⟨i,ik,mem⟩:=hit _ ok
    obtain ⟨a1,d1,last_⟩:=ok
    change a+(k-1)*d ≤ n at last_
    change 1 ≤ a at a1
    have hi:=Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    exact ⟨i,ik,mem_inter.mpr ⟨mem,mem_Icc.mpr ⟨by change 1 ≤ a+i*d;omega,by change a+i*d ≤ n;omega⟩⟩⟩
  unfold holes;omega

theorem mixed_gt_of_hit {k n c : ℕ} {H : Finset ℕ} (hk : 1 < k) (fit : H⊆Icc 1 n)
    (hit : hits k n H) (few : H.card<c) : n < w₂ k c := by
  have safe : (((Icc 1 n)\H : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk _).mpr
    intro a d dp path
    have st: a+0*d∈Icc 1 n\H := path 0 (by omega)
    have end_:=path (k-1) (by omega)
    have low := (mem_Icc.mp (mem_sdiff.mp st).1).1
    have high:=(mem_Icc.mp (mem_sdiff.mp end_).1).2
    obtain ⟨i,ik,m⟩:=hit (a,d) ⟨by simpa using low,dp,high⟩
    exact (mem_sdiff.mp (path i ik)).2 m
  have bound:=ProgressionProduct.card_le_maxCard (sdiff_subset (s:=Icc 1 n) (t:=H)) safe
  change (Icc 1 n\H).card ≤ r k n at bound
  have total:=card_sdiff_add_card_eq_card fit
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at total
  by_contra! low
  have pay:=(threshold hk).mp low
  unfold holes at pay;omega

/-- With c=p+2 colors the short interval has a valid coloring even when
p+2 is prime. The displayed witness is the one in the 2018 paper. -/
theorem composite_diagonal_lower {p : ℕ} (prime : p.Prime) (p3 : 3 ≤ p) :
    p*(p+1)+3 ≤ w₂ (p+2) (p+2) := by
  classical
  let N:=p*(p+1)+2
  let T:=(Icc 1 p).image (fun i => 2+i*p)
  let H:=insert 1 T
  have nval : N=p*p+p+2 := by dsimp [N];ring
  have fit : H⊆Icc 1 N := by
    intro y hy
    rcases mem_insert.mp hy with rfl|inside
    · exact mem_Icc.mpr ⟨le_rfl,by omega⟩
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp inside
      have low:=Nat.mul_le_mul_right p (mem_Icc.mp hi).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have tc : T.card ≤ p := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
    (card_image_le : ((Icc 1 p).image (fun i=>2+i*p)).card ≤ (Icc 1 p).card)
  have count : H.card < p+2 := by have size:=card_insert_le 1 T;change H.card ≤ T.card+1 at size;omega
  have hit : hits (p+2) N H := by
    rintro ⟨a,d⟩ ⟨apos,dp,end_⟩
    change 1 ≤ a at apos
    change 0 < d at dp
    change a+(p+2-1)*d ≤ N at end_
    rw [show p+2-1=p+1 by omega,Nat.succ_mul] at end_
    have dal : d ≤ p := by
      by_contra! high
      have growth:=Nat.mul_le_mul_left p (show p+1 ≤ d by omega)
      rw [Nat.mul_add,Nat.mul_one] at growth;omega
    by_cases start : a=1
    · exact ⟨0,by omega,by simp [sites,start,H]⟩
    by_cases eq : d=p
    · subst d
      have a2 : a=2 := by omega
      exact ⟨1,by omega,mem_insert_of_mem (mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,prime.pos⟩,by simp [sites,a2]⟩)⟩
    let mod : NeZero p:=⟨prime.ne_zero⟩
    let z:ZMod p:=((2:ZMod p)-(a+d))*(d:ZMod p)⁻¹
    have cop : d.Coprime p := (Nat.coprime_of_lt_prime dp.ne' (by omega : d<p) prime).symm
    have ident : z*d+((a+d:ℕ):ZMod p)=2 := by
      dsimp only [z];push_cast
      rw [mul_assoc,mul_comm (d:ZMod p)⁻¹,ZMod.coe_mul_inv_eq_one d cop,mul_one,sub_add_cancel]
    let i:=z.val+1
    have zl:=z.val_lt
    have iy : i < p+2 := by dsimp only [i];omega
    let y:=a+i*d
    have same : y%p=2%p := (ZMod.natCast_eq_natCast_iff ..).mp (by
      change ((a+(z.val+1)*d:ℕ):ZMod p)=((2:ℕ):ZMod p)
      push_cast;rw [ZMod.natCast_zmod_val];push_cast at ident;linear_combination ident)
    let j:=row p y
    have y1 : 1 ≤ y := by dsimp only [y];omega
    have form := index_in_column prime.pos (by decide : 1 ≤ 2) (by omega) y1 same
    change y=j*p+2 at form
    have after : 2 < y := by
      have term:=Nat.mul_pos (show 0 < i by dsimp [i];omega) dp
      dsimp only [y];omega
    have before : y < N := by
      have small:=Nat.mul_le_mul_right d (show i ≤ p by dsimp only [i];omega)
      dsimp only [y];omega
    have jp : j ≤ p := by
      by_contra! opposed
      have size:=Nat.mul_le_mul_right p (show p+1 ≤ j by omega)
      rw [Nat.succ_mul] at size;omega
    have j1 : 1 ≤ j := by by_contra! zero;rw [show j=0 by omega,Nat.zero_mul] at form;omega
    exact ⟨i,iy,mem_insert_of_mem (mem_image.mpr ⟨j,mem_Icc.mpr ⟨j1,jp⟩,by change 2+j*p=y;omega⟩)⟩
  exact mixed_gt_of_hit (by omega) fit hit count

#print axioms composite_diagonal_lower
end Erdos142Composite
