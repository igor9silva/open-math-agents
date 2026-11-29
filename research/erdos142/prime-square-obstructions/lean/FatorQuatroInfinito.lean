import UmaTestemunhaParaTodosOsIntervalos

/-! A single infinite witness is within a factor four at every prefix.
The construction has no density, regularity, or asymptotic hypothesis. -/
namespace Erdos142TernaryAssembly
open Finset Erdos142Seven Erdos142ScaleLoss
set_option maxHeartbeats 2700000

theorem tail_cap {k L u : ℕ} {S : Finset ℕ} (room : S⊆Icc 1 L)
    (free : (S:Set ℕ).IsAPOfLengthFree k) :
    S.card≤(S.filter (·≤u)).card + r k (L-u) := by
  classical
  let R := S.filter fun x => ¬x≤u
  let T := R.image (fun x => x-u)
  have same : T.card=R.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    have fx := (mem_filter.mp hx).2
    have fy := (mem_filter.mp hy).2
    change x-u=y-u at eq
    omega
  have bound : T.card≤r k (L-u) := by
    apply ProgressionProduct.card_le_maxCard
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨ins,lt⟩ := mem_filter.mp hy
      have lim := (mem_Icc.mp (room ins)).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro t sub run
      apply free ((fun x : ℕ => u+x) '' t) _ (ProgressionProduct.isAPOfLength_translate run u)
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
      obtain ⟨ins,lt⟩ := mem_filter.mp hy
      change u+(y-u)∈S
      rwa [Nat.add_sub_of_le (by omega : u≤y)]
  have partition : (S.filter (·≤u)).card+R.card=S.card := card_filter_add_card_filter_not _
  omega

theorem count_gap {F : ℕ→Finset ℕ} (fit : Fits F) (j : ℕ) :
    count (glued F) (2*3^j)=count (glued F) (3^j) := by
  apply le_antisymm _ (prefix_mono _ (by omega))
  apply card_le_card
  intro x hx
  obtain ⟨⟨lo,hi⟩,i,mem⟩ := in_prefix.mp hx
  by_cases order : i≤j
  · exact in_prefix.mpr ⟨⟨lo,(top fit mem).2.trans (Nat.pow_le_pow_right (by decide) order)⟩,i,mem⟩
  · cases i with
    | zero => omega
    | succ q =>
      have bound := bottom fit mem
      have small := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : j≤q)
      omega

private theorem partial_count {k : ℕ} {F : ℕ→Finset ℕ} (fit : Fits F)
    (sizes : ∀ j,(F j).card=r k (3^j)) (j u : ℕ) :
    baseCount k j+((F j).filter (·≤u)).card≤count (glued F) (2*3^j+u) := by
  classical
  let U := (F j).filter (·≤u)
  let P := U.image (fun x => 2*3^j+x)
  let B := prefixSet (glued F) (3^j)
  have dis : Disjoint B P := by
    apply disjoint_left.mpr
    intro x xb xp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp xp
    have lo := (mem_Icc.mp (fit j (mem_filter.mp hy).1)).1
    have hi := (in_prefix.mp xb).1.2
    omega
  have sub : B∪P⊆prefixSet (glued F) (2*3^j+u) := by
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

theorem all_prefixes {k : ℕ} (hk : 3≤k) {F : ℕ→Finset ℕ} (fit : Fits F)
    (safe : ∀ j,((F j:Set ℕ)).IsAPOfLengthFree k) (sizes : ∀ j,(F j).card=r k (3^j)) (N : ℕ) :
    r k N≤4*count (glued F) N := by
  by_cases zero : N=0
  · subst N; have := interval_cap k 0; omega
  let j := Nat.log 3 N
  let L := 3^j
  have lo : L≤N := Nat.pow_log_le_self _ zero
  have hi : N<3*L := by
    simpa only [L,j,pow_succ,Nat.mul_comm _ 3] using Nat.lt_pow_succ_log_self (by decide : 1<3) N
  have base := profile_top fit sizes j
  have older : baseCount k j≤count (glued F) N := base ▸ prefix_mono (glued F) lo
  have capacity : r k L≤2*baseCount k j := top_double hk j
  have two := ProgressionProduct.maxCard_add_le k L L
  change r k (L+L)≤r k L+r k L at two
  by_cases gap : N≤2*L
  · have cap := ProgressionProduct.maxCard_monotone k (show N≤L+L by omega)
    change r k N≤r k (L+L) at cap
    omega
  · let u := N-2*L
    have up : 0<u ∧ u<L ∧ 2*L+u=N := by dsimp [u]; omega
    have inc := ProgressionProduct.maxCard_add_le k (L+L) u
    rw [show L+L+u=N by omega] at inc
    change r k N≤r k (L+L)+r k u at inc
    have budget := complementary (k:=k) j u (L-u-1) (by change _=L; omega)
    have add := ProgressionProduct.maxCard_add_le k (L-u-1) 1
    rw [show L-u-1+1=L-u by omega] at add
    change r k (L-u)≤r k (L-u-1)+r k 1 at add
    have one := interval_cap k 1
    have tail := tail_cap (u:=u) (fit j) (safe j)
    rw [sizes j] at tail
    change r k L≤_+r k (L-u) at tail
    have pb := partial_count fit sizes j u
    change _≤count (glued F) (2*L+u) at pb
    rw [up.2.2] at pb
    omega

theorem universal {k : ℕ} (hk : 3≤k) : ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
    (∀ N : ℕ,r k N≤4*count A N) ∧ ∀ j : ℕ,count A (2*3^j)=baseCount k j := by
  choose F fit safe sizes using (fun j : ℕ => ProgressionProduct.extremizer (k:=k) (by omega) (3^j))
  exact ⟨glued F,glued_free hk fit safe,all_prefixes hk fit safe sizes,fun j =>
    (count_gap fit j).trans (profile_top fit sizes j)⟩

#print axioms universal
end Erdos142TernaryAssembly
