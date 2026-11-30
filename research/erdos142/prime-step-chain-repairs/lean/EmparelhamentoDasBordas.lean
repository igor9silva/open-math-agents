import BordasDeUmPasso

/-! A hole budget turns exact per-residue window coverage into an ordered
matching of the two fringes, with at most a prescribed number of exceptions. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2300000

def leftF (t : ℕ) (H : Finset ℕ) := H.filter (·<t)
def midF (w t : ℕ) (H : Finset ℕ) := H.filter (fun x => t≤x ∧ x<w)
def rightF (w : ℕ) (H : Finset ℕ) := H.filter (w≤·)

theorem partition_card {w t : ℕ} (ht : t≤w) (H : Finset ℕ) :
    (leftF t H).card+(midF w t H).card+(rightF w H).card=H.card := by
  have lm : Disjoint (leftF t H) (midF w t H) := by
    rw [disjoint_left];intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2.1
    omega
  have mr : Disjoint (leftF t H ∪ midF w t H) (rightF w H) := by
    rw [disjoint_left];intro x hx hy
    have right:= (mem_filter.mp hy).2
    rcases mem_union.mp hx with a|a
    · have := (mem_filter.mp a).2;omega
    · have := (mem_filter.mp a).2.2;omega
  have cover : leftF t H ∪ midF w t H ∪ rightF w H=H := by
    ext x
    simp only [leftF,midF,rightF,mem_union,mem_filter]
    constructor
    · tauto
    · intro hx;by_cases a : x<t <;> by_cases b : x<w <;> simp_all
  rw [←card_union_of_disjoint lm,←card_union_of_disjoint mr,cover]

structure EndMatching (p d t : ℕ) (H : Finset ℕ) where
  keys : Finset ℕ
  left : keys → ℕ
  right : keys → ℕ
  valid (i : keys) : left i∈leftF t H ∧ right i∈rightF (p*d) H ∧
    right i<p*d+t ∧ left i%d=i.val ∧ right i%d=i.val ∧ right i≤p*d+left i

theorem EndMatching.inj_left {p d t H} (M : EndMatching p d t H) : Function.Injective M.left := by
  intro i j eq
  apply Subtype.ext
  rw [←(M.valid i).2.2.2.1,←(M.valid j).2.2.2.1,eq]

theorem EndMatching.inj_right {p d t H} (M : EndMatching p d t H) : Function.Injective M.right := by
  intro i j eq
  apply Subtype.ext
  rw [←(M.valid i).2.2.2.2.1,←(M.valid j).2.2.2.2.1,eq]

theorem exists_matching {p d t : ℕ} (hp : 0<p) (hd : 0<d) (ht : t≤p*d) (H : Finset ℕ)
    (hits : HitsStep p d (p*d+t) H) : ∃ M : EndMatching p d t H,
    d+(leftF t H).card+(rightF (p*d) H).card≤H.card+M.keys.card := by
  classical
  let S:=(midF (p*d) t H).image (·%d)
  let K:=range d \ S
  have sub : S⊆range d := by
    intro c hc
    obtain ⟨x,_,rfl⟩:=mem_image.mp hc
    exact mem_range.mpr (Nat.mod_lt _ hd)
  have card:=card_sdiff_add_card_eq_card sub
  change K.card+S.card=(range d).card at card
  rw [card_range] at card
  have small : S.card≤(midF (p*d) t H).card:=card_image_le
  have both (c : K) : ∃ x y,x∈leftF t H ∧ y∈rightF (p*d) H ∧
      y<p*d+t ∧ x%d=c.val ∧ y%d=c.val ∧ y≤p*d+x := by
    obtain ⟨below,miss⟩:=mem_sdiff.mp c.property
    rcases (step_iff hp hd ht H).mp hits c.val (mem_range.mp below) with central|paired
    · obtain ⟨z,mem,r,lo,hi⟩:=central
      exact False.elim (miss (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem,lo,hi⟩,r⟩))
    · obtain ⟨x,hx,y,hy,l,r,e,xr,yr,ord⟩:=paired
      exact ⟨x,y,mem_filter.mpr ⟨hx,l⟩,mem_filter.mpr ⟨hy,r⟩,e,xr,yr,ord⟩
  choose f g good using both
  let M : EndMatching p d t H:=⟨K,f,g,good⟩
  refine ⟨M,?_⟩
  change _≤H.card+K.card
  have part:=partition_card ht H
  omega

theorem bounded_matching {p d t b e : ℕ} (hp : 0<p) (hd : 0<d) (ht : t≤p*d) (H : Finset ℕ)
    (hits : HitsStep p d (p*d+t) H) (budget : H.card≤d+b+e)
    (left : b≤(leftF t H).card) (right : b≤(rightF (p*d) H).card) :
    ∃ M : EndMatching p d t H,(leftF t H).card≤M.keys.card+e ∧
      (rightF (p*d) H).card≤M.keys.card+e := by
  obtain ⟨M,matched⟩:=exists_matching hp hd ht H hits
  exact ⟨M,by omega,by omega⟩

theorem EndMatching.filter_bound {p d t H} (M : EndMatching p d t H)
    (P Q : ℕ→Prop) [DecidablePred P] [DecidablePred Q]
    (rel : ∀ i,P (M.left i) → Q (M.right i)) :
    ((leftF t H).filter P).card≤((rightF (p*d) H).filter Q).card+
      ((leftF t H).card-M.keys.card) := by
  classical
  let U:=(univ : Finset M.keys).image M.left
  let I:=(univ : Finset M.keys).filter (fun i => P (M.left i))
  have us : U⊆leftF t H := by
    intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx;exact (M.valid i).1
  have sz : U.card=M.keys.card := by simp [U,card_image_of_injective _ M.inj_left]
  have sub : (leftF t H).filter P⊆I.image M.left ∪ (leftF t H \ U) := by
    intro x hx
    obtain ⟨mem,ok⟩:=mem_filter.mp hx
    by_cases h : x∈U
    · obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ok⟩))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem,h⟩)
  have dst : I.image M.right⊆(rightF (p*d) H).filter Q := by
    intro y hy
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    exact mem_filter.mpr ⟨(M.valid i).2.1,rel i (mem_filter.mp hi).2⟩
  have a:=(card_le_card sub).trans (card_union_le _ _)
  have b:=card_le_card dst
  rw [card_image_of_injective _ M.inj_left,card_sdiff_of_subset us,sz] at a
  rw [card_image_of_injective _ M.inj_right] at b
  omega

#print axioms bounded_matching
#print axioms EndMatching.filter_bound
end Erdos142StepFringes
