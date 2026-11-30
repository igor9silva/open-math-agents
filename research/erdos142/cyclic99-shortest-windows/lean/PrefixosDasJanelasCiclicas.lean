import TransladaOsCortesDePeriodo

/-! Window capacities used to bound prefix counts in an independent SAT
replay. A strict increase forces both endpoints of the larger window. -/
namespace Erdos142CyclicWindowCapacity
open Finset Erdos142Periodic Erdos142Transfer Erdos142TranslatedCuts

abbrev Free (m : ℕ) (S : Finset ℕ) := CyclicFree 4 m (Lift (S : Set ℕ))
def Bound (m n k : ℕ) := ∀ S : Finset ℕ,S⊆range n → Free m S → S.card≤k

theorem free_subset {m : ℕ} {S T : Finset ℕ} (sub : T⊆S) (h : Free m S) :
    Free m T := by
  rintro ⟨a,d,aa,am,dd,dm,r⟩
  apply h
  refine ⟨a,d,aa,am,dd,dm,?_⟩
  intro j hj lim
  obtain ⟨v,hv,eq⟩:=r j hj lim
  exact ⟨v,sub hv,eq⟩

theorem shifted_card (S : Finset ℕ) (c : ℕ) (floor_ : ∀x∈S,c≤x) :
    (lower S c).card=S.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  change x-c=y-c at e
  have ax:=floor_ x hx
  have ay:=floor_ y hy
  omega

theorem translated_bound {m n k : ℕ} (cap : Bound m n k) (S : Finset ℕ) (c : ℕ)
    (fit : S⊆range m) (inside : ∀x∈S,c≤x ∧ x<c+n) (free : Free m S) : S.card≤k := by
  have floor_ (x : ℕ) (hx : x∈S) := (inside x hx).1
  have room : lower S c⊆range n := by
    intro x h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    have bounds:=inside y hy
    exact mem_range.mpr (by omega)
  rw [←shifted_card S c floor_]
  exact cap (lower S c) room (lower_cyclic m c S floor_ fit free)

theorem grows_by_at_most_one {m n k : ℕ} (cap : Bound m n k) : Bound m (n+1) (k+1) := by
  intro S fits free
  have left : S.erase n⊆range n := by
    intro x hx
    obtain ⟨ne,h⟩:=mem_erase.mp hx
    have room:=mem_range.mp (fits h)
    exact mem_range.mpr (by omega)
  have bound:=cap (S.erase n) left (free_subset (erase_subset _ _) free)
  by_cases hn : n∈S
  · rw [card_erase_of_mem hn] at bound
    omega
  · simpa [erase_eq_of_notMem hn] using bound.trans (Nat.le_succ k)

theorem strict_increase_endpoints {m n k : ℕ} (cap : Bound m n k) (room : n+1≤m)
    (S : Finset ℕ) (fits : S⊆range (n+1)) (free : Free m S) (large : k<S.card) :
    0∈S ∧ n∈S := by
  constructor
  · by_contra missing
    apply (Nat.not_le_of_lt large)
    apply translated_bound cap S 1 (fits.trans (range_mono room)) _ free
    intro x hx
    have pos : x≠0 := fun eq=>missing (eq ▸ hx)
    have hi:=mem_range.mp (fits hx)
    omega
  · by_contra missing
    apply (Nat.not_le_of_lt large)
    apply cap S _ free
    intro x hx
    have ne : x≠n := fun eq=>missing (eq ▸ hx)
    have hi:=mem_range.mp (fits hx)
    exact mem_range.mpr (by omega)

def initialPart (S : Finset ℕ) (j : ℕ) := S.filter (·<j)

theorem prefix_bound {m i j k : ℕ} (ij : i≤j) (cap : Bound m (j-i) k)
    (S : Finset ℕ) (fit : S⊆range m) (free : Free m S) :
    (initialPart S j).card≤(initialPart S i).card+k := by
  let T:=initialPart S j \ initialPart S i
  have sub : T⊆S := (sdiff_subset (s:=initialPart S j) (t:=initialPart S i)).trans (filter_subset _ _)
  have inside (x : ℕ) (hx : x∈T) : i ≤ x ∧ x < i + (j-i) := by
    obtain ⟨yes,no⟩:=mem_sdiff.mp hx
    obtain ⟨hs,hj⟩:=mem_filter.mp yes
    have low : ¬ x < i := fun lt=>no (mem_filter.mpr ⟨hs,lt⟩)
    omega
  have bound:=translated_bound cap T i (sub.trans fit) inside (free_subset sub free)
  have sum:=card_le_card_sdiff_add_card (s:=initialPart S j) (t:=initialPart S i)
  change (initialPart S j).card≤T.card+(initialPart S i).card at sum
  omega

#print axioms strict_increase_endpoints
#print axioms grows_by_at_most_one
#print axioms prefix_bound
end Erdos142CyclicWindowCapacity
