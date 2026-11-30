import Mathlib

/-! Exact cost of hitting every length-p interval through a collection of
retained sites in one residue class. Both extreme windows about each
retained site are available. Consecutive centers are p positions apart. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1800000

def blocks (J : Finset ℕ) := J ∪ J.image (fun j => j+1)
def ends (J : Finset ℕ) := J.filter (fun j => j+1∉J)
def repairSites (p h : ℕ) (J : Finset ℕ) := (blocks J).image (fun k => k*p+h)

def Repairs (p : ℕ) (J H : Finset ℕ) : Prop :=
  ∀ j∈J, (j+1)*p ∉ H ∧ ∀ s, s≤(j+1)*p → (j+1)*p<s+p → ∃ y∈H,s≤y ∧ y<s+p

theorem count_blocks (J : Finset ℕ) : (blocks J).card=J.card+(ends J).card := by
  have split : blocks J=J ∪ (ends J).image (fun j => j+1) := by
    ext k
    constructor
    · intro hk
      rcases mem_union.mp hk with h|h
      · exact mem_union_left _ h
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        by_cases inside : j+1∈J
        · exact mem_union_left _ inside
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hj,inside⟩))
    · intro hk
      rcases mem_union.mp hk with h|h
      · exact mem_union_left _ h
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hj).1)
  have sep : Disjoint J ((ends J).image (fun j => j+1)) := by
    refine disjoint_left.mpr ?_
    intro k hk hm
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
    exact (mem_filter.mp hj).2 hk
  rw [split,card_union_of_disjoint sep,card_image_of_injective _ (fun i j h => by omega)]

/-- Each adjacent open block must contain a distinct repair, including
one extra block for each run of consecutive restored centers. -/
theorem forced_block {p : ℕ} (hp : 2≤p) {J H : Finset ℕ} (hit : Repairs p J H)
    {k : ℕ} (hk : k∈blocks J) : ∃ y∈H,k*p<y ∧ y<(k+1)*p := by
  rcases mem_union.mp hk with left|right
  · obtain ⟨absent,cover⟩:=hit k left
    obtain ⟨y,hy,lo,hi⟩:=cover (k*p+1) (by rw [Nat.add_mul];omega) (by rw [Nat.add_mul];omega)
    have ne : y≠(k+1)*p := fun eq => absent (eq ▸ hy)
    exact ⟨y,hy,by omega,by rw [Nat.add_mul,Nat.one_mul] at ne ⊢;omega⟩
  · obtain ⟨j,hj,rfl⟩:=mem_image.mp right
    obtain ⟨absent,cover⟩:=hit j hj
    obtain ⟨y,hy,lo,hi⟩:=cover ((j+1)*p) le_rfl (by omega)
    have ne : y≠(j+1)*p := fun eq => absent (eq ▸ hy)
    exact ⟨y,hy,by omega,by rw [Nat.add_mul,Nat.one_mul];omega⟩

theorem lower {p : ℕ} (hp : 2≤p) {J H : Finset ℕ} (hit : Repairs p J H) :
    J.card+(ends J).card≤H.card := by
  rw [←count_blocks]
  have inside : blocks J⊆H.image (fun y => (y-1)/p) := by
    intro k hk
    obtain ⟨y,hy,lo,hi⟩:=forced_block hp hit hk
    exact mem_image.mpr ⟨y,hy,Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  exact (card_le_card inside).trans card_image_le

theorem residue {p h : ℕ} (hh : h<p) (J : Finset ℕ) {y : ℕ} (hy : y∈repairSites p h J) :
    y%p=h := by
  obtain ⟨k,_,rfl⟩:=mem_image.mp hy
  simp [Nat.add_mod,Nat.mod_eq_of_lt hh]

theorem covers {p h : ℕ} (pos : 0<h) (hh : h<p) (J : Finset ℕ) : Repairs p J (repairSites p h J) := by
  intro j hj
  constructor
  · intro member
    have r:=residue hh J member
    simp only [Nat.mul_mod_left] at r
    omega
  · intro s lo hi
    have first : j*p+h∈repairSites p h J :=
      mem_image_of_mem _ (mem_union_left _ hj)
    have second : (j+1)*p+h∈repairSites p h J :=
      mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hj))
    rw [Nat.add_mul,Nat.one_mul] at lo hi second
    by_cases before : s≤j*p+h
    · exact ⟨_,first,before,by omega⟩
    · exact ⟨_,second,by omega,by omega⟩

theorem exact_cost {p h : ℕ} (pos : 0<h) (hh : h<p) (J : Finset ℕ) :
    Repairs p J (repairSites p h J) ∧
    (repairSites p h J).card=J.card+(ends J).card ∧
    ∀ H,Repairs p J H → (repairSites p h J).card≤H.card := by
  have hp : 2≤p := by omega
  have yes:=covers pos hh J
  have upper : (repairSites p h J).card≤(blocks J).card := card_image_le
  rw [count_blocks] at upper
  have eq:=le_antisymm upper (lower hp yes)
  exact ⟨yes,eq,fun H good => eq ▸ lower hp good⟩

/-- Among repairs confined to any chosen nonzero residue class, each
site of the displayed solution is forced. -/
theorem forced_in_column {p h : ℕ} (hp : 2≤p) {J H : Finset ℕ} (hit : Repairs p J H)
    (column : ∀ y∈H,y%p=h) : repairSites p h J ⊆ H := by
  intro z hz
  obtain ⟨k,hk,rfl⟩:=mem_image.mp hz
  obtain ⟨y,hy,lo,hi⟩:=forced_block hp hit hk
  have div : y/p=k := Nat.div_eq_of_lt_le lo.le hi
  have eq:=Nat.div_add_mod y p
  rw [div,column y hy,Nat.mul_comm p k] at eq
  exact eq ▸ hy

/-- In a clipped single-center line, only the two nearest candidate sites
matter. Either candidate is legal whenever the corresponding AP uses it. -/
theorem two_columns {p a b L R l r : ℕ} (sorted : a≤b) (bp : b<p)
    (length : l+r+1=p) (left : l≤L) (right : r≤R) :
    (a≤R ∧ a≤r) ∨ (p-b≤L ∧ p-b≤l) := by omega

#print axioms exact_cost
#print axioms forced_in_column
end Erdos142ChainRepair
