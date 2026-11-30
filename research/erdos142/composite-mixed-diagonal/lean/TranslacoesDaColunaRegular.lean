import FaseConstanteDosLocaisOmitidos

/-! Shortening a regular interval by w−1 sites gives w translates of
the column, all feasible. Rigidity makes these the entire family when
the affordable modulus spans the displacement range. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites
set_option maxHeartbeats 1750000

def shiftedSites (p m c b : ℕ) : Finset ℕ :=
  (Icc 1 (c-1)).image (fun i => m+i*p-b)

theorem phase_to_set {p m c n b : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (ord : Ordered n c H y) (fixed : ∀ i,0 < i → i < c → y i+b=m+i*p) :
    H=shiftedSites p m c b := by
  ext x;constructor
  · intro hx
    obtain ⟨i,i1,ic,rfl⟩:=ord.support.mp hx
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨i1,by omega⟩,by have eq:=fixed i i1 ic;omega⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨i1,ic⟩:=mem_Icc.mp hi
    exact ord.support.mpr ⟨i,i1,by omega,by have eq:=fixed i i1 (by omega);omega⟩

theorem shifted_data {p m c n w b : ℕ} (pp : 0 < p) (mp : 0 < m) (c2 : 2 ≤ c)
    (bw : b < w) (wp : w ≤ p) (edge : n+w=c*p+2*m) :
    shiftedSites p m c b⊆Icc 1 n ∧ (shiftedSites p m c b).card=c-1 ∧ 1∉shiftedSites p m c b := by
  have low {i : ℕ} (i1 : 1 ≤ i) : p ≤ i*p := by simpa using Nat.mul_le_mul_right p i1
  refine ⟨?_,?_,?_⟩
  · intro x hx;obtain ⟨i,h,rfl⟩:=mem_image.mp hx
    obtain ⟨i1,ic⟩:=mem_Icc.mp h
    have left_:=low i1
    have right_:=Nat.mul_le_mul_right p (show i+1 ≤ c by omega)
    rw [Nat.succ_mul] at right_
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · unfold shiftedSites
    rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    intro i hi j hj eq
    have a:=low (mem_Icc.mp hi).1
    have bnd:=low (mem_Icc.mp hj).1
    exact Nat.eq_of_mul_eq_mul_right pp (by change m+i*p-b=m+j*p-b at eq;omega)
  · intro hx
    obtain ⟨i,h,eq⟩:=mem_image.mp hx
    have a:=low (mem_Icc.mp h).1
    change m+i*p-b=1 at eq;omega

theorem shifted_hits {p m c n w b : ℕ} (bw : b < w) (edge : n+w=c*p+2*m)
    (met : hits (p+m) (c*p+2*m-1) (regularSites p m c)) :
    hits (p+m) n (shiftedSites p m c b) := by
  rintro ⟨a,e⟩ ⟨a1,ep,cap⟩
  change 1 ≤ a at a1
  change a+(p+m-1)*e ≤ n at cap
  obtain ⟨v,vk,hx⟩:=met (a+b,e) ⟨by change 1 ≤ a+b;omega,ep,
    by change a+b+(p+m-1)*e ≤ c*p+2*m-1;omega⟩
  obtain ⟨j,hj,eq⟩:=mem_image.mp hx
  change m+j*p=a+b+v*e at eq
  exact ⟨v,vk,mem_image.mpr ⟨j,hj,by change m+j*p-b=a+v*e;omega⟩⟩

theorem shifted_injective {p m c w : ℕ} (c2 : 2 ≤ c) (wp : w ≤ p) :
    Set.InjOn (shiftedSites p m c) (range w:Set ℕ) := by
  intro a ha b hb eq
  have aw:=mem_range.mp ha
  have bw:=mem_range.mp hb
  have first (v : ℕ) : m+p-v∈shiftedSites p m c v :=
    mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp⟩
  have least {v x : ℕ} (mem : x∈shiftedSites p m c v) : m+p-v ≤ x := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp mem
    have low:=Nat.mul_le_mul_right p (mem_Icc.mp hi).1
    rw [Nat.one_mul] at low;omega
  have left_:=least (eq ▸ first a : m+p-a∈shiftedSites p m c b)
  have right_:=least (eq.symm ▸ first b : m+p-b∈shiftedSites p m c a)
  omega

/-- A common excluded site forces any hitting set that extends to a
classified minimum-size set to already have the full budget. -/
theorem full_budget {k c n : ℕ} {H : Finset ℕ} (cn : c-1 ≤ n) (pos : 1 ≤ n)
    (fit : H⊆Icc 1 n) (hit : hits k n H) (few : H.card < c)
    (excludes : ∀ F : Finset ℕ,F⊆Icc 1 n → hits k n F → F.card=c-1 → 1∉F) :
    H.card=c-1 := by
  by_contra ne
  let T:=insert 1 H
  have cost:=card_insert_le 1 H
  have inside : T⊆Icc 1 n := insert_subset (mem_Icc.mpr ⟨le_rfl,pos⟩) fit
  obtain ⟨F,tf,box,sz⟩:=exists_subsuperset_card_eq inside (by change (insert 1 H).card ≤ c-1;omega)
    (by simpa using cn : c-1 ≤ (Icc 1 n).card)
  have met : hits k n F := by
    intro e ok;obtain ⟨i,ik,h⟩:=hit e ok
    exact ⟨i,ik,tf (mem_insert_of_mem h)⟩
  exact (excludes F box met sz) (tf (mem_insert_self ..))

#print axioms shifted_data
#print axioms shifted_hits
#print axioms shifted_injective
end Erdos142OrderedSites
