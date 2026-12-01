import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-! Compare the maximum number of starts of three consecutive integers with
the maximum size of a four-term-progression-free subset of the same interval. -/
namespace ParallelTriples.Comparison
open Finset
set_option maxHeartbeats 0

def Free (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0<d → ¬(a∈A ∧ a+d∈A ∧ a+2*d∈A ∧ a+3*d∈A)

def starts (A : Finset ℕ) := A.filter fun x => x+1∈A ∧ x+2∈A

def thicken (T : Finset ℕ) : Finset ℕ := (T ×ˢ range 3).image (fun p => p.1+p.2)

private theorem unpack {T : Finset ℕ} {a : ℕ} : a∈thicken T ↔ ∃ x∈T, ∃ j<3, a=x+j := by
  constructor
  · intro h
    obtain ⟨⟨x,j⟩,pair,eq⟩ := mem_image.mp h
    exact ⟨x,(mem_product.mp pair).1,j,mem_range.mp (mem_product.mp pair).2,eq.symm⟩
  · rintro ⟨x,hx,j,hj,rfl⟩
    exact mem_image.mpr ⟨(x,j),mem_product.mpr ⟨hx,mem_range.mpr hj⟩,rfl⟩

private theorem offset_second {x y z i j k : ℕ} (a : i<3) (b : j<3) (c : k<3)
    (xy : x%5=y%5) (yz : y%5=z%5) (equal : (x+i)+(z+k)=2*(y+j)) : i+k=2*j := by
  have hx := Nat.mod_add_div x 5
  have hy := Nat.mod_add_div y 5
  have hz := Nat.mod_add_div z 5
  rcases lt_trichotomy (x/5+z/5) (2*(y/5)) with h|h|h <;> omega

/-- Within one residue class modulo five, replacing every point by a block
of three consecutive points preserves four-term-progression freeness. -/
theorem thick_free {T : Finset ℕ} (safe : Free T) (r : ℕ) (one : ∀ x∈T,x%5=r) : Free (thicken T) := by
  intro a d pos hit
  obtain ⟨w,hw,i,hi,ew⟩ := unpack.mp hit.1
  obtain ⟨x,hx,j,hj,ex⟩ := unpack.mp hit.2.1
  obtain ⟨y,hy,k,hk,ey⟩ := unpack.mp hit.2.2.1
  obtain ⟨z,hz,l,hl,ez⟩ := unpack.mp hit.2.2.2
  have fst := offset_second hi hj hk ((one w hw).trans (one x hx).symm)
    ((one x hx).trans (one y hy).symm) (by omega)
  have snd := offset_second hj hk hl ((one x hx).trans (one y hy).symm)
    ((one y hy).trans (one z hz).symm) (by omega)
  have ix : w+d=x := by omega
  have iy : w+2*d=y := by omega
  have iz : w+3*d=z := by omega
  exact safe w d pos ⟨hw,ix ▸ hx,iy ▸ hy,iz ▸ hz⟩

theorem starts_thicken {T : Finset ℕ} (r : ℕ) (one : ∀ x∈T,x%5=r) : starts (thicken T)=T := by
  ext a
  constructor
  · intro h
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp h
    obtain ⟨x,hx,i,hi,ex⟩ := unpack.mp h0
    obtain ⟨y,hy,j,hj,ey⟩ := unpack.mp h1
    obtain ⟨z,hz,k,hk,ez⟩ := unpack.mp h2
    have mx:=one x hx
    have my:=one y hy
    have mz:=one z hz
    have hx5:=Nat.mod_add_div x 5
    have hy5:=Nat.mod_add_div y 5
    have hz5:=Nat.mod_add_div z 5
    have xy : x=y := by rcases lt_trichotomy (x/5) (y/5) with h|h|h <;> omega
    have yz : y=z := by rcases lt_trichotomy (y/5) (z/5) with h|h|h <;> omega
    have done : a=x := by omega
    exact done ▸ hx
  · intro h
    exact mem_filter.mpr ⟨unpack.mpr ⟨a,h,0,by decide,by omega⟩,
      unpack.mpr ⟨a,h,1,by decide,rfl⟩,unpack.mpr ⟨a,h,2,by decide,rfl⟩⟩

private theorem ap_iff (A : Finset ℕ) : (A : Set ℕ).IsAPOfLengthFree 4 ↔ Free A := by
  constructor
  · intro safe a d pos hit
    let values := [a,a+d,a+2*d,a+3*d]
    have nodup : values.Nodup := by simp [values]; omega
    let U : Set ℕ := (values.toFinset : Finset ℕ)
    have sub : U ⊆ (A : Set ℕ) := by
      intro y hy
      change y∈values.toFinset at hy
      simp only [values,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      exacts [hit.1,hit.2.1,hit.2.2.1,hit.2.2.2]
    have run : U.IsAPOfLength 4 := by
      refine ⟨a,d,?_,?_⟩
      · change ENat.card (values.toFinset : Set ℕ) = 4
        rw [ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup nodup]
        rfl
      · ext y
        change y∈values.toFinset ↔ _
        simp only [values,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
        constructor
        · rintro (rfl|rfl|rfl|rfl)
          exacts [⟨0,by decide,by simp⟩,⟨1,by decide,by simp⟩,⟨2,by decide,by simp⟩,⟨3,by decide,by simp⟩]
        · rintro ⟨i,hi,rfl⟩
          have lt : i<4 := by exact_mod_cast hi
          interval_cases i <;> simp
    have bad := safe U sub run
    norm_num at bad
  · intro safe U sub run
    obtain ⟨a,d,card,form⟩ := run
    by_cases zero : d=0
    · subst d
      have singleton : U={a} := by
        ext y
        rw [form]
        constructor
        · rintro ⟨_,_,rfl⟩; simp
        · rintro rfl; exact ⟨0,by decide,by simp⟩
      change U.encard=4 at card
      simp [singleton] at card
    · exfalso
      have inside (i : ℕ) (hi : i<4) : a+i*d∈A := by
        apply sub
        rw [form]
        exact ⟨i,by exact_mod_cast hi,by simp⟩
      exact safe a d (by omega) ⟨by simpa using inside 0 (by decide),
        by simpa using inside 1 (by decide),inside 2 (by decide),inside 3 (by decide)⟩

noncomputable def U (N : ℕ) : ℕ := sSup {n | ∃ A : Finset ℕ, A⊆Icc 1 N ∧
  (A : Set ℕ).IsAPOfLengthFree 4 ∧ (starts A).card=n}

private theorem starts_le {N : ℕ} {A : Finset ℕ} (bounded : A ⊆ Icc 1 N) (safe : Free A) :
    (starts A).card ≤ U N := by
  unfold U
  refine le_csSup ?_ ⟨A,bounded,(ap_iff A).2 safe,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card,?_⟩
  rintro _ ⟨B,h,_,rfl⟩
  exact (card_le_card (filter_subset _ _)).trans (card_le_card h)

private theorem subset_free {A B : Finset ℕ} (h : A⊆B) (safe : Free B) : Free A :=
  fun a d pos hit => safe a d pos ⟨h hit.1,h hit.2.1,h hit.2.2.1,h hit.2.2.2⟩

theorem compare_lower (N : ℕ) : Set.IsAPOfLengthFree.maxCard 4 N ≤ 5*U N+2 := by
  apply csSup_le'
  rintro _ ⟨A,bounded,hfree,rfl⟩
  let core := A.filter fun x => x+2≤N
  have trim : A.card ≤ core.card+2 := by
    have sub : A\core ⊆ {N-1,N} := by
      intro x hx
      obtain ⟨mem,excluded⟩ := mem_sdiff.mp hx
      have bound := (mem_Icc.mp (bounded mem)).2
      have cut : ¬x+2≤N := fun h => excluded (mem_filter.mpr ⟨mem,h⟩)
      simp only [mem_insert,mem_singleton]
      omega
    have cap : (A\core).card ≤ 2 := (card_le_card sub).trans (by
      calc ({N-1,N} : Finset ℕ).card ≤ ({N} : Finset ℕ).card+1 := card_insert_le _ _
           _ = 2 := by simp)
    have eq := card_sdiff_add_card_eq_card (show core⊆A from filter_subset _ _)
    omega
  have fiber (r : ℕ) : (core.filter (fun x => x%5=r)).card ≤ U N := by
    let T := core.filter (fun x => x%5=r)
    have one (x : ℕ) (hx : x∈T) := (mem_filter.mp hx).2
    have sub : T⊆A := (filter_subset _ _).trans (filter_subset _ _)
    have b : thicken T ⊆ Icc 1 N := by
      intro y hy
      obtain ⟨x,hx,j,hj,rfl⟩ := unpack.mp hy
      have lo := (mem_Icc.mp (bounded (sub hx))).1
      have hi := (mem_filter.mp (mem_filter.mp hx).1).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have lim := starts_le b (thick_free (subset_free sub ((ap_iff A).1 hfree)) r one)
    rwa [starts_thicken r one] at lim
  have partition := @card_eq_sum_card_fiberwise _ _ _ (fun x : ℕ => x%5) core (range 5)
    (by intro x hx; exact mem_range.mpr (Nat.mod_lt _ (by decide)))
  have cap := sum_le_sum (s:=range 5) (fun r _ => fiber r)
  simp only [sum_const,card_range,nsmul_eq_mul] at cap
  omega

private theorem gap {A : Finset ℕ} (safe : Free A) {x y : ℕ} (hx : x∈starts A)
    (hy : y∈starts A) (lt : x<y) : x+2<y := by
  by_contra! h
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨_,h3,h4⟩ := mem_filter.mp hy
  have last : x+3∈A := by
    rcases (by omega : x+3=y+1 ∨ x+3=y+2) with e|e
    · exact e ▸ h3
    · exact e ▸ h4
  exact safe x 1 (by decide) ⟨h0,h1,by simpa using h2,by simpa using last⟩

private theorem packing {A : Finset ℕ} (safe : Free A) : (starts A).card*3≤A.card := by
  let f : ℕ×ℕ → ℕ := fun p => p.1+p.2
  have maps : Set.MapsTo f (↑(starts A ×ˢ range 3) : Set _) (↑A : Set ℕ) := by
    rintro ⟨x,i⟩ h
    obtain ⟨xmem,imem⟩ := mem_product.mp h
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp xmem
    have := mem_range.mp imem
    change x+i∈A
    interval_cases i <;> first | simpa using h0 | exact h1 | exact h2
  have inj : Set.InjOn f (↑(starts A ×ˢ range 3) : Set _) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨mx,mi⟩ := mem_product.mp hx
    obtain ⟨my,mj⟩ := mem_product.mp hy
    have := mem_range.mp mi
    have := mem_range.mp mj
    change x+i=y+j at eq
    rcases lt_trichotomy x y with lt|rfl|gt
    · have := gap safe mx my lt; omega
    · exact Prod.ext rfl (by dsimp;omega)
    · have := gap safe my mx gt; omega
  simpa using card_le_card_of_injOn f maps inj

theorem compare_upper (N : ℕ) : 3*U N ≤ Set.IsAPOfLengthFree.maxCard 4 N := by
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mp
  unfold U
  apply csSup_le'
  rintro _ ⟨A,bounded,safe,rfl⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  apply (packing ((ap_iff A).1 safe)).trans
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨A,bounded,safe,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card,?_⟩
  rintro _ ⟨B,h,_,rfl⟩
  exact card_le_card h

theorem interval_comparison (N : ℕ) :
    3*U N ≤ Set.IsAPOfLengthFree.maxCard 4 N ∧ Set.IsAPOfLengthFree.maxCard 4 N ≤ 5*U N+2 :=
  ⟨compare_upper N,compare_lower N⟩

theorem unit_positive {N : ℕ} (three : 3≤N) : 1≤U N := by
  let A : Finset ℕ := {1,2,3}
  have bound : A ⊆ Icc 1 N := by
    intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have safe : Free A := by
    intro a d pos hit
    have low := hit.1
    have high := hit.2.2.2
    simp only [A,mem_insert,mem_singleton] at low high
    omega
  have one : (starts A).card=1 := by decide
  simpa only [one] using starts_le bound safe

theorem same_order {N : ℕ} (three : 3≤N) :
    3*U N ≤ Set.IsAPOfLengthFree.maxCard 4 N ∧ Set.IsAPOfLengthFree.maxCard 4 N ≤ 7*U N := by
  obtain ⟨lo,hi⟩ := interval_comparison N
  have := unit_positive three
  exact ⟨lo,by omega⟩

#print axioms same_order

#print axioms interval_comparison

#print axioms thick_free
#print axioms starts_thicken
#print axioms compare_lower
end ParallelTriples.Comparison
