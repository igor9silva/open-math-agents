import ExcessoNasJanelas

/-! Counts of exceptional rows and of rows missing a given column. A small
transversal leaves a retained point in each column of the prime grid. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 1800000

def exceptions (p : ℕ) (H : Finset ℕ) (u v : ℕ) := (Ico u v).filter (fun i => (rowHoles p i H).card≠1)
def missing (p : ℕ) (H : Finset ℕ) (c u v : ℕ) := (Ico u v).filter (fun i => i*p+c∉H)

theorem row_nonempty {p R N i : ℕ} {H : Finset ℕ} (pp : 0 < p) (fits : R*p ≤ N)
    (hi : i < R) (hit : hits p N H) : (rowHoles p i H).Nonempty := by
  have end_ := (Nat.mul_le_mul_right p (show i+1 ≤ R by omega)).trans fits
  rw [Nat.succ_mul] at end_
  have ok : valid p N (i*p+1,1) := by
    change 1 ≤ i*p+1 ∧ 0 < 1 ∧ i*p+1+(p-1)*1 ≤ N
    simp only [Nat.mul_one];omega
  obtain ⟨t,tp,mem⟩ := hit _ ok
  refine ⟨i*p+1+t,mem_inter.mpr ⟨by simpa [sites] using mem,mem_Icc.mpr ⟨by omega,?_⟩⟩⟩
  rw [Nat.succ_mul];omega

theorem exceptional_budget {p R N J : ℕ} {H : Finset ℕ} (pp : 0 < p) (fits : R*p ≤ N)
    (hit : hits p N H) (budget : H.card ≤ R+J) : (exceptions p H 0 R).card ≤ J := by
  classical
  let f (i : ℕ) := rowHoles p i H
  have dis : ((range R):Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj ne;apply disjoint_left.mpr
    intro x xi xj
    have pos : 1 ≤ x := by have := (mem_Icc.mp (mem_inter.mp xi).2).1;omega
    have ri := (window_iff pp pos).mp xi
    have rj := (window_iff pp pos).mp xj
    omega
  have sub : (range R).biUnion f ⊆ H := by
    intro x hx;obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx;exact (mem_inter.mp hi).1
  have cap := card_le_card sub
  rw [card_biUnion dis] at cap
  let E := exceptions p H 0 R
  have unit (i : ℕ) (hi : i∈range R) : 1+(if i∈E then 1 else 0) ≤ (f i).card := by
    have pos := card_pos.mpr (row_nonempty pp fits (mem_range.mp hi) hit)
    by_cases bad : i∈E
    · have ne := (mem_filter.mp bad).2
      simp only [if_pos bad];dsimp only [f];omega
    · simp only [if_neg bad,Nat.add_zero,f];omega
  have total := sum_le_sum unit
  rw [sum_add_distrib] at total
  have inside : E ⊆ range R := fun i hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2
  have filterEq : (range R).filter (·∈E)=E := by ext i;simp only [mem_filter];exact ⟨And.right,fun h => ⟨inside h,h⟩⟩
  have num : (∑ i∈range R,if i∈E then 1 else 0)=E.card := by rw [←sum_filter,filterEq];simp
  rw [num] at total;simp at total
  change E.card ≤ J;omega

theorem missing_split {p c u m v : ℕ} {H : Finset ℕ} :
    (missing p H c u v).card ≤ (missing p H c u m).card+1+(missing p H c (m+1) v).card := by
  have sub : missing p H c u v ⊆ insert m (missing p H c u m) ∪ missing p H c (m+1) v := by
    intro i hi;obtain ⟨inside,no⟩ := mem_filter.mp hi
    obtain ⟨lo,high⟩ := mem_Ico.mp inside
    rcases lt_trichotomy i m with lt|rfl|gt
    · exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,lt⟩,no⟩))
    · exact mem_union_left _ (mem_insert_self ..)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨gt,high⟩,no⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  have h' := card_insert_le m (missing p H c u m)
  omega

theorem missing_length (p c u v : ℕ) (H : Finset ℕ) : (missing p H c u v).card ≤ v-u := by
  simpa only [missing,Nat.card_Ico] using card_le_card (filter_subset (fun i => i*p+c∉H) (Ico u v))

theorem no_missing {p c u v : ℕ} {H : Finset ℕ} (present : ∀ i,u ≤ i → i < v → i*p+c∈H) :
    missing p H c u v=∅ := by
  apply eq_empty_iff_forall_notMem.mpr;intro i hi
  obtain ⟨iv,no⟩ := mem_filter.mp hi;exact no (present i (mem_Ico.mp iv).1 (mem_Ico.mp iv).2)

theorem fixed_row {p i c : ℕ} (pp : 0 < p) (c1 : 1 ≤ c) (cp : c ≤ p) : row p (i*p+c)=i := by
  apply (row_iff pp (by omega)).mpr;rw [Nat.succ_mul];omega

theorem retained_in_column {p j c : ℕ} {H : Finset ℕ} (p2 : 2 ≤ p) (jp : j ≤ p)
    (c1 : 1 ≤ c) (cp : c ≤ p) (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2) :
    ∃ x,x∈Icc 1 ((p-1)*p+j) ∧ x%p=c%p ∧ x∉H := by
  classical
  by_contra! no
  have forced {i : ℕ} (inside : i*p+c ≤ (p-1)*p+j) : i*p+c∈H :=
    no _ (mem_Icc.mpr ⟨by omega,inside⟩) (by simp [Nat.add_mod])
  let A := (range (p-1)).image (fun i => i*p+c)
  have subA : A ⊆ H := by
    intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have low := Nat.mul_le_mul_right p (show i+1 ≤ p-1 by have := mem_range.mp hi;omega)
    rw [Nat.succ_mul] at low;exact forced (by omega)
  have sizeA : A.card=p-1 := by
    rw [show A=(range (p-1)).image (fun i => i*p+c) from rfl,card_image_of_injOn,card_range]
    intro i hi k hk eq;have e := congrArg (row p) eq
    simpa only [fixed_row (by omega : 0 < p) c1 cp] using e
  have pick (b : ℕ) (hb : b∈Icc 1 j) : ∃ i,i*p+b∈H ∧ (b=c → p-1 ≤ i) := by
    obtain ⟨bl,bu⟩ := mem_Icc.mp hb
    by_cases eq : b=c
    · subst b;exact ⟨p-1,forced (by omega),fun _ => le_rfl⟩
    · have ok : valid p ((p-1)*p+j) (b,p) := by
        change 1 ≤ b ∧ 0 < p ∧ b+(p-1)*p ≤ (p-1)*p+j
        exact ⟨bl,by omega,by omega⟩
      obtain ⟨i,_,mem⟩ := hit _ ok
      exact ⟨i,by simpa [sites,Nat.add_comm] using mem,fun h => (eq h).elim⟩
  let idx (b : ℕ) := if hb : b∈Icc 1 j then (pick b hb).choose else 0
  let site (b : ℕ) := idx b*p+b
  have spec {b : ℕ} (hb : b∈Icc 1 j) : site b∈H ∧ (b=c → p-1 ≤ idx b) := by
    simpa only [site,idx,dif_pos hb] using (pick b hb).choose_spec
  have rowSite {b : ℕ} (hb : b∈Icc 1 j) : row p (site b)=idx b :=
    fixed_row (by omega) (mem_Icc.mp hb).1 ((mem_Icc.mp hb).2.trans jp)
  let B := (Icc 1 j).image site
  have sizeB : B.card=j := by
    rw [show B=(Icc 1 j).image site from rfl,card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    intro b hb g hg eq;have rows := congrArg (row p) eq
    rw [rowSite hb,rowSite hg] at rows;dsimp only [site] at eq;rw [rows] at eq;omega
  have dis : Disjoint A B := by
    apply disjoint_left.mpr;intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,eq⟩ := mem_image.mp hy
    have re := congrArg (row p) eq
    rw [fixed_row (by omega : 0 < p) c1 cp,rowSite hb] at re
    change idx b*p+b=i*p+c at eq;rw [re] at eq
    have contradiction := (spec hb).2 (by omega)
    have bound := mem_range.mp hi;omega
  have joined : A ∪ B ⊆ H := union_subset subA (by intro x hx;obtain ⟨b,hb,rfl⟩ := mem_image.mp hx;exact (spec hb).1)
  have count := card_le_card joined;rw [card_union_of_disjoint dis,sizeA,sizeB] at count;omega

theorem away_from_column {p R J c x : ℕ} {H : Finset ℕ} (pp : 0 < p) (c1 : 1 ≤ c) (cp : c ≤ p)
    (budget : H.card ≤ R+J) (same : x%p=c%p) : (away p x H).card ≤ (missing p H c 0 R).card+J := by
  classical
  let M := missing p H c 0 R
  have subM : M ⊆ Ico 0 R := filter_subset ..
  let U := Ico 0 R\M
  let A := U.image (fun i => i*p+c)
  have incl : A ⊆ H := by
    intro y hy;obtain ⟨i,hi,rfl⟩ := mem_image.mp hy;obtain ⟨inside,out⟩ := mem_sdiff.mp hi
    by_contra missed;exact out (mem_filter.mpr ⟨inside,missed⟩)
  have size : A.card=U.card := by
    apply card_image_of_injOn;intro i hi k hk eq;have e := congrArg (row p) eq
    simpa only [fixed_row pp c1 cp] using e
  have dis : Disjoint (away p x H) A := by
    apply disjoint_left.mpr;intro y hy yA;obtain ⟨i,hi,rfl⟩ := mem_image.mp yA
    exact (mem_filter.mp hy).2 (by simp [Nat.add_mod,same])
  have sub : away p x H ∪ A ⊆ H := union_subset (filter_subset ..) incl
  have count := card_le_card sub;rw [card_union_of_disjoint dis,size] at count
  have split := card_sdiff_add_card_eq_card subM
  change U.card+M.card=(Ico 0 R).card at split
  simp only [Nat.card_Ico,Nat.sub_zero] at split;change _ ≤ M.card+J;omega

#print axioms retained_in_column
#print axioms away_from_column
end Erdos142PrimeRigidity
