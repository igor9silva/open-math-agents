import ConsequenciasDaListaDeOtimos

/-! One step to the left of the composite diagonal, precisely one of the
optimal sets fits in the shorter interval. This determines an adjacent
mixed number and the extremal function at four consecutive arguments. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeExtremal Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 3000000

theorem classified_from_41 {p : ℕ} (prime : p.Prime) (hp : 41≤p) (comp : ¬(p+2).Prime) :
    Classified p := by
  intro H fit hit size
  obtain ⟨c,cb,j,jp,frm⟩:=only_patterns prime hp comp fit hit size.le
  exact ⟨template p c j,listed_template cb jp,(frm.trans (template_finset ..).symm).le⟩

theorem core_upper {p c x : ℕ} (m : x∈lineSites (c+p) p p) : x≤c+p*p := by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp m
  have cap:=Nat.mul_le_mul_right p (show i+1≤p by exact mem_range.mp hi)
  rw [Nat.succ_mul] at cap;omega

theorem regular_at_last {p c j : ℕ} (hp : 5≤p) (cb : c∈Icc 1 2) (jp : j<p+2)
    (m : lastLength p∈pattern p c j) : c=1 ∧ j=p+1 := by
  have box:=mem_Icc.mp cb
  have nv : lastLength p=p*p+p+2 := by dsimp [lastLength];ring
  rcases mem_insert.mp m with last | core
  · have full : j=p+1 := by
      by_contra! ne
      have cap:=Nat.mul_le_mul_right p (show j≤p by omega)
      omega
    rw [full,Nat.succ_mul] at last
    omega
  · have cap:=core_upper core;omega

theorem only_last {p : ℕ} (hp : 5≤p) {H : Finset ℕ} (member : H∈holeFamily p) (last : lastLength p∈H) :
    H=pattern p 1 (p+1) := by
  obtain ⟨l,mem,rfl⟩:=mem_image.mp member
  rcases List.mem_append.mp (List.mem_toFinset.mp mem) with reg | extra
  · obtain ⟨c,cb,j,jp,rfl⟩:=regular_form reg
    rw [template_finset] at last ⊢
    obtain ⟨rfl,rfl⟩:=regular_at_last hp cb jp last
    rfl
  have extras {p : ℕ} {ls : List (List ℕ)} {l : List ℕ} (yes : ls.all (fun z => !(z.contains (lastLength p)))=true)
      (in_ : l∈ls) (last : lastLength p∈l.toFinset) : False := by
    have absent:=List.all_eq_true.mp yes l in_
    have present:=List.contains_iff_mem.mpr (List.mem_toFinset.mp last)
    change (!(l.contains (lastLength p)))=true at absent
    rw [present] at absent;contradiction
  by_cases s : p=7
  · subst p
    exact False.elim (extras (ls:=extraSeven) (by decide +kernel) (by simpa using extra) last)
  by_cases t : p=13
  · subst p
    exact False.elim (extras (ls:=extraThirteen) (by decide +kernel) (by simpa using extra) last)
  simp [s,t] at extra

def previousSet (p : ℕ) := Icc 1 (lastLength p)\pattern p 1 (p+1)

theorem previous_witness {p : ℕ} (prime : p.Prime) (hp : 5≤p) :
    previousSet p⊆Icc 1 (p*(p+1)+1) ∧
    ((previousSet p):Set ℕ).IsAPOfLengthFree (p+2) ∧ (previousSet p).card=p*p+1 ∧
    p*(p+1)+1∈previousSet p := by
  let T:=pattern p 1 (p+1)
  have good:=regular_good (c:=1) (j:=p+1) prime hp (by decide) (by omega)
  have num : lastLength p=p*p+p+2 := by dsimp [lastLength];ring
  have eqn : 3-1+(p+1)*p=lastLength p := by change 2+(p+1)*p=p*(p+1)+2;ring
  have mem : lastLength p∈T := by
    change lastLength p∈insert (3-1+(p+1)*p) _
    rw [eqn];exact mem_insert_self ..
  have lastEq : lastLength p=p*(p+1)+1+1 := rfl
  have prevFit : previousSet p⊆Icc 1 (p*(p+1)+1) := by
    intro x hx
    obtain ⟨box,no⟩:=mem_sdiff.mp hx
    obtain ⟨lo,hi⟩:=mem_Icc.mp box
    have ne : x≠lastLength p := fun eq => no (eq ▸ mem)
    exact mem_Icc.mpr ⟨lo,by omega⟩
  have total:=card_sdiff_add_card_eq_card good.1
  change (previousSet p).card+(pattern p 1 (p+1)).card=(Icc 1 (lastLength p)).card at total
  have size:=good.2.1
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at total
  refine ⟨prevFit,complement_free (k:=p+2) (by omega) good.2.2.2.1,by omega,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
  intro inside
  rcases mem_insert.mp inside with outer | core
  · omega
  · have cap:=core_upper core;omega

theorem unique_previous {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p)
    {S : Finset ℕ} (fit : S⊆Icc 1 (p*(p+1)+1)) (free : (S:Set ℕ).IsAPOfLengthFree (p+2))
    (size : S.card=p*p+1) : S=previousSet p := by
  let U:=Icc 1 (lastLength p)
  have un : U.card=p*p+p+2 := by simp [U,lastLength];ring
  have before : lastLength p=p*(p+1)+1+1 := rfl
  have fits : S⊆U := fun x m => mem_Icc.mpr ⟨(mem_Icc.mp (fit m)).1,by have := (mem_Icc.mp (fit m)).2;omega⟩
  have total:=card_sdiff_add_card_eq_card fits
  have mem:=exact_holes prime hp complete (sdiff_subset (s:=U) (t:=S)) (complement_hits (by omega) free) (by omega)
  have fin : lastLength p∈U\S := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,by
    intro m;have := (mem_Icc.mp (fit m)).2;omega⟩
  have form:=only_last hp mem fin
  change S=U\pattern p 1 (p+1)
  rw [←form,Finset.sdiff_sdiff_eq_self fits]

theorem previous_size {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    r (p+2) (p*(p+1)+1)=p*p+1 := by
  obtain ⟨fit,free,size,_⟩:=previous_witness prime hp
  have lower:=ProgressionProduct.card_le_maxCard fit free
  have mono:=ProgressionProduct.maxCard_monotone (p+2) (show p*(p+1)+1≤lastLength p by dsimp [lastLength];omega)
  exact le_antisymm (mono.trans (size_of_list prime hp complete).le) (size ▸ lower)

theorem four_values {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    r (p+2) (p*(p+1))=p*p ∧ r (p+2) (p*(p+1)+1)=p*p+1 ∧
    r (p+2) (p*(p+1)+2)=p*p+1 ∧ r (p+2) (p*(p+1)+3)=p*p+1 := by
  let m:=p*(p+1)
  have ar : m=p*p+p := by dsimp [m];ring
  have mid:=previous_size prime hp complete
  have next:=size_of_list prime hp complete
  change r (p+2) (m+1)=p*p+1 at mid
  change r (p+2) (m+2)=p*p+1 at next
  have mono (a b : ℕ) (cmp : a≤b) : r (p+2) a≤r (p+2) b := ProgressionProduct.maxCard_monotone _ cmp
  have step:=Erdos142Seven.subadditive (p+2) m 1 (by omega)
  have one:=Erdos142ScaleLoss.interval_cap (p+2) 1
  have low : p*p≤r (p+2) m := by omega
  have upper:=mono m (m+1) (by omega)
  have forced : r (p+2) m=p*p := by
    by_contra! wrong
    obtain ⟨S,fit,free,sz⟩:=ProgressionProduct.extremizer (k:=p+2) (by omega) m
    change S.card=r (p+2) m at sz
    have sub : S⊆Icc 1 (m+1) := fun x m' => mem_Icc.mpr ⟨(mem_Icc.mp (fit m')).1,by have := (mem_Icc.mp (fit m')).2;omega⟩
    have only:=unique_previous prime hp complete sub free (by omega)
    have last:= (previous_witness prime hp).2.2.2
    rw [←only] at last
    have top:=(mem_Icc.mp (fit last)).2
    change m+1 ≤ m at top;omega
  have h:=(threshold (by omega : 1<p+2)).mp (threshold_of_list prime hp complete).le
  change p+2≤(m+3)-r (p+2) (m+3) at h
  have more:=mono (m+2) (m+3) (by omega)
  exact ⟨forced,mid,next,by change r (p+2) (m+3)=p*p+1;omega⟩

theorem previous_mixed {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    w₂ (p+2) (p+1)=p*(p+1)+2 := by
  let m:=p*(p+1)
  have ar : m=p*p+p := by dsimp [m];ring
  have v:=previous_size prime hp complete
  have w:=size_of_list prime hp complete
  change r (p+2) (m+1)=p*p+1 at v
  change r (p+2) (m+2)=p*p+1 at w
  have lo:=threshold (k:=p+2) (c:=p+1) (n:=m+1) (by omega)
  have hi:=threshold (k:=p+2) (c:=p+1) (n:=m+2) (by omega)
  unfold holes at lo hi
  change w₂ (p+2) (p+1)=m+2
  omega

#print axioms unique_previous
#print axioms four_values
#print axioms previous_mixed
end Erdos142OptimizerSearch
