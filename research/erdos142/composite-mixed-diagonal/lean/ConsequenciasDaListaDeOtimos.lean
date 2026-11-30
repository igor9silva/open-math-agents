import VerificaOsPadroesExcepcionais

/-! A complete list at the last colorable length determines both the
extremal function and the mixed number. The common unused site 3 forces
the transversal budget to be saturated. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142MissingSites Erdos142CompositeExtremal Erdos142Composite
open Erdos142MixedPlateau Erdos142Seven
set_option maxHeartbeats 3100000
set_option maxRecDepth 30000

def holeFamily (p : ℕ) : Finset (Finset ℕ) := (known p).toFinset.image (fun l => l.toFinset)

theorem member_good {p : ℕ} (prime : p.Prime) (hp : 5≤p) {H : Finset ℕ} (mem : H∈holeFamily p) :
    Good p H := by
  obtain ⟨l,member,rfl⟩:=mem_image.mp mem
  exact listed_good prime hp (List.mem_toFinset.mp member)

theorem exact_holes {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) {H : Finset ℕ}
    (fit : H⊆Icc 1 (lastLength p)) (hit : hits (p+2) (lastLength p) H) (budget : H.card≤p+1) :
    H∈holeFamily p := by
  by_cases full : H.card=p+1
  · obtain ⟨l,mem,sub⟩:=complete H fit hit full
    have good:=listed_good prime hp mem
    have eq:=eq_of_subset_of_card_le sub (show l.toFinset.card≤H.card by rw [full,good.2.1])
    exact mem_image.mpr ⟨l,List.mem_toFinset.mpr mem,eq.symm⟩
  have nlarge:=Nat.le_mul_of_pos_right p (show 0<p+1 by omega)
  let U:=Icc 1 (lastLength p)
  have inside : insert 3 H⊆U := insert_subset (mem_Icc.mpr ⟨by decide,by dsimp [lastLength];omega⟩) fit
  have count:=card_insert_le 3 H
  obtain ⟨K,sub,kfit,ks⟩:=exists_subsuperset_card_eq inside (by omega : (insert 3 H).card≤p+1)
    (show p+1≤U.card by simp [U,lastLength];omega)
  have kh : hits (p+2) (lastLength p) K := by
    intro e ok;obtain ⟨i,ik,m⟩:=hit e ok
    exact ⟨i,ik,sub (mem_insert_of_mem m)⟩
  obtain ⟨l,mem,km⟩:=complete K kfit kh ks
  exact ((listed_good prime hp mem).2.2.1 (km (sub (mem_insert_self ..)))).elim

theorem size_of_list {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    r (p+2) (lastLength p)=p*p+1 := by
  let N:=lastLength p
  let U:=Icc 1 N
  have un : U.card=N := by simp [U]
  have nv : N=p*p+p+2 := by dsimp [N,lastLength];ring
  have good:=regular_good (j:=0) prime hp (show 1∈Icc 1 2 by decide) (by omega)
  have lb:=ProgressionProduct.card_le_maxCard (sdiff_subset (s:=U) (t:=pattern p 1 0))
    (complement_free (by omega : 1<p+2) good.2.2.2.1)
  change (U\pattern p 1 0).card ≤ r (p+2) N at lb
  have ts:=card_sdiff_add_card_eq_card good.1
  change (U\pattern p 1 0).card+(pattern p 1 0).card=U.card at ts
  obtain ⟨S,fit,free,s⟩:=ProgressionProduct.extremizer (k:=p+2) (by omega) N
  change S.card=r (p+2) N at s
  have total:=card_sdiff_add_card_eq_card fit
  change (U\S).card+S.card=U.card at total
  have tc:=good.2.1
  have mem:=exact_holes prime hp complete (sdiff_subset (s:=U) (t:=S))
    (complement_hits (n:=N) (by omega) free) (by omega)
  have holes : (U\S).card=p+1 := (member_good prime hp mem).2.1
  change r (p+2) N=p*p+1;omega

theorem family_of_list {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    optimizers p=(holeFamily p).image (fun H => Icc 1 (lastLength p)\H) := by
  classical
  let U:=Icc 1 (lastLength p)
  have uc : U.card=p*p+p+2 := by simp [U,lastLength];ring
  have maxSize:=size_of_list prime hp complete
  ext S
  constructor
  · intro inside
    obtain ⟨fit_,free,size⟩:=mem_filter.mp inside
    have fit : S⊆U := mem_powerset.mp fit_
    have total:=card_sdiff_add_card_eq_card fit
    change (U\S).card+S.card=U.card at total
    have val : S.card=p*p+1 := size.trans maxSize
    have mem:=exact_holes prime hp complete (sdiff_subset (s:=U) (t:=S))
      (complement_hits (n:=lastLength p) (by omega) free) (by omega)
    exact mem_image.mpr ⟨U\S,mem,Finset.sdiff_sdiff_eq_self fit⟩
  · rintro mem;obtain ⟨H,hm,rfl⟩:=mem_image.mp mem
    obtain ⟨fit,size,_,hit,_⟩:=member_good prime hp hm
    have total:=card_sdiff_add_card_eq_card fit
    change (U\H).card+H.card=U.card at total
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,complement_free (k:=p+2) (n:=lastLength p) (by omega) hit,by
      change (U\H).card=r (p+2) (lastLength p);omega⟩

theorem hole_count {p : ℕ} (hp : 5≤p) : (holeFamily p).card=
    2*(p+2)+(if p=7 then 11 else if p=13 then 1 else 0) := by
  by_cases s : p=7
  · subst p;decide +kernel
  by_cases t : p=13
  · subst p;decide +kernel
  rw [if_neg s,if_neg t,Nat.add_zero]
  have fam : holeFamily p=(parameters p).image (fun v => pattern p v.1 v.2) := by
    ext H
    constructor
    · intro in_;obtain ⟨l,member,rfl⟩:=mem_image.mp in_
      have mem : l∈regular p := by simpa [known,s,t] using List.mem_toFinset.mp member
      obtain ⟨c,cb,j,jp,rfl⟩:=regular_form mem
      exact mem_image.mpr ⟨(c,j),mem_product.mpr ⟨cb,mem_range.mpr jp⟩,(template_finset ..).symm⟩
    · intro in_;obtain ⟨⟨c,j⟩,member,rfl⟩:=mem_image.mp in_
      obtain ⟨cb,jp⟩:=mem_product.mp member
      exact mem_image.mpr ⟨template p c j,List.mem_toFinset.mpr (listed_template cb (mem_range.mp jp)),template_finset ..⟩
  rw [fam,card_image_of_injOn]
  · simp [parameters]
  · intro ⟨c,j⟩ mem ⟨d,h⟩ mem' eq
    obtain ⟨rfl,rfl⟩:=pattern_inj (by omega) (mem_product.mp mem).1 (mem_product.mp mem').1 eq
    rfl

theorem count_of_list {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    (optimizers p).card=2*(p+2)+(if p=7 then 11 else if p=13 then 1 else 0) := by
  rw [family_of_list prime hp complete,card_image_of_injOn,hole_count hp]
  intro H h K k eq
  have same:=congrArg (fun T : Finset ℕ => Icc 1 (lastLength p)\T) eq
  exact (Finset.sdiff_sdiff_eq_self (member_good prime hp h).1) ▸
    (Finset.sdiff_sdiff_eq_self (member_good prime hp k).1) ▸ same

theorem threshold_of_list {p : ℕ} (prime : p.Prime) (hp : 5≤p) (complete : Classified p) :
    w₂ (p+2) (p+2)=p*(p+1)+3 := by
  refine le_antisymm ?_ (composite_diagonal_lower prime (by omega))
  let N:=lastLength p
  have long:=Nat.le_mul_of_pos_right p (show 0<p+1 by omega)
  have arithmetic : N+1=p*(p+1)+3 := rfl
  rw [←arithmetic]
  apply mixed_le_of_no_hit (by omega) (by dsimp only [N,lastLength];omega)
  intro H _ hit few
  let K:=H∩Icc 1 N
  have kh : hits (p+2) N K := by
    rintro ⟨a,d⟩ ⟨a1,dp,lo⟩
    change a+(p+2-1)*d≤N at lo
    obtain ⟨i,ik,m⟩:=hit (a,d) ⟨a1,dp,by change a+(p+2-1)*d≤N+1;omega⟩
    have span:=Nat.mul_le_mul_right d (show i≤p+2-1 by omega)
    exact ⟨i,ik,mem_inter.mpr ⟨m,mem_Icc.mpr ⟨by change 1≤a+i*d;change 1≤a at a1;omega,
      by change a+i*d≤N;omega⟩⟩⟩
  have sub : K⊆H := inter_subset_left
  have mem : K∈holeFamily p := exact_holes (H:=K) prime hp complete inter_subset_right kh ((card_le_card sub).trans (by omega))
  obtain ⟨_,size,_,_,a,d,a1,dp,fin,miss⟩:=member_good prime hp mem
  have eq : K=H := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨i,ik,here⟩:=hit (a,d) ⟨a1,dp,by change a+(p+2-1)*d≤N+1;simpa [N] using fin.le⟩
  apply miss i ik
  rw [eq]
  exact here

#print axioms exact_holes
#print axioms size_of_list
#print axioms count_of_list
#print axioms threshold_of_list
end Erdos142OptimizerSearch
