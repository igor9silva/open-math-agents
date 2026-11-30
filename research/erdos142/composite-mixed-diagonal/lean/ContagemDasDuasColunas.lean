import ConstrucaoDasDuasColunas

/-! The exact extremal cardinal and the exact number of optimizing
progression-free subsets at the last colorable length. -/
namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Seven Erdos142Composite
set_option maxHeartbeats 2900000

theorem pattern_inj {p c d j h : ℕ} (hp : 3≤p) (box : c∈Icc 1 2) (box' : d∈Icc 1 2)
    (eq : pattern p c j=pattern p d h) : c=d ∧ j=h := by
  have bc:=mem_Icc.mp box
  have bd:=mem_Icc.mp box'
  have col : c=d := by
    by_contra ne
    have external (i : ℕ) (il : 1 ≤ i) (iu : i≤p) : c+i*p=3-d+h*p := by
      have mem : c+i*p∈pattern p c j := mem_insert_of_mem (core_mem il iu)
      rw [eq] at mem
      apply outside_unique hp box' mem
      simpa only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show c<p by omega)] using ne
    have one:=external 1 (by decide) (by omega)
    have two:=external 2 (by decide) (by omega)
    rw [Nat.one_mul] at one;rw [Nat.two_mul] at two;omega
  subst d
  have mem : 3-c+j*p∈pattern p c h := eq ▸ (mem_insert_self .. : 3-c+j*p∈pattern p c j)
  have same:=outside_unique hp box mem (by
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show 3-c<p by omega)]
    omega)
  have dist:=Nat.add_left_cancel same
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0<p) dist⟩

def parameters (p : ℕ) : Finset (ℕ×ℕ) := (Icc 1 2) ×ˢ (range (p+2))
def lastLength (p : ℕ) := p*(p+1)+2

theorem complement_free {k n : ℕ} {H : Finset ℕ} (hk : 1<k) (hit : hits k n H) :
    ((Icc 1 n\H : Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff hk _).mpr;intro a d dp path
  have st:=path 0 (by omega)
  have en:=path (k-1) (by omega)
  have low:=(mem_Icc.mp (mem_sdiff.mp st).1).1
  have high:=(mem_Icc.mp (mem_sdiff.mp en).1).2
  obtain ⟨i,ik,m⟩:=hit (a,d) ⟨by simpa using low,dp,high⟩
  exact (mem_sdiff.mp (path i ik)).2 m

theorem complement_hits {k n : ℕ} {S : Finset ℕ} (hk : 1<k) (free : (S:Set ℕ).IsAPOfLengthFree k) :
    hits k n (Icc 1 n\S) := by
  rintro ⟨a,d⟩ ⟨lo,hd,hi⟩
  by_contra! missed
  apply (free_iff hk _).mp free a d hd
  intro i small
  have le := Nat.mul_le_mul_right d (show i≤k-1 by omega)
  have inside : a+i*d∈Icc 1 n := mem_Icc.mpr ⟨by change 1≤a at lo;omega,by change a+(k-1)*d≤n at hi;omega⟩
  by_contra! outside
  exact missed i small (mem_sdiff.mpr ⟨inside,outside⟩)

theorem exact_size {p : ℕ} (prime : p.Prime) (low : 41≤p) (comp : ¬(p+2).Prime) :
    r (p+2) (lastLength p)=p*p+1 := by
  let N:=lastLength p
  let U:=Icc 1 N
  have un : U.card=N := by simp [U]
  have nv : N=p*p+p+2 := by dsimp [N,lastLength];ring
  let T:=pattern p 1 0
  have box : 1∈Icc 1 2 := by decide
  have tf : T⊆U := pattern_fits (by omega) box (by omega)
  have tc : T.card=p+1 := pattern_card (by omega) box
  have safe:=complement_free (by omega : 1<p+2) (pattern_hits prime (by omega) box (by omega : 0<p+2))
  have lb:=ProgressionProduct.card_le_maxCard (sdiff_subset (s:=U) (t:=T)) safe
  change (U\T).card ≤ r (p+2) N at lb
  have tsize:=card_sdiff_add_card_eq_card tf
  obtain ⟨S,fit,free,s⟩:=ProgressionProduct.extremizer (k:=p+2) (by omega) N
  change S.card=r (p+2) N at s
  have total:=card_sdiff_add_card_eq_card fit
  change (U\S).card+S.card=U.card at total
  obtain ⟨c,cb,j,_,form⟩:=only_patterns prime low comp (sdiff_subset (s:=U) (t:=S))
    (complement_hits (n:=N) (by omega) free) (by omega)
  have holes : (U\S).card=p+1 := by rw [form];exact pattern_card (by omega) cb
  change r (p+2) N=p*p+1;omega

noncomputable def optimizers (p : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 (lastLength p)).powerset.filter fun S =>
    (S:Set ℕ).IsAPOfLengthFree (p+2) ∧ S.card=r (p+2) (lastLength p)

theorem optimizer_family {p : ℕ} (prime : p.Prime) (low : 41≤p) (comp : ¬(p+2).Prime) :
    optimizers p=(parameters p).image (fun v => Icc 1 (lastLength p)\pattern p v.1 v.2) := by
  classical
  let U:=Icc 1 (lastLength p)
  have uc : U.card=p*p+p+2 := by simp [U,lastLength];ring
  have maxSize:=exact_size prime low comp
  ext S
  constructor
  · intro inside
    obtain ⟨fit_,free,size⟩:=mem_filter.mp inside
    have fit : S⊆U := mem_powerset.mp fit_
    have total:=card_sdiff_add_card_eq_card fit
    have val : S.card=p*p+1 := size.trans maxSize
    obtain ⟨c,cb,j,jp,form⟩:=only_patterns prime low comp (sdiff_subset (s:=U) (t:=S))
      (complement_hits (n:=lastLength p) (by omega) free) (by omega)
    exact mem_image.mpr ⟨(c,j),mem_product.mpr ⟨cb,mem_range.mpr jp⟩,by
      change U\pattern p c j=S;rw [←form,Finset.sdiff_sdiff_eq_self fit]⟩
  · intro inside;obtain ⟨⟨c,j⟩,mem,rfl⟩:=mem_image.mp inside
    obtain ⟨cb,jbound⟩:=mem_product.mp mem
    change c∈Icc 1 2 at cb
    have jp : j<p+2 := mem_range.mp jbound
    have fit : pattern p c j⊆U := pattern_fits (by omega) cb jp
    have total:=card_sdiff_add_card_eq_card fit
    have size : (pattern p c j).card=p+1 := pattern_card (by omega) cb
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      complement_free (k:=p+2) (H:=pattern p c j) (by omega) (pattern_hits prime (by omega) cb jp),by
        change (U\pattern p c j).card=r (p+2) (lastLength p);omega⟩

theorem optimizer_count {p : ℕ} (prime : p.Prime) (low : 41≤p) (comp : ¬(p+2).Prime) :
    (optimizers p).card=2*(p+2) := by
  rw [optimizer_family prime low comp,card_image_of_injOn]
  · simp [parameters]
  · intro ⟨c,j⟩ mem ⟨d,h⟩ mem' eq
    obtain ⟨cb,jp⟩:=mem_product.mp mem
    obtain ⟨db,hp⟩:=mem_product.mp mem'
    let U:=Icc 1 (lastLength p)
    have fit1 : pattern p c j⊆U := pattern_fits (p:=p) (by omega) cb (mem_range.mp jp)
    have fit2 : pattern p d h⊆U := pattern_fits (p:=p) (by omega) db (mem_range.mp hp)
    have flip:=congrArg (fun S : Finset ℕ => U\S) eq
    change U\(U\pattern p c j)=U\(U\pattern p d h) at flip
    rw [Finset.sdiff_sdiff_eq_self fit1,Finset.sdiff_sdiff_eq_self fit2] at flip
    obtain ⟨rfl,rfl⟩:=pattern_inj (by omega) cb db flip
    rfl

#print axioms exact_size
#print axioms optimizer_family
#print axioms optimizer_count
end Erdos142CompositeExtremal
