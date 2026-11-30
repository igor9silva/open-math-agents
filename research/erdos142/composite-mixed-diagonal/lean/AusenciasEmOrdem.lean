import DiagonalUnicaDeLandman
import JanelasCheiasDeResiduos

/-! Order the omitted sites between the two sentinels 0 and n+1.
A repeated residue of adjacent omitted sites forces a short surrounding
interval. This is the local residue argument of Landman–Robertson–Culver. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 1600000

structure Ordered (n c : ℕ) (H : Finset ℕ) (y : ℕ→ℕ) : Prop where
  first : y 0=0
  last_ : y c=n+1
  rising : ∀ {i j : ℕ},i < j → j≤c → y i < y j
  support : ∀ {x : ℕ},x∈H ↔ ∃ i,0  <  i ∧ i < c ∧ y i=x

theorem ordered_exists {n c : ℕ} {H : Finset ℕ} (lo : 2≤c) (fit : H⊆Icc 1 n)
    (size : H.card=c-1) : ∃ y,Ordered n c H y := by
  classical
  let e:=H.orderIsoOfFin size
  let y (i : ℕ):ℕ:=if i=0 then 0 else if hi:i < c then
    (e ⟨i-1,by omega⟩).val else n+1
  have inner (i : ℕ) (h : 0 < i) (hi : i < c) :
      y i=(e ⟨i-1,by omega⟩).val := by simp [y,hi,show i≠0 by omega]
  have inside (i : ℕ) (h : 0 < i) (hi : i < c) : y i∈H := by rw [inner i h hi];exact (e _).property
  have fn : y 0=0 := by simp [y]
  have ln : y c=n+1 := by simp [y,show c≠0 by omega]
  refine ⟨y,fn,ln,?_,?_⟩
  · intro i j ij jc
    by_cases zero : i=0
    · subst i;rw [fn]
      by_cases last_ : j=c
      · rw [last_,ln];omega
      · exact (mem_Icc.mp (fit (inside j ij (by omega)))).1
    by_cases last_ : j=c
    · subst j;rw [ln]
      exact Nat.lt_succ_of_le (mem_Icc.mp (fit (inside i (by omega) ij))).2
    rw [inner i (by omega) (by omega),inner j (by omega) (by omega)]
    apply e.strictMono
    change i-1 < j-1;omega
  · intro x;constructor
    · intro m
      let i:=e.symm ⟨x,m⟩
      have bound:=i.isLt
      refine ⟨i.val+1,by omega,by omega,?_⟩
      rw [inner _ (by omega) (by omega)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,m⟩)
    · rintro ⟨i,i1,ic,rfl⟩;exact inside i i1 ic

theorem Ordered.mono {n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ} (h : Ordered n c H y)
    {i j : ℕ} (ij : i≤j) (jc : j≤c) : y i≤y j := by
  rcases lt_or_eq_of_le ij with lt|rfl
  · exact (h.rising lt jc).le
  · exact le_rfl

theorem unit_gap {k n c : ℕ} {H : Finset ℕ} {y : ℕ→ℕ} (h : Ordered n c H y)
    (kp : 0  <  k) (hit : hits k n H) {j : ℕ} (jc : j < c) : y (j+1)≤y j+k := by
  by_contra! big
  have cap:=(h.mono (i:=j+1) (j:=c) (by omega) le_rfl).trans_eq h.last_
  obtain ⟨i,ik,m⟩:=hit (y j+1,1) ⟨by change 1≤y j+1;omega,show 0 < 1 by decide,
    by change y j+1+(k-1)*1≤n;omega⟩
  obtain ⟨v,_,vc,eq⟩:=h.support.mp m
  change y v=y j+1+i*1 at eq
  by_cases early : v≤j
  · have:=h.mono early jc.le;omega
  · have:=h.mono (i:=j+1) (j:=v) (by omega) vc.le;omega

/-- A full run of k*t sites between two sentinels forces the t intermediate
holes to occupy distinct residue classes modulo t. -/
theorem window_injective {k n c t b : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0  <  k) (hit : hits k n H) (tp : 0  <  t)
    (bc : b+t+1≤c) (long : y b+k*t < y (b+t+1)) :
    Set.InjOn (fun i => y (b+1+i)%t) (range t : Finset ℕ) := by
  let W:=H∩Icc (y b+1) (y b+k*t)
  let f (i : ℕ):=y (b+1+i)%t
  have cap:=(h.mono bc le_rfl).trans_eq h.last_
  have res:=full_residues kp tp (start:=y b) (by omega) hit
  change W.image (·%t)=range t at res
  have cover : range t ⊆ (range t).image f := by
    intro x hx
    rw [←res] at hx
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    obtain ⟨m,how⟩:=mem_inter.mp hw
    obtain ⟨left_,right_⟩:=mem_Icc.mp how
    obtain ⟨i,_,ic,rfl⟩:=h.support.mp m
    have low : b < i := by
      by_contra! wrong
      have:=h.mono wrong (show b≤c by omega);omega
    have hi : i < b+t+1 := by
      by_contra! wrong
      have:=h.mono wrong ic.le;omega
    exact mem_image.mpr ⟨i-(b+1),mem_range.mpr (by omega),by dsimp only [f];rw [show b+1+(i-(b+1))=i by omega]⟩
  exact card_image_iff.mp (Nat.le_antisymm card_image_le (card_le_card cover))

theorem short_of_repeat {k n c t b j : ℕ} {H : Finset ℕ} {y : ℕ→ℕ}
    (h : Ordered n c H y) (kp : 0  <  k) (hit : hits k n H) (tp : 0  <  t)
    (bc : b+t+1≤c) (bj : b < j) (inside : j+1≤b+t) (same : y j%t=y (j+1)%t) :
    y (b+t+1)≤y b+k*t := by
  by_contra! long
  have inj:=window_injective h kp hit tp bc long
  have collide:=inj (x₁:=j-(b+1)) (x₂:=j+1-(b+1)) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by
    change y (b+1+(j-(b+1)))%t=y (b+1+(j+1-(b+1)))%t
    rwa [show b+1+(j-(b+1))=j by omega,show b+1+(j+1-(b+1))=j+1 by omega])
  omega

#print axioms ordered_exists
#print axioms short_of_repeat
end Erdos142OrderedSites
