import ContagemDeTranslacoesOtimas

/-! Pass from minimum hitting sets to the actual family of largest
progression-free subsets and compare families at consecutive lengths. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142CompositeExtremal Erdos142Seven
set_option maxHeartbeats 1600000

noncomputable def largestFreeSets (k n : ℕ) : Finset (Finset ℕ) := by
  classical exact (Icc 1 n).powerset.filter fun S => (S:Set ℕ).IsAPOfLengthFree k ∧ S.card=r k n

theorem mem_largestFreeSets {k n : ℕ} {S : Finset ℕ} :
    S∈largestFreeSets k n ↔ S⊆Icc 1 n ∧ (S:Set ℕ).IsAPOfLengthFree k ∧ S.card=r k n := by
  classical simp [largestFreeSets]

theorem complement_equivalence {k n c : ℕ} (hk : 1 < k) (c1 : 0 < c)
    (cn : c-1 ≤ n) (val_ : r k n=n-(c-1)) :
    largestFreeSets k n=(coversOfBudget k n c).image (fun H => Icc 1 n\H) ∧
    (largestFreeSets k n).card=(coversOfBudget k n c).card := by
  classical
  let U:=Icc 1 n
  have uc : U.card=n := by simp [U]
  have fam : largestFreeSets k n=(coversOfBudget k n c).image (fun H => U\H) := by
    ext S;rw [mem_largestFreeSets];constructor
    · rintro ⟨fit,free,sz⟩
      have cnt:=card_sdiff_add_card_eq_card fit
      change (U\S).card+S.card=U.card at cnt
      refine mem_image.mpr ⟨U\S,mem_coversOfBudget.mpr ⟨sdiff_subset,complement_hits hk free,by omega⟩,?_⟩
      exact Finset.sdiff_sdiff_eq_self fit
    · intro mem
      obtain ⟨H,h,rfl⟩:=mem_image.mp mem
      obtain ⟨fit,hit,few⟩:=mem_coversOfBudget.mp h
      have safe:=complement_free (n:=n) hk hit
      have maximum:=ProgressionProduct.card_le_maxCard (sdiff_subset (s:=U) (t:=H)) safe
      change (U\H).card ≤ r k n at maximum
      have cnt:=card_sdiff_add_card_eq_card fit
      change (U\H).card+H.card=U.card at cnt
      exact ⟨sdiff_subset,safe,by omega⟩
  refine ⟨fam,?_⟩
  rw [fam,card_image_of_injOn]
  intro H h K u same
  have eq:=congrArg (fun F : Finset ℕ => U\F) same
  change U\(U\H)=U\(U\K) at eq
  rwa [Finset.sdiff_sdiff_eq_self (mem_coversOfBudget.mp h).1,Finset.sdiff_sdiff_eq_self (mem_coversOfBudget.mp u).1] at eq

theorem nested_when_equal {k l n : ℕ} (hk : 1 < k) (kl : k ≤ l) (equal : r k n=r l n) :
    largestFreeSets k n⊆largestFreeSets l n := by
  intro S h
  obtain ⟨fit,free,sz⟩:=mem_largestFreeSets.mp h
  refine mem_largestFreeSets.mpr ⟨fit,?_,sz.trans equal⟩
  apply (free_iff (by omega) _).mpr
  intro a e ep path
  exact (free_iff hk _).mp free a e ep (fun i ik => path i (by omega))

theorem optimizer_profile_from_census {p m c n w : ℕ} (hk : 1 < p+m) (c1 : 0 < c) (cn : c-1 ≤ n)
    (fam : coversOfBudget (p+m) n c=(range w).image (shiftedSites p m c))
    (number : (coversOfBudget (p+m) n c).card=w) (value : r (p+m) n=n-(c-1)) :
    largestFreeSets (p+m) n=(range w).image (fun b => Icc 1 n\shiftedSites p m c b) ∧
    (largestFreeSets (p+m) n).card=w ∧ r (p+m) n=n-(c-1) := by
  obtain ⟨g,count⟩:=complement_equivalence hk c1 cn value
  exact ⟨by rw [g,fam,image_image];rfl,count.trans number,value⟩

theorem prime_optimizer_profile {p m d c n w : ℕ} (pr : p.Prime) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < c) (last_ : c+2 ≤ p+m) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+(w-2*m) ≤ p+m) (price : m*(2*d+w+1)+(w-2*m) ≤ p+m)
    (wp : w ≤ p) (w1 : 0 < w) (room : w+2 ≤ c) (edge : n+w=c*p+2*m) :
    largestFreeSets (p+m) n=(range w).image (fun b => Icc 1 n\shiftedSites p m c b) ∧
    (largestFreeSets (p+m) n).card=w ∧ r (p+m) n=n-(c-1) := by
  obtain ⟨f,h,v⟩:=prime_translation_census pr m2 d2 dc last_ cover cost price wp w1 room edge
  have cap:=Nat.le_mul_of_pos_right (c-1) pr.pos
  have cut:=Nat.mul_le_mul_right p (show c-1+1 ≤ c by omega)
  rw [Nat.succ_mul] at cut
  exact optimizer_profile_from_census (by omega) (by omega) (by omega) f h v

#print axioms prime_optimizer_profile
#print axioms nested_when_equal
end Erdos142OrderedSites
