import OtimosNaPenultimaCor
import CensoDeOnzeComprimentos

/-! Compare two adjacent lengths on explicit intervals and follow the
six optimizers up to the first step-43 progression at length 46. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

theorem cover_46 : CoveredAbove 43 46 3 := by
  intro v low hi
  interval_cases v <;> first
    | exact ⟨2,by decide,by decide,by decide⟩
    | exact ⟨3,by decide,by decide,by decide⟩

theorem small_census {c t m : ℕ} (lo : 9 ≤ c) (hi : c ≤ 43) (tt : t ≤ 4)
    (m2 : 2 ≤ m) (m3 : m ≤ 3) :
    let n:=c*43-1+t
    let w:=1+2*m-t
    (largestFreeSets (43+m) n).card=w ∧ r (43+m) n=n-(c-1) := by
  let w:=1+2*m-t
  have w7 : w ≤ 7 := by dsimp only [w];omega
  have left_ : w-2*m ≤ 1 := by dsimp only [w];omega
  have pay:=Nat.mul_le_mul_left m (show 2*3+w+1 ≤ 14 by omega)
  apply (prime_optimizer_profile (p:=43) (m:=m) (d:=3) (c:=c) (w:=w) (n:=c*43-1+t)
    (by decide) m2 (by decide) (by omega) (by omega) (fun v vp vh => cover_46 v vp (by omega))
    (by omega) (by omega) (by omega) (by dsimp only [w];omega) (by omega) _).2
  dsimp only [w];omega

theorem two_lengths_at_1849 :
    r 45 1849=1807 ∧ r 46 1849=1807 ∧ (largestFreeSets 45 1849).card=4 ∧
    (largestFreeSets 46 1849).card=6 ∧ (largestFreeSets 46 1849\largestFreeSets 45 1849).card=2 := by
  obtain ⟨a,b⟩:=small_census (c:=43) (m:=2) (t:=1) (by decide) le_rfl (by decide) le_rfl (by decide)
  obtain ⟨e,f⟩:=small_census (c:=43) (m:=3) (t:=1) (by decide) le_rfl (by decide) (by decide) le_rfl
  change (largestFreeSets 45 1849).card=4 at a
  change (largestFreeSets 46 1849).card=6 at e
  change r 45 1849=1807 at b
  change r 46 1849=1807 at f
  exact ⟨b,f,a,e,two_new_optimizers (k:=45) (by decide) (b.trans f.symm) (e.trans (congrArg (·+2) a.symm))⟩

theorem six_then_one_at_46 :
    (largestFreeSets 46 1935).card=6 ∧ r 46 1935=1891 ∧
    largestFreeSets 46 1936={Icc 1 1936\regularSites 43 1 45} ∧ r 46 1936=1892 ∧
    r 46 1937=1892 := by
  obtain ⟨_,size,val_⟩:=before_prime_step (p:=43) (m:=3) (d:=3) (n:=1935) (w:=6)
    (by decide) (by decide) (by decide) (by decide) cover_46 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have unique_:=only_first_residue (p:=43) (m:=3) (d:=3) (by decide) (by decide) (by decide)
    (by decide) cover_46 (by decide) (by decide)
  have right_:=length_46.2.2
  exact ⟨size,val_,unique_,length_46.2.1 1936 (by decide) le_rfl,by omega⟩

#print axioms small_census
#print axioms two_lengths_at_1849
#print axioms six_then_one_at_46
end Erdos142OrderedSites
