import ExtensoesDeMaximizadores

/-! Fully explicit instances. In 1280 disjoint intervals of 26
successive endpoints the eleven extremal families grow horizontally
by two and lose one extendible choice vertically. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven
set_option maxHeartbeats 2200000

theorem cover_1327 : CoveredAbove 1327 (1327+12) 31 := by
  intro v lo hi
  interval_cases v <;> first
    | exact ⟨2,by decide,by decide,by decide⟩
    | exact ⟨3,by decide,by decide,by decide⟩
    | exact ⟨7,by decide,by decide,by decide⟩
    | exact ⟨11,by decide,by decide,by decide⟩
    | exact ⟨13,by decide,by decide,by decide⟩
    | exact ⟨31,by decide,by decide,by decide⟩

theorem eleven_census {c t m : ℕ} (lo : 48 ≤ c) (hi : c ≤ 1327) (tt : t ≤ 25)
    (m2 : 2 ≤ m) (mM : m ≤ 12) :
    let n:=c*1327-22+t
    let w:=22+2*m-t
    largestFreeSets (1327+m) n=(range w).image (fun b => Icc 1 n\shiftedSites 1327 m c b) ∧
    (largestFreeSets (1327+m) n).card=w ∧ r (1327+m) n=n-(c-1) := by
  let w:=22+2*m-t
  have cap : w ≤ 46 := by dsimp only [w];omega
  have ext_ : w-2*m ≤ 22 := by dsimp only [w];omega
  have pay:=Nat.mul_le_mul_left m (show 2*31+w+1 ≤ 109 by omega)
  apply prime_optimizer_profile (w:=w) (d:=31) (by norm_num : Nat.Prime 1327) m2
    (by decide) (by omega) (by omega) (fun v vl vh => cover_1327 v vl (by omega))
    (by omega) (by omega) (by omega) (by dsimp only [w];omega) (by omega)
  dsimp only [w];omega

theorem eleven_horizontal {c t m : ℕ} (lo : 48 ≤ c) (hi : c ≤ 1327) (tt : t ≤ 25)
    (m2 : 2 ≤ m) (mM : m < 12) :
    let n:=c*1327-22+t
    (largestFreeSets (1327+m+1) n\largestFreeSets (1327+m) n).card=2 := by
  let n:=c*1327-22+t
  obtain ⟨before,sz⟩:=(eleven_census lo hi tt m2 (by omega)).2
  obtain ⟨after,sucsz⟩:=(eleven_census lo hi tt (show 2 ≤ m+1 by omega) (by omega)).2
  change (largestFreeSets (1327+m) n).card=22+2*m-t at before
  change (largestFreeSets (1327+m+1) n).card=22+2*(m+1)-t at after
  apply two_new_optimizers (k:=1327+m) (n:=n) (by omega) (sz.trans sucsz.symm)
  omega

theorem eleven_vertical {c t m : ℕ} (lo : 48 ≤ c) (hi : c ≤ 1327) (tt : t < 25)
    (m2 : 2 ≤ m) (mM : m ≤ 12) :
    let n:=c*1327-22+t
    (largestFreeSets (1327+m) n\(largestFreeSets (1327+m) (n+1)).image (fun S => S.erase (n+1))).card=1 := by
  let n:=c*1327-22+t
  obtain ⟨one,v⟩:=(eleven_census lo hi (by omega : t ≤ 25) m2 mM).2
  obtain ⟨two,u⟩:=(eleven_census lo hi (by omega : t+1 ≤ 25) m2 mM).2
  change (largestFreeSets (1327+m) n).card=22+2*m-t at one
  change (largestFreeSets (1327+m) (n+1)).card=22+2*m-(t+1) at two
  change r (1327+m) n=n-(c-1) at v
  change r (1327+m) (n+1)=n+1-(c-1) at u
  have cn : c-1 ≤ n := by dsimp only [n];omega
  apply one_optimizer_lost (k:=1327+m) (n:=n) (by omega) (by omega) (by omega)

theorem center_1327 (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 12) :
    r (1327+m) 1760929=1759603 ∧ (largestFreeSets (1327+m) 1760929).card=2*m := by
  obtain ⟨sz,v⟩:=(eleven_census (c:=1327) (t:=22) (by decide) le_rfl (by decide) lo hi).2
  exact ⟨v,by simpa only [show 22+2*m-22=2*m by omega] using sz⟩

#print axioms eleven_census
#print axioms eleven_horizontal
#print axioms eleven_vertical
#print axioms center_1327
end Erdos142OrderedSites
