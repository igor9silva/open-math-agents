import FormaCanonicaConhecida00
import FormaCanonicaConhecida01
import FormaCanonicaConhecida02
import FormaCanonicaConhecida03
import FormaCanonicaConhecida04
import FormaCanonicaConhecida05
import FormaCanonicaConhecida06
import FormaCanonicaConhecida07
import FormaCanonicaConhecida08
import FormaCanonicaConhecida09
import FormaCanonicaConhecida10
import FormaCanonicaConhecida11
import FormaCanonicaConhecida12
import FormaCanonicaConhecida13
import FormaCanonicaConhecida14
import FormaCanonicaConhecida15
import ClassificacaoApenasNosMaximos101
namespace Erdos142AffineNormal
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142SquareExamples
open Erdos142AffineNormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Erdos142Classes Erdos142ClassOrbits
def canonicalMask (i : Fin 16) : ℕ := ([0x361b0e0171030400563530802,0x483729148c0807628e14602,0xc181801112d00cd0da806e42,0x82932e1981820812292914822,0x28e448d0013438a00b9142c2,0x162895004590c000350371c023,0x1a9b05190603089024350204b,0x28844c91011438a01a91c2e2,0x8e448d0013438a80b9142c2,0x12209b90d32380002026a009a3,0x680b704a05051200106162473,0x1a9b07190683089820350004a,0xd81d1c00201108d1440d46823,0x128701309401162504803390e2,0x1b03a456904091892a08112022,0x1303a456904091882b28112022] : List ℕ).getD i.val 0
def canonicalLabel (i : Fin 16) : ℕ := ([1553171,577415,2332085,3758931,449291,1373383,1481521,187211,449291,1702345,1751269,1481521,1279737,2238971,191315,191315] : List ℕ).getD i.val 0
def squareCount (i : Fin 16) : ℕ := ([21,21,20,20,21,20,22,20,21,20,20,21,22,21,21,21] : List ℕ).getD i.val 0
def quarticCount (i : Fin 16) : ℕ := ([12,11,12,13,11,12,11,11,11,13,12,11,12,12,11,11] : List ℕ).getD i.val 0
def knownCodes : Finset ℕ := (univ : Finset (Fin 16)).image canonicalMask
def knownLabels : Finset ℕ := (univ : Finset (Fin 16)).image canonicalLabel
theorem exact_numbers : knownCodes.card=16 ∧ knownLabels.card=13 := by decide +kernel
theorem known_canonical (i : Fin 16) : Canonical (decoded (canonicalMask i)) := by
  fin_cases i
  · exact FormaCanonicaConhecida00.canonical
  · exact FormaCanonicaConhecida01.canonical
  · exact FormaCanonicaConhecida02.canonical
  · exact FormaCanonicaConhecida03.canonical
  · exact FormaCanonicaConhecida04.canonical
  · exact FormaCanonicaConhecida05.canonical
  · exact FormaCanonicaConhecida06.canonical
  · exact FormaCanonicaConhecida07.canonical
  · exact FormaCanonicaConhecida08.canonical
  · exact FormaCanonicaConhecida09.canonical
  · exact FormaCanonicaConhecida10.canonical
  · exact FormaCanonicaConhecida11.canonical
  · exact FormaCanonicaConhecida12.canonical
  · exact FormaCanonicaConhecida13.canonical
  · exact FormaCanonicaConhecida14.canonical
  · exact FormaCanonicaConhecida15.canonical
theorem attached_to_class (i : Fin 16) : decoded (canonicalMask i)∈orbitOf (representative i) := by
  fin_cases i
  · exact in_orbit.mpr ⟨67,1,by decide,FormaCanonicaConhecida00.attached⟩
  · exact in_orbit.mpr ⟨54,27,by decide,FormaCanonicaConhecida01.attached⟩
  · exact in_orbit.mpr ⟨72,60,by decide,FormaCanonicaConhecida02.attached⟩
  · exact in_orbit.mpr ⟨79,78,by decide,FormaCanonicaConhecida03.attached⟩
  · exact in_orbit.mpr ⟨62,56,by decide,FormaCanonicaConhecida04.attached⟩
  · exact in_orbit.mpr ⟨34,80,by decide,FormaCanonicaConhecida05.attached⟩
  · exact in_orbit.mpr ⟨91,40,by decide,FormaCanonicaConhecida06.attached⟩
  · exact in_orbit.mpr ⟨23,45,by decide,FormaCanonicaConhecida07.attached⟩
  · exact in_orbit.mpr ⟨34,68,by decide,FormaCanonicaConhecida08.attached⟩
  · exact in_orbit.mpr ⟨58,64,by decide,FormaCanonicaConhecida09.attached⟩
  · exact in_orbit.mpr ⟨37,32,by decide,FormaCanonicaConhecida10.attached⟩
  · exact in_orbit.mpr ⟨60,1,by decide,FormaCanonicaConhecida11.attached⟩
  · exact in_orbit.mpr ⟨59,84,by decide,FormaCanonicaConhecida12.attached⟩
  · exact in_orbit.mpr ⟨54,100,by decide,FormaCanonicaConhecida13.attached⟩
  · exact in_orbit.mpr ⟨87,87,by decide,FormaCanonicaConhecida14.attached⟩
  · exact in_orbit.mpr ⟨87,87,by decide,FormaCanonicaConhecida15.attached⟩
theorem known_profile (i : Fin 16) : qCount (decoded (canonicalMask i))=squareCount i ∧
    hCount (decoded (canonicalMask i))=quarticCount i ∧
    quarterWord (decoded (canonicalMask i))=canonicalLabel i ∧
    fullWord (decoded (canonicalMask i))=canonicalMask i := by
  fin_cases i
  · exact FormaCanonicaConhecida00.profile
  · exact FormaCanonicaConhecida01.profile
  · exact FormaCanonicaConhecida02.profile
  · exact FormaCanonicaConhecida03.profile
  · exact FormaCanonicaConhecida04.profile
  · exact FormaCanonicaConhecida05.profile
  · exact FormaCanonicaConhecida06.profile
  · exact FormaCanonicaConhecida07.profile
  · exact FormaCanonicaConhecida08.profile
  · exact FormaCanonicaConhecida09.profile
  · exact FormaCanonicaConhecida10.profile
  · exact FormaCanonicaConhecida11.profile
  · exact FormaCanonicaConhecida12.profile
  · exact FormaCanonicaConhecida13.profile
  · exact FormaCanonicaConhecida14.profile
  · exact FormaCanonicaConhecida15.profile
theorem canonical_member {B : Finset G} (best : Canonical B) :
    B∈family univ ↔ ∃ i : Fin 16,B=decoded (canonicalMask i) := by
  constructor
  · intro member
    obtain ⟨i,_,u,v,nz,eq⟩:=mem_family.mp member
    exact ⟨i,(unique_normal (representative i)).unique ⟨in_orbit.mpr ⟨u,v,nz,eq⟩,best⟩
      ⟨attached_to_class i,known_canonical i⟩⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨u,v,nz,eq⟩:=in_orbit.mp (attached_to_class i)
    exact mem_family.mpr ⟨i,mem_univ _,u,v,nz,eq⟩
theorem recognized_by_word {B : Finset G} (best : Canonical B) :
    B∈family univ ↔ fullWord B∈knownCodes := by
  rw [canonical_member best]
  constructor
  · rintro ⟨i,rfl⟩
    rw [(known_profile i).2.2.2]
    exact mem_image_of_mem _ (mem_univ i)
  · intro h
    obtain ⟨i,_,eq⟩:=mem_image.mp h
    exact ⟨i,full_inj (eq.symm.trans (known_profile i).2.2.2.symm)⟩
theorem known_occupancies {B : Finset G} (best : Canonical B) (known : B∈family univ) :
    20≤qCount B ∧ qCount B≤22 ∧ 11≤hCount B ∧ hCount B≤13 ∧ quarterWord B∈knownLabels := by
  obtain ⟨i,rfl⟩:=(canonical_member best).mp known
  obtain ⟨eq,eh,ew,_⟩:=known_profile i
  rw [eq,eh,ew]
  have ranges : ∀ j : Fin 16, 20 ≤ squareCount j ∧ squareCount j ≤ 22 ∧ 11 ≤ quarticCount j ∧ quarticCount j ≤ 13 := by decide +kernel
  obtain ⟨a,b,c,d⟩:=ranges i
  exact ⟨a,b,c,d,mem_image_of_mem _ (mem_univ i)⟩
theorem full_coverage_iff : (∀ A : Finset G,A.card=31 → Free A → A∈family univ) ↔
    ∀ B : Finset G,B.card=31 → Free B → Canonical B → fullWord B∈knownCodes := by
  constructor
  · intro all31 B sz safe best
    exact (recognized_by_word best).mp (all31 B sz safe)
  · intro codes
    apply normal_iff_complete.mp
    intro B sz safe best _ _ _ _
    exact (recognized_by_word best).mpr (codes B sz safe best)
#print axioms canonical_member
#print axioms recognized_by_word
#print axioms known_occupancies
#print axioms full_coverage_iff
#print axioms exact_numbers
end Erdos142AffineNormal
