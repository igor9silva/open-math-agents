import PalavrasDasDezesseisClasses
namespace OitoMarcasNaClasse07
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits
open Erdos142SquareExamples Erdos142QuarterAtlas Erdos142AffineNormal Erdos142DefiningSets
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev target := representative 7
def mandatory := decoded 0x2000000800000008004
def eightClues : List G := [0,2,15,21,30,40,47,73]
private def rest := target \ mandatory
private def examples : List Witness := [
  ⟨0x8a6a0368c5016629c343,5,85,65⟩,
  ⟨0x826a0768c50166294347,8,1,0⟩,
  ⟨0x8a6a036845016629c347,9,1,0⟩,
  ⟨0x806a0768c5016629c347,2,63,47⟩,
  ⟨0x135002d4e882560dcb0e,0,1,1⟩,
  ⟨0x26a005a9d104ac1b961c,0,1,2⟩,
  ⟨0x220b3120ac0a08008530d8e0d,0,19,65⟩,
  ⟨0x220870620382680095868856c,0,27,5⟩,
  ⟨0x400483728168c0807628e146,0,54,19⟩,
  ⟨0x12e00028e804dc09845c2801d,1,58,89⟩,
  ⟨0xe108282206b4c8604609a9204,1,69,73⟩,
  ⟨0x82002022a09d2a51054d8a1c4,1,99,56⟩,
  ⟨0x25029289000cb0b12199a02d,2,8,73⟩,
  ⟨0x10806128a00c8e6076a48c206,6,69,73⟩,
  ⟨0x10100282188b10800e760dc94c,6,97,34⟩,
  ⟨0x8a6a0368e5012621c347,10,1,0⟩,
  ⟨0x4004d13870209c948402681c6,11,18,30⟩,
  ⟨0x401c237013a080024629c347,11,74,84⟩,
  ⟨0x282303b388151cc05b885,12,29,79⟩,
  ⟨0x1188022c60340e403a2c8821d,12,91,29⟩,
  ⟨0x1020b82390020d12d2049c0dc,13,4,29⟩,
  ⟨0xb812020002238508ed0b82c7,13,70,91⟩,
  ⟨0x504806c8a002c7054e28dc04,15,86,61⟩]
private def covers : List ℕ := [0x135002d4e882560dcb0e,0x26a005a9d104ac1b961c,0x220b3120ac0a08008530d8e0d,0x220870620382680095868856c,0x400483728168c0807628e146,0x12e00028e804dc09845c2801d,0xe108282206b4c8604609a9204,0x82002022a09d2a51054d8a1c4,0x25029289000cb0b12199a02d,0x10806128a00c8e6076a48c206,0x10100282188b10800e760dc94c,0x8a6a0368e5012621c347,0x4004d13870209c948402681c6,0x401c237013a080024629c347,0x282303b388151cc05b885,0x1188022c60340e403a2c8821d,0x1020b82390020d12d2049c0dc,0xb812020002238508ed0b82c7,0x504806c8a002c7054e28dc04]
private theorem real : ∀ e∈examples,e.slope≠0 ∧ moved (representative e.index) e.slope e.shift=decoded e.word ∧ decoded e.word≠target := by decide +kernel
private theorem recorded : ∀ w∈covers,∃ e∈examples,e.word=w := by decide +kernel
private theorem keeps : ∀ w∈covers,mandatory⊆decoded w := by decide +kernel
private theorem dropped : ∀ x∈mandatory,∃ e∈examples,target.erase x⊆decoded e.word := by decide +kernel
private theorem pairs : ∀ x∈rest,∀ y∈rest,pairCover covers x y &&& fullWord rest=fullWord rest := by
  rw [show fullWord rest=0x806a0368450166294343 by decide +kernel]
  decide +kernel
theorem seven (K : Finset G) (sub : K⊆target) (small : K.card≤7) : Alternate (family univ) target K := by
  refine seven_leave_an_alternative (M:=mandatory) (by decide +kernel) (by decide +kernel) ?_ ?_ sub small
  · intro x hx
    obtain ⟨e,he,inc⟩:=dropped x hx
    obtain ⟨nz,eq,ne⟩:=real e he
    exact ⟨decoded e.word,witness_member nz eq,ne,inc⟩
  · intro x hx y hy z hz
    obtain ⟨w,hw,ax,ay,az⟩:=triple_cover pairs hx hy hz
    obtain ⟨e,he,rfl⟩:=recorded w hw
    obtain ⟨nz,eq,ne⟩:=real e he
    exact ⟨decoded e.word,witness_member nz eq,ne,keeps _ hw,ax,ay,az⟩
theorem seven_always_ambiguous (K : Finset G) (sub : K⊆target) (small : K.card≤7) :
    ∃ A : Finset G,A≠target ∧ K⊆A ∧ A.card=31 ∧ Free A := by
  obtain ⟨A,member,ne,contains⟩:=seven K sub small
  obtain ⟨j,_,u,v,nz,rfl⟩:=mem_family.mp member
  obtain ⟨sz,safe⟩:=preserves (Erdos142Classes.free j) (u,v) nz
  exact ⟨_,ne,contains,sz.trans (size j),safe⟩
theorem eight_sites : eightClues.toFinset.card=8 ∧ eightClues.toFinset⊆target := by decide +kernel
private theorem slope0 : ∀ u : G,u≠0 → allMarks (repWord 0) u eightClues=if (0:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope1 : ∀ u : G,u≠0 → allMarks (repWord 1) u eightClues=if (1:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope2 : ∀ u : G,u≠0 → allMarks (repWord 2) u eightClues=if (2:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope3 : ∀ u : G,u≠0 → allMarks (repWord 3) u eightClues=if (3:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope4 : ∀ u : G,u≠0 → allMarks (repWord 4) u eightClues=if (4:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope5 : ∀ u : G,u≠0 → allMarks (repWord 5) u eightClues=if (5:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope6 : ∀ u : G,u≠0 → allMarks (repWord 6) u eightClues=if (6:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope7 : ∀ u : G,u≠0 → allMarks (repWord 7) u eightClues=if (7:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope8 : ∀ u : G,u≠0 → allMarks (repWord 8) u eightClues=if (8:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope9 : ∀ u : G,u≠0 → allMarks (repWord 9) u eightClues=if (9:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope10 : ∀ u : G,u≠0 → allMarks (repWord 10) u eightClues=if (10:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope11 : ∀ u : G,u≠0 → allMarks (repWord 11) u eightClues=if (11:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope12 : ∀ u : G,u≠0 → allMarks (repWord 12) u eightClues=if (12:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope13 : ∀ u : G,u≠0 → allMarks (repWord 13) u eightClues=if (13:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope14 : ∀ u : G,u≠0 → allMarks (repWord 14) u eightClues=if (14:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope15 : ∀ u : G,u≠0 → allMarks (repWord 15) u eightClues=if (15:Fin 16)=7 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem allSlopes : ∀ (j : Fin 16) (u : G),u≠0 → allMarks (repWord j) u eightClues=if j=7 ∧ u=1 then 1 else 0 := by
  intro j
  fin_cases j
  · exact slope0
  · exact slope1
  · exact slope2
  · exact slope3
  · exact slope4
  · exact slope5
  · exact slope6
  · exact slope7
  · exact slope8
  · exact slope9
  · exact slope10
  · exact slope11
  · exact slope12
  · exact slope13
  · exact slope14
  · exact slope15
theorem eight_determine_among_known (A : Finset G) (known : A∈family univ) (contains : eightClues.toFinset⊆A) : A=target :=
  eight_distinguish_inside_family rep_decode allSlopes known contains
theorem minimum_in_family (K : Finset G) (sub : K⊆target)
    (determines : ∀ A∈family univ,K⊆A → A=target) : 8≤K.card := by
  by_contra! small
  obtain ⟨A,ha,ne,inc⟩:=seven K sub (by omega)
  exact ne (determines A ha inc)
#print axioms seven_always_ambiguous
#print axioms eight_determine_among_known
#print axioms minimum_in_family
end OitoMarcasNaClasse07
