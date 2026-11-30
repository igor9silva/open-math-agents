import PalavrasDasDezesseisClasses
namespace OitoMarcasNaClasse05
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits
open Erdos142SquareExamples Erdos142QuarterAtlas Erdos142AffineNormal Erdos142DefiningSets
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev target := representative 5
def mandatory := decoded 0x4028000001000
def eightClues : List G := [12,37,39,41,50,59,66,70]
private def rest := target \ mandatory
private def examples : List Witness := [
  ⟨0x4042c59c6c02a616e004d1,7,82,23⟩,
  ⟨0x4042c59c6c022616e014d1,9,82,23⟩,
  ⟨0x42c59c6c00a716e014d1,4,1,0⟩,
  ⟨0x42c59c6802a716e014d1,3,1,0⟩,
  ⟨0x14402102288e4038a00ed170b,0,23,94⟩,
  ⟨0x141304480082e16e01c701b82,0,29,20⟩,
  ⟨0x8800809510d48e87001a3b52,0,30,4⟩,
  ⟨0x20e84c949580606800e331420,0,31,60⟩,
  ⟨0x12648489204884a29a04005663,0,49,62⟩,
  ⟨0x2240922424c9c66a002059452,0,52,90⟩,
  ⟨0x18d900170e81c4128044945011,0,76,12⟩,
  ⟨0x4241040232c2c0b864a4c3448,0,98,64⟩,
  ⟨0x101c134004ac1442b608821c58,1,27,36⟩,
  ⟨0x150000034c8d4d138c8212b280,1,60,40⟩,
  ⟨0x10000404d4013472a09b9053a2,2,18,7⟩,
  ⟨0x1008000165406d0e8806e074e8,2,92,22⟩,
  ⟨0x10400044b500b472801330b1a3,3,8,46⟩,
  ⟨0x20000e2e5846c82a716401490,4,19,37⟩,
  ⟨0x100a2b03b4100d0a8a02207198,5,68,100⟩,
  ⟨0xeca00589c1604228e14101340,6,31,45⟩,
  ⟨0x181d88412e0a2442800c221c91,6,88,91⟩,
  ⟨0x4062c1946c02a616e014d1,10,82,23⟩,
  ⟨0x8b40e24c0452d039a91450,11,21,38⟩,
  ⟨0x2e12192a1198c02a010145c0a,11,46,73⟩,
  ⟨0x50a00116d1a3416c264801809,12,31,39⟩,
  ⟨0x200081b82cad453808149d011,12,43,19⟩,
  ⟨0x31a180204b40d22a4022034cd,12,45,21⟩,
  ⟨0x14481150011c0d4a84760090e8,13,39,26⟩,
  ⟨0x208865a08e2473840a0e1019,13,72,50⟩,
  ⟨0x12401c118e18045a8846c07402,13,91,59⟩,
  ⟨0x18042300039945c2b612801819,14,57,48⟩,
  ⟨0x3830114e408b44b9214401403,14,94,96⟩,
  ⟨0x20000820b882e438a81845c9d,14,97,50⟩,
  ⟨0x102104a0ce8470a848760d440,15,9,54⟩]
private def covers : List ℕ := [0x14402102288e4038a00ed170b,0x141304480082e16e01c701b82,0x8800809510d48e87001a3b52,0x20e84c949580606800e331420,0x12648489204884a29a04005663,0x2240922424c9c66a002059452,0x18d900170e81c4128044945011,0x4241040232c2c0b864a4c3448,0x101c134004ac1442b608821c58,0x150000034c8d4d138c8212b280,0x10000404d4013472a09b9053a2,0x1008000165406d0e8806e074e8,0x10400044b500b472801330b1a3,0x20000e2e5846c82a716401490,0x100a2b03b4100d0a8a02207198,0xeca00589c1604228e14101340,0x181d88412e0a2442800c221c91,0x4062c1946c02a616e014d1,0x8b40e24c0452d039a91450,0x2e12192a1198c02a010145c0a,0x50a00116d1a3416c264801809,0x200081b82cad453808149d011,0x31a180204b40d22a4022034cd,0x14481150011c0d4a84760090e8,0x208865a08e2473840a0e1019,0x12401c118e18045a8846c07402,0x18042300039945c2b612801819,0x3830114e408b44b9214401403,0x20000820b882e438a81845c9d,0x102104a0ce8470a848760d440]
private theorem real : ∀ e∈examples,e.slope≠0 ∧ moved (representative e.index) e.slope e.shift=decoded e.word ∧ decoded e.word≠target := by decide +kernel
private theorem recorded : ∀ w∈covers,∃ e∈examples,e.word=w := by decide +kernel
private theorem keeps : ∀ w∈covers,mandatory⊆decoded w := by decide +kernel
private theorem dropped : ∀ x∈mandatory,∃ e∈examples,target.erase x⊆decoded e.word := by decide +kernel
private theorem pairs : ∀ x∈rest,∀ y∈rest,pairCover covers x y &&& fullWord rest=fullWord rest := by
  rw [show fullWord rest=0x42c59c68002616e004d1 by decide +kernel]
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
private theorem slope0 : ∀ u : G,u≠0 → allMarks (repWord 0) u eightClues=if (0:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope1 : ∀ u : G,u≠0 → allMarks (repWord 1) u eightClues=if (1:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope2 : ∀ u : G,u≠0 → allMarks (repWord 2) u eightClues=if (2:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope3 : ∀ u : G,u≠0 → allMarks (repWord 3) u eightClues=if (3:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope4 : ∀ u : G,u≠0 → allMarks (repWord 4) u eightClues=if (4:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope5 : ∀ u : G,u≠0 → allMarks (repWord 5) u eightClues=if (5:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope6 : ∀ u : G,u≠0 → allMarks (repWord 6) u eightClues=if (6:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope7 : ∀ u : G,u≠0 → allMarks (repWord 7) u eightClues=if (7:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope8 : ∀ u : G,u≠0 → allMarks (repWord 8) u eightClues=if (8:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope9 : ∀ u : G,u≠0 → allMarks (repWord 9) u eightClues=if (9:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope10 : ∀ u : G,u≠0 → allMarks (repWord 10) u eightClues=if (10:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope11 : ∀ u : G,u≠0 → allMarks (repWord 11) u eightClues=if (11:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope12 : ∀ u : G,u≠0 → allMarks (repWord 12) u eightClues=if (12:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope13 : ∀ u : G,u≠0 → allMarks (repWord 13) u eightClues=if (13:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope14 : ∀ u : G,u≠0 → allMarks (repWord 14) u eightClues=if (14:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem slope15 : ∀ u : G,u≠0 → allMarks (repWord 15) u eightClues=if (15:Fin 16)=5 ∧ u=1 then 1 else 0 := by decide +kernel
private theorem allSlopes : ∀ (j : Fin 16) (u : G),u≠0 → allMarks (repWord j) u eightClues=if j=5 ∧ u=1 then 1 else 0 := by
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
end OitoMarcasNaClasse05
