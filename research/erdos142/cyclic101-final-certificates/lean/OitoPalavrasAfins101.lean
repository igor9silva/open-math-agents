import FechoDasTrezePalavrasCanonicas

/-! Eight quartic patterns recognize the sixteen affine classes using existing
kernel results. A six-pattern criterion requires just one more concrete root. -/
namespace Erdos142SixPatterns
open Finset Erdos142Reduction Erdos142Classes Erdos142AffineNormal
open Erdos142QuarterAtlas Erdos142ClassOrbits Erdos142DenseHalves
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Hits (words : Finset ℕ) (A : Finset G) : Prop :=
  ∃ B∈orbitOf A,18≤qCount B ∧ quarterWord B∈words

def six : Finset ℕ := {191315,1279737,1481521,1553171,2238971,2845283}
private def sixMap (i : Fin 16) := ([(67,1),(67,1),(20,86),(35,34),(35,34),(31,37),(91,40),(42,31),(42,31),(17,43),(17,43),(60,1),(59,84),(54,100),(87,87),(87,87)] : List (G×G)).getD i.val (0,0)
private theorem sixWitness : ∀i : Fin 16,
    let m:=sixMap i
    m.1≠0 ∧ 18≤qCount (moved (representative i) m.1 m.2) ∧
      quarterWord (moved (representative i) m.1 m.2)∈six := by decide +kernel

def eight : Finset ℕ := {187211,191315,449291,1279737,1373383,1481521,1553171,2238971}
private def eightMap (i : Fin 16) := ([(67,1),(67,1),(35,15),(36,25),(62,56),(36,25),(91,40),(23,45),(34,68),(23,45),(68,87),(60,1),(59,84),(54,100),(87,87),(87,87)] : List (G×G)).getD i.val (0,0)
private theorem eightWitness : ∀i : Fin 16,
    let m:=eightMap i
    m.1≠0 ∧ 18≤qCount (moved (representative i) m.1 m.2) ∧
      quarterWord (moved (representative i) m.1 m.2)∈eight := by decide +kernel


private theorem family_hits {W : Finset ℕ} (param : Fin 16 → G×G)
    (data : ∀i : Fin 16, let m:=param i
      m.1≠0 ∧ 18≤qCount (moved (representative i) m.1 m.2) ∧
        quarterWord (moved (representative i) m.1 m.2)∈W)
    {A : Finset G} (known : A∈family univ) : Hits W A := by
  obtain ⟨i,_,u,v,nz,eq⟩:=mem_family.mp known
  have orbit : A∈orbitOf (representative i) := in_orbit.mpr ⟨u,v,nz,eq⟩
  obtain ⟨nn,hi,inW⟩:=data i
  refine ⟨moved (representative i) (param i).1 (param i).2,?_,hi,inW⟩
  rw [orbit_eq orbit]
  exact in_orbit.mpr ⟨_,_,nn,rfl⟩

private theorem recognize {W : Finset ℕ}
    (close : ∀B : Finset G,Free B → 31≤B.card → 18≤qCount B → quarterWord B∈W → B∈family univ)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) (hit : Hits W A) : A∈family univ := by
  obtain ⟨B,hb,q,w⟩:=hit
  obtain ⟨u,v,nz,eq⟩:=in_orbit.mp hb
  have size : B.card=A.card := eq ▸ moved_size A u v nz
  have good : Free B := eq ▸ moved_free safe u v nz
  exact transport_family (close B good (by omega) q w) (orbit_symm hb)

theorem eight_iff {A : Finset G} (safe : Free A) (large : 31≤A.card) :
    Hits eight A ↔ A∈family univ := by
  refine ⟨recognize ?_ safe large,family_hits eightMap eightWitness⟩
  intro B free big _ hit
  have sub : eight⊆knownLabels := by decide +kernel
  exact FechoDasTrezePalavrasCanonicas.all_completions free big (sub hit)

theorem six_if_one_root (last : ∀B : Finset G,Free B → 31≤B.card →
    18≤qCount B → quarterWord B=2845283 → B∈family univ)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) : Hits six A ↔ A∈family univ := by
  refine ⟨recognize ?_ safe large,family_hits sixMap sixWitness⟩
  intro B free big quota hit
  by_cases eq : quarterWord B=2845283
  · exact last B free big quota eq
  · have sub : six.erase 2845283⊆knownLabels := by decide +kernel
    exact FechoDasTrezePalavrasCanonicas.all_completions free big (sub (mem_erase.mpr ⟨eq,hit⟩))

#print axioms eight_iff
#print axioms six_if_one_root
end Erdos142SixPatterns
