import ContagemParalelaDeConjuntos

/-! All possible three-subsets on six labels, in lexicographic order.
Each obstruction consists of two triples differing by one site and a third
containing both swapped sites. -/
namespace Erdos142TripleSupports
open Finset Erdos142ParallelSets Erdos142BitSliced
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 180000

abbrev Site := Fin 6
def triples : Array (Finset Site) := #[{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}]
def sites (i : ℕ) := triples[i]?.getD ∅
structure Clash where
  a : ℕ
  b : ℕ
  c : ℕ
  x : Site
  y : Site
deriving DecidableEq
def Clash.edge (w : Clash) : Edge := ⟨w.a,w.b,w.c,w.c⟩
def clashes : List Clash := [
  ⟨1,4,0,1,2⟩,
  ⟨1,10,0,0,2⟩,
  ⟨0,1,16,2,3⟩,
  ⟨0,1,17,2,3⟩,
  ⟨2,5,0,1,2⟩,
  ⟨2,11,0,0,2⟩,
  ⟨0,2,16,2,4⟩,
  ⟨0,2,18,2,4⟩,
  ⟨3,6,0,1,2⟩,
  ⟨3,12,0,0,2⟩,
  ⟨0,3,17,2,5⟩,
  ⟨0,3,18,2,5⟩,
  ⟨4,10,0,0,1⟩,
  ⟨0,4,13,1,3⟩,
  ⟨0,4,14,1,3⟩,
  ⟨5,11,0,0,1⟩,
  ⟨0,5,13,1,4⟩,
  ⟨0,5,15,1,4⟩,
  ⟨6,12,0,0,1⟩,
  ⟨0,6,14,1,5⟩,
  ⟨0,6,15,1,5⟩,
  ⟨0,10,7,0,3⟩,
  ⟨0,11,7,0,4⟩,
  ⟨7,13,0,0,1⟩,
  ⟨7,16,0,0,2⟩,
  ⟨0,10,8,0,3⟩,
  ⟨0,12,8,0,5⟩,
  ⟨8,14,0,0,1⟩,
  ⟨8,17,0,0,2⟩,
  ⟨0,11,9,0,4⟩,
  ⟨0,12,9,0,5⟩,
  ⟨9,15,0,0,1⟩,
  ⟨9,18,0,0,2⟩,
  ⟨13,16,0,1,2⟩,
  ⟨14,17,0,1,2⟩,
  ⟨15,18,0,1,2⟩,
  ⟨2,7,1,1,3⟩,
  ⟨2,13,1,0,3⟩,
  ⟨1,2,16,3,4⟩,
  ⟨1,2,19,3,4⟩,
  ⟨3,8,1,1,3⟩,
  ⟨3,14,1,0,3⟩,
  ⟨1,3,17,3,5⟩,
  ⟨1,3,19,3,5⟩,
  ⟨4,10,1,0,1⟩,
  ⟨1,4,11,1,2⟩,
  ⟨1,4,12,1,2⟩,
  ⟨1,10,5,0,2⟩,
  ⟨5,11,1,0,1⟩,
  ⟨1,13,5,0,4⟩,
  ⟨5,16,1,0,3⟩,
  ⟨1,10,6,0,2⟩,
  ⟨6,12,1,0,1⟩,
  ⟨1,14,6,0,5⟩,
  ⟨6,17,1,0,3⟩,
  ⟨1,7,11,1,4⟩,
  ⟨7,13,1,0,1⟩,
  ⟨1,7,15,1,4⟩,
  ⟨1,8,12,1,5⟩,
  ⟨8,14,1,0,1⟩,
  ⟨1,8,15,1,5⟩,
  ⟨1,13,9,0,4⟩,
  ⟨1,14,9,0,5⟩,
  ⟨9,15,1,0,1⟩,
  ⟨9,19,1,0,3⟩,
  ⟨11,16,1,1,3⟩,
  ⟨12,17,1,1,3⟩,
  ⟨15,19,1,1,3⟩,
  ⟨3,9,2,1,4⟩,
  ⟨3,15,2,0,4⟩,
  ⟨2,3,18,4,5⟩,
  ⟨2,3,19,4,5⟩,
  ⟨4,10,2,0,1⟩,
  ⟨2,11,4,0,2⟩,
  ⟨2,13,4,0,3⟩,
  ⟨4,16,2,0,4⟩,
  ⟨2,5,10,1,2⟩,
  ⟨5,11,2,0,1⟩,
  ⟨2,5,12,1,2⟩,
  ⟨2,11,6,0,2⟩,
  ⟨6,12,2,0,1⟩,
  ⟨2,15,6,0,5⟩,
  ⟨6,18,2,0,4⟩,
  ⟨2,7,10,1,3⟩,
  ⟨7,13,2,0,1⟩,
  ⟨2,7,14,1,3⟩,
  ⟨2,13,8,0,3⟩,
  ⟨8,14,2,0,1⟩,
  ⟨2,15,8,0,5⟩,
  ⟨8,19,2,0,4⟩,
  ⟨2,9,12,1,5⟩,
  ⟨2,9,14,1,5⟩,
  ⟨9,15,2,0,1⟩,
  ⟨10,16,2,1,4⟩,
  ⟨12,18,2,1,4⟩,
  ⟨14,19,2,1,4⟩,
  ⟨4,10,3,0,1⟩,
  ⟨3,12,4,0,2⟩,
  ⟨3,14,4,0,3⟩,
  ⟨4,17,3,0,5⟩,
  ⟨5,11,3,0,1⟩,
  ⟨3,12,5,0,2⟩,
  ⟨3,15,5,0,4⟩,
  ⟨5,18,3,0,5⟩,
  ⟨3,6,10,1,2⟩,
  ⟨3,6,11,1,2⟩,
  ⟨6,12,3,0,1⟩,
  ⟨7,13,3,0,1⟩,
  ⟨3,14,7,0,3⟩,
  ⟨3,15,7,0,4⟩,
  ⟨7,19,3,0,5⟩,
  ⟨3,8,10,1,3⟩,
  ⟨3,8,13,1,3⟩,
  ⟨8,14,3,0,1⟩,
  ⟨3,9,11,1,4⟩,
  ⟨3,9,13,1,4⟩,
  ⟨9,15,3,0,1⟩,
  ⟨10,17,3,1,5⟩,
  ⟨11,18,3,1,5⟩,
  ⟨13,19,3,1,5⟩,
  ⟨5,7,4,2,3⟩,
  ⟨4,5,13,3,4⟩,
  ⟨5,16,4,0,3⟩,
  ⟨4,5,19,3,4⟩,
  ⟨6,8,4,2,3⟩,
  ⟨4,6,14,3,5⟩,
  ⟨6,17,4,0,3⟩,
  ⟨4,6,19,3,5⟩,
  ⟨4,7,11,2,4⟩,
  ⟨7,16,4,0,2⟩,
  ⟨4,7,18,2,4⟩,
  ⟨4,8,12,2,5⟩,
  ⟨8,17,4,0,2⟩,
  ⟨4,8,18,2,5⟩,
  ⟨4,16,9,0,4⟩,
  ⟨4,17,9,0,5⟩,
  ⟨9,18,4,0,2⟩,
  ⟨9,19,4,0,3⟩,
  ⟨11,13,4,2,3⟩,
  ⟨12,14,4,2,3⟩,
  ⟨18,19,4,2,3⟩,
  ⟨6,9,5,2,4⟩,
  ⟨5,6,15,4,5⟩,
  ⟨6,18,5,0,4⟩,
  ⟨5,6,19,4,5⟩,
  ⟨5,7,10,2,3⟩,
  ⟨7,16,5,0,2⟩,
  ⟨5,7,17,2,3⟩,
  ⟨5,16,8,0,3⟩,
  ⟨8,17,5,0,2⟩,
  ⟨5,18,8,0,5⟩,
  ⟨8,19,5,0,4⟩,
  ⟨5,9,12,2,5⟩,
  ⟨5,9,17,2,5⟩,
  ⟨9,18,5,0,2⟩,
  ⟨10,13,5,2,4⟩,
  ⟨12,15,5,2,4⟩,
  ⟨17,19,5,2,4⟩,
  ⟨7,16,6,0,2⟩,
  ⟨6,17,7,0,3⟩,
  ⟨6,18,7,0,4⟩,
  ⟨7,19,6,0,5⟩,
  ⟨6,8,10,2,3⟩,
  ⟨6,8,16,2,3⟩,
  ⟨8,17,6,0,2⟩,
  ⟨6,9,11,2,4⟩,
  ⟨6,9,16,2,4⟩,
  ⟨9,18,6,0,2⟩,
  ⟨10,14,6,2,5⟩,
  ⟨11,15,6,2,5⟩,
  ⟨16,19,6,2,5⟩,
  ⟨8,9,7,3,4⟩,
  ⟨7,8,15,4,5⟩,
  ⟨7,8,18,4,5⟩,
  ⟨8,19,7,0,4⟩,
  ⟨7,9,14,3,5⟩,
  ⟨7,9,17,3,5⟩,
  ⟨9,19,7,0,3⟩,
  ⟨10,11,7,3,4⟩,
  ⟨14,15,7,3,4⟩,
  ⟨17,18,7,3,4⟩,
  ⟨8,9,13,3,4⟩,
  ⟨8,9,16,3,4⟩,
  ⟨9,19,8,0,3⟩,
  ⟨10,12,8,3,5⟩,
  ⟨13,15,8,3,5⟩,
  ⟨16,18,8,3,5⟩,
  ⟨11,12,9,4,5⟩,
  ⟨13,14,9,4,5⟩,
  ⟨16,17,9,4,5⟩,
  ⟨11,13,10,2,3⟩,
  ⟨11,16,10,1,3⟩,
  ⟨10,11,19,3,4⟩,
  ⟨12,14,10,2,3⟩,
  ⟨12,17,10,1,3⟩,
  ⟨10,12,19,3,5⟩,
  ⟨13,16,10,1,2⟩,
  ⟨10,13,18,2,4⟩,
  ⟨14,17,10,1,2⟩,
  ⟨10,14,18,2,5⟩,
  ⟨10,16,15,1,4⟩,
  ⟨10,17,15,1,5⟩,
  ⟨15,18,10,1,2⟩,
  ⟨15,19,10,1,3⟩,
  ⟨18,19,10,2,3⟩,
  ⟨12,15,11,2,4⟩,
  ⟨12,18,11,1,4⟩,
  ⟨11,12,19,4,5⟩,
  ⟨13,16,11,1,2⟩,
  ⟨11,13,17,2,3⟩,
  ⟨11,16,14,1,3⟩,
  ⟨14,17,11,1,2⟩,
  ⟨11,18,14,1,5⟩,
  ⟨14,19,11,1,4⟩,
  ⟨11,15,17,2,5⟩,
  ⟨15,18,11,1,2⟩,
  ⟨17,19,11,2,4⟩,
  ⟨13,16,12,1,2⟩,
  ⟨12,17,13,1,3⟩,
  ⟨12,18,13,1,4⟩,
  ⟨13,19,12,1,5⟩,
  ⟨12,14,16,2,3⟩,
  ⟨14,17,12,1,2⟩,
  ⟨12,15,16,2,4⟩,
  ⟨15,18,12,1,2⟩,
  ⟨16,19,12,2,5⟩,
  ⟨14,15,13,3,4⟩,
  ⟨13,14,18,4,5⟩,
  ⟨14,19,13,1,4⟩,
  ⟨13,15,17,3,5⟩,
  ⟨15,19,13,1,3⟩,
  ⟨17,18,13,3,4⟩,
  ⟨14,15,16,3,4⟩,
  ⟨15,19,14,1,3⟩,
  ⟨16,18,14,3,5⟩,
  ⟨16,17,15,4,5⟩,
  ⟨17,18,16,3,4⟩,
  ⟨17,19,16,2,4⟩,
  ⟨18,19,16,2,3⟩,
  ⟨18,19,17,2,3⟩]
def validClash (w : Clash) : Prop :=
  w.a<20 ∧ w.b<20 ∧ w.c<20 ∧ w.x≠w.y ∧ w.x∈sites w.a ∧ w.y∈sites w.b ∧
    w.x∈sites w.c ∧ w.y∈sites w.c ∧ (sites w.a).erase w.x=(sites w.b).erase w.y
instance (w : Clash) : Decidable (validClash w) := by unfold validClash;infer_instance
theorem valid_rows : ∀ w∈clashes,validClash w := by decide +kernel
theorem indexing : ∀ t : Finset Site,t.card=3 → ∃ i∈range 20,sites i=t := by decide +kernel
theorem distinct_indices : ∀ a b : Fin 20,sites a.val=sites b.val → a=b := by decide +kernel
def countTree : Counter := (.plus (.plus (.plus (.plus (.site 0) (.plus (.site 1) (.site 2))) (.plus (.site 3) (.plus (.site 4) (.site 5)))) (.plus (.plus (.site 6) (.plus (.site 7) (.site 8))) (.plus (.plus (.site 9) (.site 10)) (.plus (.site 11) (.site 12))))) (.plus (.plus (.plus (.site 13) (.plus (.site 14) (.site 15))) (.plus (.plus (.site 16) (.site 17)) (.plus (.site 18) (.site 19)))) (.plus (.plus (.site 20) (.plus (.site 20) (.site 20))) (.plus (.plus (.site 20) (.site 20)) (.plus (.site 20) (.site 20))))))
theorem indices : countTree.sites=List.range 20 ++ List.replicate 7 20 := by decide +kernel
def emptyPage (p : ℕ) := live 16 5 p 4 (clashes.map Clash.edge) countTree
private theorem page0 : emptyPage 0=0 := by decide +kernel
private theorem page1 : emptyPage 1=0 := by decide +kernel
private theorem page2 : emptyPage 2=0 := by decide +kernel
private theorem page3 : emptyPage 3=0 := by decide +kernel
private theorem page4 : emptyPage 4=0 := by decide +kernel
private theorem page5 : emptyPage 5=0 := by decide +kernel
private theorem page6 : emptyPage 6=0 := by decide +kernel
private theorem page7 : emptyPage 7=0 := by decide +kernel
private theorem page8 : emptyPage 8=0 := by decide +kernel
private theorem page9 : emptyPage 9=0 := by decide +kernel
private theorem page10 : emptyPage 10=0 := by decide +kernel
private theorem page11 : emptyPage 11=0 := by decide +kernel
private theorem page12 : emptyPage 12=0 := by decide +kernel
private theorem page13 : emptyPage 13=0 := by decide +kernel
private theorem page14 : emptyPage 14=0 := by decide +kernel
private theorem page15 : emptyPage 15=0 := by decide +kernel
private theorem page16 : emptyPage 16=0 := by decide +kernel
private theorem page17 : emptyPage 17=0 := by decide +kernel
private theorem page18 : emptyPage 18=0 := by decide +kernel
private theorem page19 : emptyPage 19=0 := by decide +kernel
private theorem page20 : emptyPage 20=0 := by decide +kernel
private theorem page21 : emptyPage 21=0 := by decide +kernel
private theorem page22 : emptyPage 22=0 := by decide +kernel
private theorem page23 : emptyPage 23=0 := by decide +kernel
private theorem page24 : emptyPage 24=0 := by decide +kernel
private theorem page25 : emptyPage 25=0 := by decide +kernel
private theorem page26 : emptyPage 26=0 := by decide +kernel
private theorem page27 : emptyPage 27=0 := by decide +kernel
private theorem page28 : emptyPage 28=0 := by decide +kernel
private theorem page29 : emptyPage 29=0 := by decide +kernel
private theorem page30 : emptyPage 30=0 := by decide +kernel
private theorem page31 : emptyPage 31=0 := by decide +kernel
theorem pages (p : Fin 32) : emptyPage p.val=0 := by
  obtain ⟨p,h⟩:=p
  change emptyPage p=0
  interval_cases p
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26
  · exact page27
  · exact page28
  · exact page29
  · exact page30
  · exact page31
#print axioms pages
end Erdos142TripleSupports
