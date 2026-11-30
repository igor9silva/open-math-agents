import ContagemParalelaDeConjuntos
import MetadeDensaModulo101

/-! Exhaust the local 25-site template. Each listed quadruple comes with
its actual arithmetic order; the Lean proof checks all the field identities. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142ParallelSets Erdos142BitSliced Erdos142Reduction
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def coordinates : List K := [1,16,54,56,88,95,5,80,68,78,36,71,25,97,37,87,79,52,24,81,84,31,92,58,19]
def point (i : ℕ) : K := coordinates.getD i 0
def tally : Counter := (.plus (.plus (.plus (.plus (.site 0) (.plus (.site 1) (.site 2))) (.plus (.site 3) (.plus (.site 4) (.site 5)))) (.plus (.plus (.site 6) (.plus (.site 7) (.site 8))) (.plus (.site 9) (.plus (.site 10) (.site 11))))) (.plus (.plus (.plus (.site 12) (.plus (.site 13) (.site 14))) (.plus (.site 15) (.plus (.site 16) (.site 17)))) (.plus (.plus (.site 18) (.plus (.site 19) (.site 20))) (.plus (.plus (.site 21) (.site 22)) (.plus (.site 23) (.site 24))))))
def edges : List Edge := [
  ⟨0,10,11,6⟩,
  ⟨1,14,23,16⟩,
  ⟨2,9,0,12⟩,
  ⟨2,7,6,21⟩,
  ⟨2,15,24,17⟩,
  ⟨3,8,7,22⟩,
  ⟨3,16,0,18⟩,
  ⟨3,13,14,9⟩,
  ⟨4,14,15,10⟩,
  ⟨5,18,2,20⟩,
  ⟨5,12,3,15⟩,
  ⟨5,10,9,24⟩,
  ⟨7,20,4,22⟩,
  ⟨7,12,11,1⟩,
  ⟨8,15,6,18⟩,
  ⟨8,13,12,2⟩,
  ⟨9,16,7,19⟩,
  ⟨9,19,20,15⟩,
  ⟨9,22,6,24⟩,
  ⟨10,17,8,20⟩,
  ⟨10,23,7,0⟩,
  ⟨10,20,21,16⟩,
  ⟨11,16,15,5⟩,
  ⟨11,24,8,1⟩,
  ⟨12,17,16,6⟩,
  ⟨13,1,10,3⟩,
  ⟨13,18,17,7⟩,
  ⟨14,2,11,4⟩,
  ⟨14,19,18,8⟩,
  ⟨15,22,13,0⟩,
  ⟨15,0,1,21⟩,
  ⟨16,4,13,6⟩,
  ⟨16,1,2,22⟩,
  ⟨17,2,3,23⟩,
  ⟨17,22,21,11⟩,
  ⟨17,5,14,7⟩,
  ⟨18,3,4,24⟩,
  ⟨18,23,22,12⟩,
  ⟨19,4,5,0⟩,
  ⟨19,1,17,4⟩,
  ⟨19,24,23,13⟩,
  ⟨20,5,6,1⟩,
  ⟨20,0,24,14⟩,
  ⟨21,3,19,6⟩,
  ⟨21,9,18,11⟩,
  ⟨22,10,19,12⟩,
  ⟨23,8,9,4⟩,
  ⟨23,11,20,13⟩,
  ⟨23,5,21,8⟩,
  ⟨24,12,21,14⟩]

theorem geometry : (tally.sites.map point).toFinset=quarter ∧ (tally.sites.map point).Nodup ∧
    tally.sites.length=25 ∧ (∀ i∈tally.sites,i<25) ∧ ∀ e∈edges, e.a<25 ∧ e.b<25 ∧ e.c<25 ∧ e.d<25 ∧
      point e.b-point e.a≠0 ∧ point e.c=point e.a+2*(point e.b-point e.a) ∧
      point e.d=point e.a+3*(point e.b-point e.a) := by decide +kernel

theorem selected_count (A : Finset K) : (quarter∩A).card=
    (tally.sites.filter (fun i => decide (point i∈A))).length := by
  have eq : quarter∩A=quarter.filter (fun x => x∈A) := by ext x;simp
  rw [eq,←geometry.1,List.Nodup.card_eq_countP geometry.2.1,List.countP_eq_length_filter,List.filter_map]
  simp [Function.comp_def]

theorem selected_edges (A : Finset K) (safe : Free A) {v : ℕ→Bool} (same : ∀ i<25,v i=decide (point i∈A)) :
    ∀ e∈edges,e.selected v=false := by
  intro e member
  obtain ⟨ha,hb,hc,hd,nz,eqc,eqd⟩:=geometry.2.2.2.2 e member
  apply Bool.eq_false_iff.mpr
  intro selected
  simp only [Edge.selected,same e.a ha,same e.b hb,same e.c hc,same e.d hd,
    Bool.and_eq_true_iff,decide_eq_true_eq] at selected
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=selected
  exact safe _ _ nz ⟨a,by simpa using b,eqc ▸ c,eqd ▸ d⟩

def page (k b p : ℕ) := live k b p 4 edges tally

theorem cap_of_pages {k b : ℕ} (length_ : k+b=25) (pages : ∀ p : Fin (2^b),page k b p.val=0)
    (A : Finset K) (safe : Free A) : (quarter∩A).card≤15 := by
  let v (i : ℕ) := decide (point i∈A)
  obtain ⟨p,hp,j,hj,rep⟩:=realizes_mixed k b v
  rw [length_] at rep
  by_contra! large
  have sz : (tally.sites.filter v).length=(quarter∩A).card := (selected_count A).symm
  have bound := List.length_filter_le v tally.sites
  rw [geometry.2.2.1] at bound
  have bit:=detected edges tally v hj (fun i h => rep _ (geometry.2.2.2.1 i h))
    (selected_edges A safe rep) (guard:=4) (by omega) (by omega)
  change (page k b p).testBit j=true at bit
  rw [pages ⟨p,hp⟩] at bit
  simp at bit

#print axioms cap_of_pages
end Erdos142QuarterAtlas
