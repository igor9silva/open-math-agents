import CadeiaDiagonalMaximal
import EspelhoDaJanela

/-! Both possible orientations of a maximal diagonal chain fit into one
physical row partition. Long affine runs have small descent q. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2300000

theorem orient_chain {p j a b q B : ℕ} {H : Finset ℕ} (p8 : 8 ≤ p) (length_ : q+b=p)
    (bp : 0 < b) (one : 0 < B) (jq : 4*j ≤ p) (qq : 4*q ≤ p)
    (fit : H⊆Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H)
    (budget : H.card ≤ p+j-2) (chain : Chain H a b B) :
    B ≤ p ∧ (b+q*B < a ∨ a+B*p ≤ (p-1)*p+j) := by
  have pp : 0 < p := by omega
  have aa := mem_Icc.mp (fit (by simpa using chain 0 one))
  have base : (p-1)*p+p=p*p := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  by_cases vertical : q=0
  · subst q;simp only [zero_add] at length_;subst b
    have last_ := (mem_Icc.mp (fit (chain (B-1) (by omega)))).2
    have Bp : B ≤ p := by
      by_contra! big;have large := Nat.mul_le_mul_right p (show p ≤ B-1 by omega);omega
    refine ⟨Bp,?_⟩;simp only [zero_mul,add_zero]
    by_cases left_ : p < a
    · exact Or.inl left_
    · right
      obtain ⟨x,bounds,same,kept⟩ := retained_in_column (p:=p) (by omega) (by omega) aa.1 (by omega) hit budget
      have loc := mem_Icc.mp bounds
      have eq := index_in_column pp aa.1 (by omega) loc.1 same
      by_contra! outside
      have short : row p x < B := by
        by_contra! large;have le := Nat.mul_le_mul_right p large;omega
      apply kept
      simpa only [←eq,Nat.add_comm a] using chain _ short
  · have room : p*b ≤ (p-1)*p+j := by
      rw [Nat.mul_comm p b]
      exact (Nat.mul_le_mul_right p (show b ≤ p-1 by omega)).trans (Nat.le_add_right _ _)
    have cap := chain_residue_budget pp bp one room hit chain
    have half : 2*B ≤ p := by omega
    refine ⟨by omega,?_⟩
    by_contra! bounds
    have cost := Nat.mul_le_mul half (show 2*(p+q) ≤ 3*p by omega)
    have large := Nat.mul_le_mul_right p p8
    nlinarith only [cost,large,bounds.1,bounds.2,base,show b ≤ p by omega,Nat.zero_le j]

theorem reverse_charge {p N q b B a : ℕ} {H : Finset ℕ} (length_ : q+b=p)
    (bp : 0 < b) (big : 2^40 ≤ B) (small : B ≤ p) (fit : H⊆Icc 1 N) (hit : hits p N H)
    (room : a+B*p ≤ N) (kept : a+B*b∉H) (chain : Chain H a b B) :
    B ≤ (6+4*rowSurplus p (row p a) (B+1) H)*bits p := by
  let y := a+B*b
  let x := flip N y
  let E := rowSurplus p (row p a) (B+1) H
  have pp : 0 < p := by omega
  have Bp : 0 < B := by omega
  have a1 := (mem_Icc.mp (fit (by simpa using chain 0 Bp))).1
  have dim : B*p=q*B+B*b := by rw [←length_,Nat.mul_add,Nat.mul_comm B q]
  have rem : q*B < x := by dsimp [x,y,flip];omega
  have leftEq : x-q*B=flip N (a+B*p) := by dsimp [x,y,flip];omega
  have rightEq : x+B*b=flip N a := by dsimp [x,y,flip];omega
  have end_ : x+B*b ≤ N := by rw [rightEq];dsimp [flip];omega
  have free : x∉reflected N H := by
    intro inside;obtain ⟨z,hz,e⟩ := mem_image.mp inside
    have zN := (mem_Icc.mp (fit hz)).2
    have yN : y ≤ N := by dsimp only [y];omega
    change flip N z=flip N y at e
    have back := congrArg (flip N) e
    rw [flip_involutive (by omega : z ≤ N+1),flip_involutive (by omega : y ≤ N+1)] at back
    change y∉H at kept
    exact kept (back ▸ hz)
  have anchors_ (k : ℕ) (hk : k∈Icc 1 B) : x+k*b∈reflected N H := by
    obtain ⟨k1,kB⟩ := mem_Icc.mp hk
    have prod := congrArg (·*b) (show B-k+k=B by omega)
    simp only [Nat.add_mul] at prod
    refine mem_image.mpr ⟨a+(B-k)*b,chain _ (by omega),?_⟩
    dsimp [x,y,flip];omega
  have cnt : ((reflected N H)∩Icc (x-q*B) (x+B*b)).card ≤ B+(1+E) := by
    rw [leftEq,rightEq,reverse_interval fit a1 (by omega) room]
    simpa [E,Nat.add_assoc] using occupants H pp a1 (B:=B)
  have fee := free_by_count bp anchors_ cnt
  have geom := theta_cost length_ bp Bp rem end_ free (reflected_hits pp hit)
  have out := length_by_cost bp (by omega : b ≤ p) big small geom
  apply out.trans (Nat.mul_le_mul_right _ _)
  change 2+4*(freeSites x b q B (reflected N H)).card ≤ 6+4*E
  omega

#print axioms orient_chain
#print axioms reverse_charge
end Erdos142Diagonal
