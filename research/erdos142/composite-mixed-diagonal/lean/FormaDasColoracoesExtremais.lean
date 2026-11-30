import ResiduoInteriorDaColoracao
import SementeExtremalDeQuarentaTres

/-! A long maximal line at the last colorable length has one of the two
boundary residues. Its p consecutive interior points leave a single
singleton color free in the opposite boundary column. -/
namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Composite
set_option maxHeartbeats 3800000

theorem no_interior_line {p c : ℕ} {H : Finset ℕ} (prime : p.Prime) (hp : 19≤p)
    (low : 3≤c) (high : c≤p) (fit : H⊆Icc 1 (p*(p+1)+2))
    (hit : hits (p+2) (p*(p+1)+2) H) (budget : H.card≤p+1) (chain : Chain H (c+p) p (p-1))
    (left_ : c∉H) (right_ : c+p*p∉H) : False := by
  by_cases large : p+3≤2*c
  · exact no_large_offset prime hp low high large left_ hit budget chain
  let N:=p*(p+1)+2
  let t:=p+3-c
  have nval : N=p*p+p+2 := by dsimp [N];ring
  have balance : t+c=p+3 := by dsimp only [t];omega
  have reverseChain : Chain (reflected N H) (t+p) p (p-1) := by
    intro i hi
    have bound : i≤p-2 := by omega
    have h:=chain (p-2-i) (by omega)
    apply mem_image.mpr
    refine ⟨_,h,?_⟩
    have total:=congrArg (·*p) (Nat.sub_add_cancel bound)
    have end_:=congrArg (·*p) (Nat.sub_add_cancel (show 2≤p by omega))
    simp only [Nat.add_mul,Nat.two_mul] at total end_
    dsimp only [Erdos142Diagonal.flip];omega
  have free : t∉reflected N H := by
    intro h;obtain ⟨v,hv,eq⟩:=mem_image.mp h
    have bound:=(mem_Icc.mp (fit hv)).2
    change v≤N at bound
    have reverseEq:=congrArg (Erdos142Diagonal.flip N) eq
    rw [flip_involutive (by omega : v≤N+1)] at reverseEq
    have match_ : Erdos142Diagonal.flip N t=c+p*p := by unfold Erdos142Diagonal.flip;omega
    rw [match_] at reverseEq
    exact right_ (reverseEq ▸ hv)
  exact no_large_offset prime hp (by omega) (by omega) (by omega) free
    (reflected_hits (by omega) hit) (card_image_le.trans budget) reverseChain

def pattern (p c j : ℕ) := insert (3-c+j*p) (lineSites (c+p) p p)

theorem shape_of_long_chain {p : ℕ} {H : Finset ℕ} (prime : p.Prime) (hp : 19≤p)
    (fit : H⊆Icc 1 (p*(p+1)+2)) (hit : hits (p+2) (p*(p+1)+2) H) (budget : H.card≤p+1)
    {a B : ℕ} (small : a≤2*p) (far : p*(p+1)+2 < a+B*p+p)
    (chain : Chain H a p B) (leftFree : a-p∉H) (rightFree : a+B*p∉H) :
    ∃ c∈Icc 1 2,∃ j,j<p+2 ∧ H=pattern p c j := by
  classical
  let S:=lineSites a p B
  have sub : S⊆H := line_sub chain
  have size : S.card=B := line_card prime.pos
  have total:=card_sdiff_add_card_eq_card sub
  rw [size] at total
  have residue (y : ℕ) (hy : y∈S) : y%p=a%p := by obtain ⟨i,_,rfl⟩:=mem_image.mp hy;simp
  have vert (c : ℕ) (bounds : c∈Icc 1 2) : ∃ i,i<p+2 ∧ c+i*p∈H := by
    have box:=mem_Icc.mp bounds
    have v : valid (p+2) (p*(p+1)+2) (c,p) := by
      change 1≤c ∧ 0<p ∧ c+(p+2-1)*p≤p*(p+1)+2
      rw [show p+2-1=p+1 by omega,mul_comm p (p+1)];omega
    exact hit (c,p) v
  let T:=(Icc 1 2).erase (a%p)
  have image_ : T⊆(H\S).image (fun y=>y%p) := by
    intro c hc
    obtain ⟨ne,bounds⟩:=mem_erase.mp hc
    obtain ⟨i,_,mem⟩:=vert c bounds
    have val : (c+i*p)%p=c := by simpa using Nat.mod_eq_of_lt (show c<p by have := mem_Icc.mp bounds;omega)
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem,fun inside => ne (val.symm.trans (residue _ inside))⟩,val⟩
  have other := (card_le_card image_).trans card_image_le
  have nval : p*(p+1)+2=p*p+p+2 := by ring
  by_cases yes : a%p∈Icc 1 2
  · have tval : T.card=1 := by simp [T,card_erase_of_mem yes]
    let c:=a%p
    obtain ⟨cl,cu⟩:=mem_Icc.mp yes
    have splitA : a=c ∨ a=c+p := by
      dsimp only [c]
      by_cases first : a<p
      · exact Or.inl (Nat.mod_eq_of_lt first).symm
      have top : a<2*p := by
        by_contra! beyond
        have eq : a=2*p := by omega
        simp [eq] at cl
      have reduction : a%p=a-p := by
        rw [Nat.mod_eq_sub_mod (by omega : p≤a),Nat.mod_eq_of_lt (by omega : a-p<p)]
      exact Or.inr (by omega)
    have bigB : p≤B := by
      by_contra! less
      have pay:=Nat.mul_le_mul_right p (show B+1≤p by omega)
      rw [Nat.succ_mul] at pay
      dsimp only [c] at splitA;omega
    have len : B=p := by omega
    rw [len] at far
    have start : a=c+p := by dsimp only [c] at splitA ⊢;omega
    have outside : 3-c∈Icc 1 2 := mem_Icc.mpr (by dsimp only [c];omega)
    obtain ⟨j,jp,mem⟩:=vert _ outside
    have yc : (3-c+j*p)%p=3-c := by simpa using Nat.mod_eq_of_lt (by dsimp only [c];omega : 3-c<p)
    have new_ : 3-c+j*p∉S := by
      intro h;have e:=(residue _ h).symm.trans yc
      dsimp only [c] at e;omega
    have incl : insert (3-c+j*p) S⊆H := insert_subset mem sub
    have same:=eq_of_subset_of_card_le incl (show H.card≤(insert (3-c+j*p) S).card by
      rw [card_insert_of_notMem new_,size,len];exact budget)
    refine ⟨c,yes,j,jp,?_⟩
    unfold pattern
    have eqS : S=lineSites (c+p) p p := by dsimp only [S];rw [←start,len]
    rw [←eqS];exact same.symm
  · have tval : T.card=2 := by simp [T,erase_eq_of_notMem yes]
    have len : B=p-1 := by
      have lowB : p-1≤B := by
        by_contra! less
        have pay:=Nat.mul_le_mul_right p (show B+2≤p by omega)
        rw [Nat.add_mul,Nat.two_mul] at pay;omega
      omega
    rw [len] at far
    let c:=a-p
    have pb:=congrArg (·*p) (Nat.sub_add_cancel (show 1≤p by omega))
    simp only [Nat.add_mul,Nat.one_mul] at pb
    have cl : 3≤c := by dsimp only [c];omega
    have cu : c≤p := by dsimp only [c];omega
    have start : a=c+p := by dsimp only [c];omega
    have pred : c+p*p=a+(p-1)*p := by omega
    have ln : Chain H (c+p) p (p-1) := by rw [←start,←len];exact chain
    exact False.elim (no_interior_line prime hp cl cu fit hit budget ln
       leftFree (by rw [pred,←len];exact rightFree))

theorem only_patterns {p : ℕ} {H : Finset ℕ} (prime : p.Prime) (hp : 41≤p)
    (comp : ¬(p+2).Prime) (fit : H⊆Icc 1 (p*(p+1)+2)) (hit : hits (p+2) (p*(p+1)+2) H)
    (budget : H.card≤p+1) : ∃ c∈Icc 1 2,∃ j,j<p+2 ∧ H=pattern p c j := by
  have eq:=congrArg (·*(p+2)) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  simp only [Nat.add_mul,Nat.one_mul] at eq
  have room : (p-1)*(p+2)+1 ≤ p*(p+1)+2 := by nlinarith only [eq]
  obtain ⟨a,B,_,sm,far,line,lf,rf⟩:=long_from_41 prime hp comp room fit hit budget
  exact shape_of_long_chain prime (by omega) fit hit budget sm far line lf rf

#print axioms no_interior_line
#print axioms only_patterns
end Erdos142CompositeExtremal
