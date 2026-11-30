import FronteiraDaDiagonalComposta

/-! Propagate a diagonal chain to the ends and use the three disjoint
long progressions of step p to contradict the available hole budget. -/
namespace Erdos142Composite
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2700000

private theorem chain_ends {p A N a B : ℕ} {H : Finset ℕ} (prime : p.Prime) (p5 : 5 ≤ p)
    (target : N=p*(p+1)+3) (Ap : 0 < A) (half : 2*A ≤ p) (AB : A ≤ B)
    (fit : H⊆Icc 1 N) (hit : hits (p+2) N H) (budget : H.card ≤ p+1)
    (chain : Chain H a p B) (leftFree : a-p∉H) (rightFree : a+B*p∉H)
    (noCover : ¬StepCover p A 3) : a ≤ 2*p ∧ N < a+B*p+p := by
  subst N
  let N:=p*(p+1)+3
  have aa : 1 ≤ a := (mem_Icc.mp (fit (by simpa using chain 0 (by omega)))).1
  have small : A < p := by omega
  have prior (i : ℕ) (i1 : 1 ≤ i) : (i-1)*p+p=i*p := by
    rw [←Nat.succ_mul,show (i-1).succ=i by omega]
  constructor
  · by_contra! large
    have ap : p ≤ a := by omega
    have s : ∀ i∈Icc 1 A,a-p+i*p∈H := by
      intro i hi;obtain ⟨i1,iA⟩:=mem_Icc.mp hi
      have e:=prior i i1
      rw [show a-p+i*p=a+(i-1)*p by omega]
      exact chain _ (by omega)
    have right_ := (mem_Icc.mp (fit (s A (mem_Icc.mpr ⟨Ap,le_rfl⟩)))).2
    exact noCover (diagonal_front prime (by omega) small (by omega) right_ leftFree hit budget s)
  · by_contra! near
    let y:=a+B*p
    let x:=Erdos142Diagonal.flip N y
    have yroom : y+p ≤ N := near
    have left_ : 2*A < x := by dsimp only [x,Erdos142Diagonal.flip];omega
    have mem (i : ℕ) (iA : i ≤ A) (i1 : 1 ≤ i) :
        x+i*p=Erdos142Diagonal.flip N (a+(B-i)*p) := by
      have mul:=congrArg (·*p) (Nat.sub_add_cancel (show i ≤ B by omega))
      simp only [Nat.add_mul] at mul
      dsimp only [x,y,Erdos142Diagonal.flip];omega
    have s : ∀ i∈Icc 1 A,x+i*p∈reflected N H := by
      intro i hi;obtain ⟨i1,iA⟩:=mem_Icc.mp hi
      rw [mem i iA i1]
      exact mem_image_of_mem _ (chain _ (by omega))
    have right_ : x+A*p ≤ N := by
      rw [mem A le_rfl Ap];unfold Erdos142Diagonal.flip;omega
    have out : x∉reflected N H := by
      intro h;obtain ⟨v,hv,e⟩:=mem_image.mp h
      change Erdos142Diagonal.flip N v=Erdos142Diagonal.flip N y at e
      have vhi:=(mem_Icc.mp (fit hv)).2
      have back:=congrArg (Erdos142Diagonal.flip N) e
      rw [flip_involutive (by omega : v ≤ N+1),flip_involutive (by omega : y ≤ N+1)] at back
      have memy : y∈H := by rw [←back];exact hv
      exact rightFree memy
    exact noCover (diagonal_front prime (by omega) small left_ right_ out
      (reflected_hits (by omega) hit) (card_image_le.trans budget) s)

theorem no_diagonal_chain {p A N : ℕ} {H : Finset ℕ} (prime : p.Prime) (p5 : 5 ≤ p)
    (target : N=p*(p+1)+3) (Ap : 0 < A) (half : 2*A ≤ p)
    (fit : H⊆Icc 1 N) (hit : hits (p+2) N H) (budget : H.card ≤ p+1)
    (seed : ∃ z,Chain H z p A) (noCover : ¬StepCover p A 3) : False := by
  classical
  obtain ⟨z,hz⟩:=seed
  obtain ⟨a,B,m,start,extent,ap,chain,leftFree,rightFree⟩:=extend_chain fit prime.pos Ap hz
  obtain ⟨small,far⟩:=chain_ends prime p5 target Ap half (by omega) fit hit budget chain leftFree rightFree noCover
  let S:=(range B).image (fun i => a+i*p)
  have sub : S⊆H := by intro y hy;obtain ⟨i,hi,rfl⟩:=mem_image.mp hy;exact chain _ (mem_range.mp hi)
  have sizeS : S.card=B := by
    rw [show S=(range B).image (fun i => a+i*p) from rfl,card_image_of_injOn,card_range]
    exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_right prime.pos (Nat.add_left_cancel e)
  have residue (y : ℕ) (hy : y∈S) : y%p=a%p := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy;simp
  let T:=(Icc 1 3).erase (a%p)
  have image_ : T⊆(H\S).image (fun y=>y%p) := by
    intro c hc
    obtain ⟨ne,box⟩:=mem_erase.mp hc
    obtain ⟨c1,c3⟩:=mem_Icc.mp box
    have ok : valid (p+2) N (c,p) := by
      change 1 ≤ c ∧ 0 < p ∧ c+(p+2-1)*p ≤ N
      rw [target,show p+2-1=p+1 by omega,mul_comm p (p+1)]
      exact ⟨c1,prime.pos,by omega⟩
    obtain ⟨i,ik,member⟩:=hit _ ok
    let y:=c+i*p
    change y∈H at member
    have yc : y%p=c := by dsimp only [y];simp [Nat.mod_eq_of_lt (show c<p by omega)]
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨member,fun impossible=>ne (yc.symm.trans (residue y impossible))⟩,yc⟩
  have other : T.card ≤ (H\S).card := (card_le_card image_).trans card_image_le
  have sum_:=card_sdiff_add_card_eq_card sub
  rw [sizeS] at sum_
  have nval : N=p*p+p+3 := by rw [target];ring
  by_cases yes : a%p∈Icc 1 3
  · have t2 : T.card=2 := by simp [T,card_erase_of_mem yes]
    obtain ⟨lo,hi⟩:=mem_Icc.mp yes
    have smallA : a ≤ p+3 := by
      have two : a/p ≤ 2 := (Nat.div_le_div_right small).trans_eq (Nat.mul_div_left 2 prime.pos)
      have decomp:=Nat.mod_add_div a p
      interval_cases (a/p) <;> simp_all only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] <;> omega
    have len : p ≤ B := by
      by_contra! less
      have pay:=Nat.mul_le_mul_right p (show B+1 ≤ p by omega)
      rw [Nat.succ_mul] at pay;omega
    omega
  · have t3 : T.card=3 := by simp [T,erase_eq_of_notMem yes]
    have len : p-1 ≤ B := by
      by_contra! less
      have pay:=Nat.mul_le_mul_right p (show B+2 ≤ p by omega)
      rw [Nat.add_mul,Nat.two_mul] at pay;omega
    omega

#print axioms no_diagonal_chain
end Erdos142Composite
