import TrocaPorColunasPrimas

namespace Erdos142ColumnSites
open Finset Erdos142PrimeColumnExchange Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 1800000

theorem mapped_exchange {p j : ℕ} (prime : p.Prime) (pj : j+2 ≤ p) (hj : 2 ≤ j)
    {ι : Type*} (D : Finset ι) (col dist : ι → ℕ) (unique : Set.InjOn col (D:Set ι))
    (positions : ∀ i∈D,3 ≤ col i ∧ col i ≤ j ∧ dist i < start p ∧
      (col i:ZMod p) = -(dist i:ZMod p))
    (all : ∀ d,2 ≤ d → d < p → ∃ i∈D,∃ l,l ≤ p-1-j/d ∧ dist i=l*d) :
    firstFailure p ≤ start p+j := by
  classical
  let w := start p
  let assigned (b : ℕ) := ∃ i∈D,col i=b
  let site (b : ℕ) := if b=1 then w+1 else if b=2 then w-(p-2) else
      if e : assigned b then w-dist e.choose else w+b
  have occupied (i : ι) (hi : i∈D) : site (col i)=w-dist i := by
    have lo := (positions i hi).1
    have yes : assigned (col i) := ⟨i,hi,rfl⟩
    have data := yes.choose_spec
    have same : yes.choose=i := unique data.1 hi data.2
    simp only [site,if_neg (show col i≠1 by omega),if_neg (show col i≠2 by omega),dif_pos yes,same]
  have zero : (w:ZMod p)=0 := by simp [w,start]
  have p1 : 1 ≤ p-1 := by omega
  have wp : p ≤ w := by
    dsimp [w,start]
    simpa only [one_mul] using Nat.mul_le_mul_right p p1
  have modEq {x b : ℕ} (bp : b < p) (eq : (x:ZMod p)=(b:ZMod p)) : x%p=b := by
    have ev := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt bp,ZMod.val_natCast] using ev
  have fits (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ j) :
      1 ≤ site b ∧ site b ≤ w+j ∧ site b%p=b := by
    by_cases first : b=1
    · subst b
      simp only [site,if_pos rfl]
      refine ⟨by omega,by omega,modEq (by omega) ?_⟩
      push_cast; rw [zero]; ring
    by_cases second : b=2
    · subst b
      rw [show site 2=w-(p-2) by simp [site]]
      refine ⟨by omega,by omega,modEq (by omega) ?_⟩
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),zero,ZMod.natCast_self]
      norm_num
    by_cases yes : assigned b
    · obtain ⟨i,mem,rfl⟩ := yes
      obtain ⟨_,_,short,res⟩ := positions i mem
      change dist i < w at short
      rw [occupied i mem]
      refine ⟨by omega,by omega,modEq (by omega) ?_⟩
      rw [Nat.cast_sub short.le,zero,res]; ring
    · simp only [site,if_neg first,if_neg second,dif_neg yes]
      refine ⟨by omega,by omega,modEq (by omega) ?_⟩
      push_cast; rw [zero]; ring
  apply improves prime pj hj
  refine ⟨site,fits,by simp [site,w],by simp [site,w],?_⟩
  intro d d1 dp
  obtain ⟨i,hi,l,lim,di⟩ := all d d1 dp
  obtain ⟨cl,cu,dl,_⟩ := positions i hi
  refine ⟨col i,by omega,cu,l,lim,?_⟩
  rw [occupied i hi,←di]
  exact Nat.sub_add_cancel dl.le

#print axioms mapped_exchange
end Erdos142ColumnSites
