import JanelaDeUmBlocoAfim
import ParticaoDeBlocosComExcesso
import RigidezDoPlatoPrimo

/-! Finite form of 555tery's global diagonal transfer. Uniform clean blocks
replace maximal-run bookkeeping. All charges refer to the original rows. -/
namespace Erdos142Diagonal
open Finset Erdos142RowCover Erdos142PrimeRigidity Erdos142MissingSites Erdos142Newton Erdos142Seven
set_option maxHeartbeats 2600000

theorem affine_block_transfer {p j T : ℕ} {H : Finset ℕ} (p8 : 8 ≤ p) (jq : 4*j ≤ p)
    (big : 2^40 ≤ T) (long : 12*bits p ≤ T) (fit : H⊆Icc 1 ((p-1)*p+j))
    (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2)
    (rigid : ∀ u col,u+T ≤ p-1 → SingletonRun p u T H col →
      ∀ i,i < T → (col i:ℤ)=col 0+(i:ℤ)*((col 1:ℤ)-col 0)) :
    p-1 ≤ j*T+27*bits p*(j-1) := by
  let e (r : ℕ) := (rowHoles p r H).card-1
  have pp : 0 < p := by omega
  have full : (p-1)*p ≤ (p-1)*p+j := Nat.le_add_right _ _
  have total := total_surplus pp full hit
  have measure : (∑ r∈range p,e r)=rowSurplus p 0 p H := by simp [rowSurplus,e]
  have cheap : (∑ r∈range p,e r) ≤ j-1 := by omega
  have loc (i : ℕ) (hi : i < (p-1)/T) (empty_ : (∑ r∈rows (i*T,T),e r)=0) :
      ∃ w : Interval,0 < w.2 ∧ rows w⊆range p ∧ rows (i*T,T)⊆rows w ∧ w.2 ≤ 9*bits p*∑ r∈rows w,e r := by
    let u:=i*T
    have pre := Nat.mul_le_mul_right T (show i+1 ≤ (p-1)/T by omega)
    rw [Nat.succ_mul] at pre
    have ub : u+T ≤ p-1 := pre.trans (Nat.div_mul_le_self ..)
    have room := (Nat.mul_le_mul_right p ub).trans full
    have ones (k : ℕ) (hk : k < T) : (rowHoles p (u+k) H).card=1 := by
      have rk : u+k∈rows (i*T,T) := mem_Ico.mpr ⟨Nat.le_add_right _ _,by dsimp only [u];omega⟩
      have zero := single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) rk
      have ok := window_minimum (v:=u+k) (k:=1) pp hit ((Nat.mul_le_mul_right p (show u+k+1 ≤ u+T by omega)).trans room)
      change 1 ≤ (rowHoles p (u+k) H).card at ok
      dsimp only [e] at zero;change _ ≤ ∑ r∈rows (i*T,T),e r at zero
      omega
    obtain ⟨col,run⟩ := singleton_run_choice ones
    obtain ⟨v,B,tB,out,vu,inc,fee⟩ := affine_window p8 jq big fit hit budget room run (rigid u col ub run)
    let E := rowSurplus p v (B+1) H
    have f : B ≤ 6*bits p+4*(bits p*E) := by
      change B ≤ (6+4*E)*bits p at fee
      convert fee using 1 <;> ring
    have logpos : 0 < bits p := Nat.zero_lt_succ _
    have Epos : 0 < E := by by_contra! le;simp only [show E=0 by omega,mul_zero,add_zero] at f;omega
    have one := Nat.mul_pos logpos Epos
    refine ⟨(v,B+1),by omega,?_,?_,?_⟩
    · intro r hr;exact mem_range.mpr ((mem_Ico.mp hr).2.trans_le (show v+(B+1) ≤ p by omega))
    · intro r hr;obtain ⟨a,b⟩ := mem_Ico.mp hr
      change u ≤ r at a
      change r < u+T at b
      exact mem_Ico.mpr ⟨vu.trans a,b.trans_le (by omega)⟩
    · change B+1 ≤ 9*bits p*∑ r∈rows (v,B+1),e r
      rw [show (∑ r∈rows (v,B+1),e r)=E from (surplus_in_rows ..).symm,Nat.mul_assoc]
      omega
  have result := block_transfer e (by omega : 0 < T) (by omega : p-1 ≤ p) loc
  have a := Nat.mul_le_mul_right T (show (∑ r∈range p,e r)+1 ≤ j by omega)
  have b := Nat.mul_le_mul_left (27*bits p) cheap
  change p-1 ≤ _+(3*(9*bits p))*(∑ r∈range p,e r) at result
  rw [show 3*(9*bits p)=27*bits p by ring] at result
  omega

theorem plateau_by_testing_primes {p j T : ℕ} (prime : p.Prime) (p8 : 8 ≤ p) (jq : 4*j ≤ p)
    (big : 2^40 ≤ T) (long : 12*bits p ≤ T)
    (test : ∀ m,1 < m → m < T → m < degreeLimit p → 2^m*p < testingProduct m T)
    (threshold : j*T+27*bits p*(j-1) < p-1) : r p (p*(p-1)+j)=(p-1)^2 := by
  apply plateau_of_no_transversal prime
  intro H fit hit budget
  apply threshold.not_ge (affine_block_transfer p8 jq big long fit hit budget ?_)
  intro u col ub run i hi
  have room := (Nat.mul_le_mul_right p ub).trans (Nat.le_add_right ((p-1)*p) j)
  exact affine_by_primes prime.pos room hit run test hi

#print axioms affine_block_transfer
#print axioms plateau_by_testing_primes
end Erdos142Diagonal
