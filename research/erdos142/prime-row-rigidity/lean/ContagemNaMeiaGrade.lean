import AlternativaParaUmaFaixa
import TransferenciaDasJanelasDiagonais

/-! Restrict the blocks being covered to the first half of the grid.
Every nonlinear block then has room for forward continuation. Both
affine and nonaffine witnesses pay from the same physical rows. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142RowCover
set_option maxHeartbeats 2600000

theorem charged_window {p j u T : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (big : 2^192 ≤ p) (jq : 4*j ≤ p) (large : 2^40 ≤ T) (long : 66*bits p ≤ T)
    (fit : H⊆Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2)
    (inside : u+T ≤ (p-1)/2) (run : SingletonRun p u T H col) :
    ∃ v s,0 < s ∧ v+s ≤ p ∧ v ≤ u ∧ u+T ≤ v+s ∧ s ≤ 65*bits p*rowSurplus p v s H := by
  have full : (p-1)*p ≤ (p-1)*p+j := Nat.le_add_right _ _
  have room := (Nat.mul_le_mul_right p (show u+(p-1)/2 ≤ p-1 by omega)).trans full
  have small : (p-1)*p+j ≤ p^2 := by
    calc
      _ ≤ (p-1)*p+p := by omega
      _ = _ := by rw [←Nat.succ_mul,show (p-1).succ=p by omega,pow_two]
  rcases local_alternative big fit small hit run large long (by omega) room with flat|charged
  · have start_ := (Nat.mul_le_mul_right p (show u+T ≤ p-1 by omega)).trans full
    obtain ⟨v,B,tB,end_,vu,has,fee⟩ := affine_window (by omega : 8 ≤ p) jq large fit hit budget start_ run flat
    let E:=rowSurplus p v (B+1) H
    have pay : B ≤ 6*bits p+4*(bits p*E) := by
      change B ≤ (6+4*E)*bits p at fee
      convert fee using 1 <;> ring
    have ep : 0 < E := by by_contra! zero;simp [show E=0 by omega] at pay;omega
    have single : bits p ≤ bits p*E := Nat.le_mul_of_pos_right _ ep
    have positive : 0 < bits p*E := Nat.mul_pos (Nat.zero_lt_succ _) ep
    exact ⟨v,B+1,by omega,by omega,vu,has,by change B+1 ≤ 65*bits p*E;rw [Nat.mul_assoc];omega⟩
  · obtain ⟨s,ts,sk,cost⟩ := charged
    exact ⟨u,s,by omega,by omega,le_rfl,by omega,cost⟩

theorem half_grid_transfer {p j T : ℕ} {H : Finset ℕ}
    (big : 2^192 ≤ p) (jq : 4*j ≤ p) (large : 2^40 ≤ T) (long : 66*bits p ≤ T)
    (fit : H⊆Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2) :
    (p-1)/2 ≤ j*T+195*bits p*(j-1) := by
  let e (r : ℕ) := (rowHoles p r H).card-1
  have pp : 0 < p := by omega
  have full : (p-1)*p ≤ (p-1)*p+j := Nat.le_add_right _ _
  have total := total_surplus pp full hit
  have measure : (∑ r∈range p,e r)=rowSurplus p 0 p H := by simp [e,rowSurplus]
  have cheap : (∑ r∈range p,e r) ≤ j-1 := by omega
  have loc (i : ℕ) (hi : i < ((p-1)/2)/T) (clear_ : (∑ r∈rows (i*T,T),e r)=0) :
      ∃ w : Interval,0 < w.2 ∧ rows w⊆range p ∧ rows (i*T,T)⊆rows w ∧
          w.2 ≤ 65*bits p*∑ r∈rows w,e r := by
    let u:=i*T
    have reach := Nat.mul_le_mul_right T (show i+1 ≤ ((p-1)/2)/T by omega)
    rw [Nat.succ_mul] at reach
    have ub : u+T ≤ (p-1)/2 := reach.trans (Nat.div_mul_le_self ..)
    have room := (Nat.mul_le_mul_right p (show u+T ≤ p-1 by omega)).trans full
    have one (k : ℕ) (hk : k < T) : (rowHoles p (u+k) H).card=1 := by
      have rk : u+k∈rows (i*T,T) := mem_Ico.mpr ⟨Nat.le_add_right _ _,by dsimp only [u];omega⟩
      have cost := single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) rk
      have min_ := window_minimum (v:=u+k) (k:=1) pp hit ((Nat.mul_le_mul_right p (show u+k+1 ≤ u+T by omega)).trans room)
      change 1 ≤ (rowHoles p (u+k) H).card at min_
      change (rowHoles p (u+k) H).card-1 ≤ ∑ r∈rows (i*T,T),e r at cost
      omega
    obtain ⟨col,run⟩ := singleton_run_choice one
    obtain ⟨v,s,sp,endpoint,vu,has,cost⟩ := charged_window big jq large long fit hit budget ub run
    refine ⟨(v,s),sp,?_,?_,?_⟩
    · intro r hr;exact mem_range.mpr ((mem_Ico.mp hr).2.trans_le endpoint)
    · intro r hr;obtain ⟨a,b⟩ := mem_Ico.mp hr
      exact mem_Ico.mpr ⟨vu.trans a,b.trans_le has⟩
    · exact (surplus_in_rows p v s H) ▸ cost
  have result := block_transfer e (by omega : 0 < T) (by omega : (p-1)/2 ≤ p) loc
  have a := Nat.mul_le_mul_right T (show (∑ r∈range p,e r)+1 ≤ j by omega)
  have b := Nat.mul_le_mul_left (195*bits p) cheap
  change (p-1)/2 ≤ _+(3*(65*bits p))*(∑ r∈range p,e r) at result
  rw [show 3*(65*bits p)=195*bits p by ring] at result
  omega

#print axioms half_grid_transfer
end Erdos142Continuation
