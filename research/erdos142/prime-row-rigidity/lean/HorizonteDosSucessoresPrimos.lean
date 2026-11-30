import GanhoIlimitadoNaGrade
import ExtensaoAposAPrimeiraGrade
import DefeitoNoSucessorPrimo

namespace Erdos142ManyCenters
open Finset Filter Erdos142Seven Erdos142EvenGrid Erdos142PrimeSuccessor Erdos142TernaryAssembly
open Erdos142FirstExtension Erdos142FirstHorizon Erdos142MissingResidues
open scoped Topology
set_option maxHeartbeats 2600000

theorem successor_trigger {p j : ℕ} (prime : p.Prime) (pj : j ≤ p) (j1 : 1 ≤ j)
    (gain : p*(p-1)+3 ≤ r (p+1) (p*p+j)) : firstFailure (p+1) ≤ p*p+j := by
  have hp := prime.one_lt
  apply first_le (by omega)
  intro A safe
  by_contra! perfect
  let M := markers p (p-1)
  let B := Icc 1 (j-1)
  have forced := forced_markers (m:=p) (q:=p) hp hp
    (fun d hd dp => (Nat.coprime_of_lt_prime (by omega) dp prime).symm)
    (show p*p ≤ p*p+j by omega) safe perfect
  have fits : M⊆Icc 1 (p*p+j) := by
    intro x hx
    obtain ⟨v,ev,eq⟩ := mem_image.mp hx
    have lim := (mem_Icc.mp ev).2
    have bound := Nat.mul_le_mul_right p (show v+1 ≤ p by omega)
    rw [Nat.succ_mul] at bound
    change 1+v*p=x at eq
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have forcedSites : ∀ x∈M,x∉A := by
    intro x hx
    obtain ⟨v,ev,rfl⟩ := mem_image.mp hx
    obtain ⟨l,u⟩ := mem_Icc.mp ev
    exact forced v l (by omega)
  have rays : ∀ b∈B,b < p ∧ b+1+(p+1-1)*p ≤ p*p+j := by
    intro b hb
    obtain ⟨_,up⟩ := mem_Icc.mp hb
    simp only [Nat.add_sub_cancel]; omega
  have distinct : ∀ b∈B,∀ x∈M,residue p x≠b := by
    intro b hb x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    have lower := (mem_Icc.mp hb).1
    simp [residue]
    omega
  have upper := count_with_forced (show 1 < p+1 by omega) prime.pos safe fits forcedSites rays distinct
  have mc : M.card=p-1 := marker_card _ prime.pos
  have bc : B.card=j-1 := by simp [B]
  have end_ := perfect (p*p+j) le_rfl
  have ar := congrArg (p*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one] at ar
  omega

theorem successor_bounds (R : ℕ) (rr : 4 ≤ R) :
    ∃ P : ℕ,∀ p ≥ P,p.Prime → p^2+2 < firstFailure (p+1) ∧ firstFailure (p+1) ≤ p^2+p/R := by
  obtain ⟨P,win⟩ := any_gain 3 R rr
  refine ⟨max P R,fun p hp prime => ?_⟩
  have pp := prime.one_lt
  have gain := win p (by omega) prime (p+1) (by omega)
  simp only [top,Nat.add_sub_cancel] at gain
  have lo := even_extension (m:=p) (q:=p) pp pp dvd_rfl
    (fun d hd dp => (Nat.coprime_of_lt_prime (by omega) dp prime).symm)
  have one : 1 ≤ p/R := (Nat.le_div_iff_mul_le (show 0 < R by omega)).mpr (by omega)
  exact ⟨by simpa [sq] using lo,by simpa [sq] using successor_trigger prime (Nat.div_le_self _ _) one gain⟩

theorem successor_offset :
    Tendsto (fun p : ℕ => ((firstFailure (p+1)-p^2:ℕ):ℝ)/p)
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let R := max 4 N
  have rr : 4 ≤ R := le_max_left _ _
  have small : 1 < ε*R := by
    have lim := (div_lt_iff₀ pos).mp hN
    have boost := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ R by exact_mod_cast le_max_right 4 N) pos.le
    linarith
  obtain ⟨P,within⟩ := successor_bounds R rr
  apply eventually_inf_principal.mpr
  refine eventually_atTop.mpr ⟨P,fun p hp prime => ?_⟩
  have pr : 0 < (p:ℝ) := by exact_mod_cast prime.pos
  have upper := (within p hp prime).2
  have cut : firstFailure (p+1)-p^2 ≤ p/R := Nat.sub_le_iff_le_add.mpr (by omega)
  have total := (Nat.mul_le_mul_right R cut).trans (Nat.div_mul_le_self _ _)
  have real : ((firstFailure (p+1)-p^2:ℕ):ℝ)*R ≤ p := by exact_mod_cast total
  have scale := mul_lt_mul_of_pos_right small pr
  have rPos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ pr).mpr
  apply lt_of_mul_lt_mul_right _ rPos.le
  nlinarith only [real,scale]

#print axioms successor_trigger
#print axioms successor_offset
end Erdos142ManyCenters
