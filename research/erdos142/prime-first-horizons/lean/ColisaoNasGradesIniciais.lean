import GradeInicialImpar
import ContagemComClasseRepetida
import PeriodoPrimoConcorrente

namespace Erdos142GridCollision
open Finset Erdos142Seven Erdos142EvenGrid Erdos142MissingResidues Erdos142TernaryAssembly Erdos142PrimePeriod
set_option maxHeartbeats 2300000

def grid (u m q : ℕ) := (Icc 1 (q-1)).image (fun j : ℕ => u+j*m)

private theorem cardinal {u m q : ℕ} (hm : 0 < m) : (grid u m q).card=q-1 := by
  rw [grid,card_image_of_injOn]
  · simp
  intro x _ y _ eq
  change u+x*m=u+y*m at eq
  exact Nat.eq_of_mul_eq_mul_right hm (by omega)

private theorem common_residue {m q j : ℕ} (hm : 0 < m) (hq : 0 < q) (hj : 1≤j) (div : q∣m) :
    residue q (j*m)=q-1 ∧ residue q (1+j*m)=0 := by
  obtain ⟨t,eq⟩ := div
  have u : 0 < t := by
    by_contra! bad
    have z : t=0 := by omega
    simp [z] at eq
    omega
  have main : j*m=j*t*q := by rw [eq]; ring
  have unit := congrArg (·*q) (show j*t-1+1=j*t by have := Nat.mul_pos hj u; omega)
  simp only [Nat.add_mul,Nat.one_mul] at unit
  unfold residue
  constructor
  · rw [show j*m-1=q-1+(j*t-1)*q by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  · rw [show 1+j*m-1=j*t*q by omega,Nat.mul_mod_left]

private theorem full_ray {k q b : ℕ} (hk : 1≤k) (bq : b < q) : b+1+(k-1)*q≤q*k := by
  have e := congrArg (·*q) (show k-1+1=k by omega)
  simp only [Nat.add_mul,Nat.one_mul] at e
  rw [Nat.mul_comm k q] at e
  omega

theorem odd_cost {m q : ℕ} (hq : 3≤q) (qm : q < m) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (A : Set ℕ) (safe : A.IsAPOfLengthFree m)
    (perfect : ∀ n≤q*m,r m n≤count A n) : count A (q*m)+(2*q-2)≤q*m := by
  let M := grid 0 m q
  let B := range (q-1)
  have bound := Nat.mul_le_mul_right m (show q-1≤q by omega)
  have forcedSites := Erdos142OddGrid.forced_multiples (by omega) (by omega) qm.le units bound safe perfect
  have fits : M⊆Icc 1 (q*m) := by
    intro x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    obtain ⟨j1,jq⟩ := mem_Icc.mp ej
    have positive := Nat.mul_pos j1 (show 0 < m by omega)
    exact mem_Icc.mpr ⟨by change 1≤0+j*m; omega,by simpa only [Nat.zero_add] using Nat.mul_le_mul_right m (show j≤q by omega)⟩
  have forbid : ∀ x∈M,x∉A := by
    rintro x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    obtain ⟨j1,jq⟩ := mem_Icc.mp ej
    simpa using forcedSites j j1 (by omega)
  have rays : ∀ b∈B,b < q ∧ b+1+(m-1)*q≤q*m := by
    intro b hb
    have sb := mem_range.mp hb
    exact ⟨by omega,full_ray (by omega) (by omega)⟩
  have dis : ∀ b∈B,∀ x∈M,residue q x≠b := by
    intro b hb x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    have sb := mem_range.mp hb
    have h := (common_residue (by omega) (by omega) (mem_Icc.mp ej).1 div).1
    change residue q (0+j*m)≠b
    rw [Nat.zero_add,h]
    omega
  have cap := count_with_forced (by omega) (by omega) safe fits forbid rays dis
  have sc : M.card=q-1 := cardinal (by omega)
  have bc : B.card=q-1 := card_range _
  omega

theorem even_cost {m q : ℕ} (hq : 3≤q) (qm : q < m) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (A : Set ℕ) (safe : A.IsAPOfLengthFree (m+1:ℕ))
    (perfect : ∀ n≤q*(m+1),r (m+1) n≤count A n) : count A (q*(m+1))+(2*q-2)≤q*(m+1) := by
  let M := grid 1 m q
  let B := Icc 1 (q-1)
  have bound := Nat.mul_le_mul_left q (show m ≤ m+1 by omega)
  have forcedSites := forced_markers (by omega) (by omega) units bound safe perfect
  have fits : M⊆Icc 1 (q*(m+1)) := by
    intro x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    have jq := (mem_Icc.mp ej).2
    have lim := Nat.mul_le_mul_right m (show j+1≤q by omega)
    rw [Nat.succ_mul] at lim
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have forbid : ∀ x∈M,x∉A := by
    rintro x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    obtain ⟨j1,jq⟩ := mem_Icc.mp ej
    exact forcedSites j j1 (by omega)
  have rays : ∀ b∈B,b < q ∧ b+1+(m+1-1)*q≤q*(m+1) := by
    intro b hb
    have sb := (mem_Icc.mp hb).2
    exact ⟨by omega,full_ray (by omega) (by omega)⟩
  have dis : ∀ b∈B,∀ x∈M,residue q x≠b := by
    intro b hb x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    have sb := (mem_Icc.mp hb).1
    have h := (common_residue (by omega) (by omega) (mem_Icc.mp ej).1 div).2
    change residue q (1+j*m)≠b
    omega
  have cap := count_with_forced (show 1 < m+1 by omega) (by omega) safe fits forbid rays dis
  have sc : M.card=q-1 := cardinal (by omega)
  have bc : B.card=q-1 := by simp [B]
  omega

theorem grid_defect {m q k s : ℕ} (hq : 3≤q) (qm : q < m) (div : q∣m)
    (units : ∀ d,0 < d → d < q → d.Coprime m) (mode : k=m ∨ k=m+1)
    (qs : q < s) (sk : s≤k) (prime : s.Prime) (near : q*k < (2*q-2)*s) {A : Set ℕ}
    (safe : A.IsAPOfLengthFree k) : ∃ n≤q*k,count A n < r k n := by
  apply shortage hq (by rcases mode with h|h <;> omega) qs sk prime near _ safe
  rcases mode with rfl|rfl
  · exact odd_cost hq qm div units
  · exact even_cost hq qm div units

#print axioms grid_defect
end Erdos142GridCollision
