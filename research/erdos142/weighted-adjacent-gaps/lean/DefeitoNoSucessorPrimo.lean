import TrocaNoSucessorPrimo
import ContagemComClasseRepetida

namespace Erdos142PrimeSuccessor
open Finset Erdos142Seven Erdos142EvenGrid Erdos142MissingResidues Erdos142TernaryAssembly Erdos142PrefixCompactness
set_option maxHeartbeats 1700000

theorem marker_card {m : ℕ} (t : ℕ) (hm : 0 < m) : (markers m t).card=t := by
  rw [markers,card_image_of_injOn]
  · simp
  intro x _ y _ eq
  change 1+x*m=1+y*m at eq
  exact Nat.eq_of_mul_eq_mul_right hm (by omega)

theorem finite_defect {p : ℕ} (prime : p.Prime) (hp : 5≤p) {A : Set ℕ}
    (safe : A.IsAPOfLengthFree (p+1:ℕ)) : ∃ n≤horizon p,count A n < r (p+1) n := by
  by_contra! perfect
  have hH : horizon p=p*p+(p-1) := rfl
  let M := markers p (p-1)
  let B := Icc 1 (p-2)
  have forced := forced_markers (m:=p) (q:=p) (by omega) (by omega)
    (fun d hd dp => (Nat.coprime_of_lt_prime (by omega) dp prime).symm) (by omega : p*p≤horizon p) safe perfect
  have fits : M⊆Icc 1 (horizon p) := by
    intro x hx
    obtain ⟨j,ej,eq⟩ := mem_image.mp hx
    have lim := (mem_Icc.mp ej).2
    have bound := Nat.mul_le_mul_right p (show j+1≤p by omega)
    rw [Nat.succ_mul] at bound
    change 1+j*p=x at eq
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have forcedSites : ∀ x∈M,x∉A := by
    intro x hx
    obtain ⟨j,ej,rfl⟩ := mem_image.mp hx
    exact forced j (mem_Icc.mp ej).1 (by have := (mem_Icc.mp ej).2; omega)
  have rays : ∀ b∈B,b < p ∧ b+1+(p+1-1)*p≤horizon p := by
    intro b hb
    obtain ⟨_,lim⟩ := mem_Icc.mp hb
    simp only [Nat.add_sub_cancel]
    omega
  have distinct : ∀ b∈B,∀ x∈M,residue p x≠b := by
    intro b hb x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have lower := (mem_Icc.mp hb).1
    simp [residue]
    omega
  have upper := count_with_forced (show 1 < p+1 by omega) (by omega) safe fits forcedSites rays distinct
  have sc : M.card=p-1 := marker_card _ (by omega)
  have bc : B.card=p-2 := by simp [B]
  have comp := competitor_bound prime hp
  have ex := perfect (horizon p) le_rfl
  omega

theorem factor_bound {k H : ℕ} (hk : 3≤k) (hH : 0 < H)
    (defect : ∀ A : Set ℕ,A.IsAPOfLengthFree k → ∃ n≤H,count A n < r k n) :
    1+1/(H:ℝ)≤bestFactor k := by
  obtain ⟨A,_,free,bound⟩ := (best_is_attained hk).1
  obtain ⟨n,hn,miss⟩ := defect A free
  have gap : (count A n:ℝ)+1≤r k n := by exact_mod_cast (show count A n+1≤r k n by omega)
  have room : (count A n:ℝ)≤H := by
    exact_mod_cast (free_count_le free n).trans ((Erdos142ScaleLoss.interval_cap k n).trans hn)
  have nz := sub_nonneg.mpr (best_range hk).1
  have mult : (1:ℝ)≤(bestFactor k-1)*count A n := by nlinarith only [gap,bound n]
  have ratio := (div_le_iff₀ (by exact_mod_cast hH : (0:ℝ)<H)).mpr (mult.trans (mul_le_mul_of_nonneg_left room nz))
  linarith only [ratio]

theorem successor_gap {p : ℕ} (prime : p.Prime) (hp : 5≤p) :
    1+1/((horizon p:ℕ):ℝ)≤bestFactor (p+1) :=
  factor_bound (by omega) (by unfold horizon; positivity) (fun _ h => finite_defect prime hp h)

#print axioms finite_defect
#print axioms successor_gap
end Erdos142PrimeSuccessor
