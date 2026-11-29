import SomaHarmonicaDasPerdas

/-! Quantitative harmonic mean in translated dyadic intervals, with no free
choice of precision remaining. The initial segment recovers the rate in
Pollard and Codex's 27 November 2026 manuscript. -/
namespace Erdos142MeanLoss
open Finset Filter Real Erdos142NearScale
open scoped Topology BigOperators
set_option maxHeartbeats 2300000

theorem translated_rate {k t : ℕ} (hk : 3≤k) (ht : 2^t<k) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ S M : ℕ, band k S M≤K₀*(1+(Nat.log 2 (S+M+1):ℝ))*
      (1+(M:ℝ)^(1/((t:ℝ)+1))) := by
  obtain ⟨C,A,B,one,pa,pb,all⟩ := finite_band hk ht
  let T := threshold k 1
  let D := 19+(128*k+1)*(T+1)
  let F := C+20*exp 1
  let V := C+F*(1+2*(A+B))
  have cp : 0<C := by linarith
  have fp : 0<F := by dsimp [F]; positivity
  have vp : 0<V := by dsimp [V]; positivity
  have dp : 0<D := by dsimp [D]; omega
  refine ⟨V*D,mul_pos vp (by exact_mod_cast dp),?_⟩
  intro S M
  let l := Nat.log 2 (S+M+1)
  let s := T+l+1
  let h := span k s
  let y := (M:ℝ)^(1/((t:ℝ)+1))
  have yp : 0≤y := by dsimp [y]; positivity
  have small : S+M≤2^s := calc
    _ ≤ 2^(l+1) := (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
  have ready : threshold k 1≤ s := by dsimp [s,T]; omega
  have hs : s≤(T+1)*(1+l) := by dsimp [s]; nlinarith only [Nat.zero_le (T*l)]
  have nh : h+1≤D*(1+l) := calc
    _ = 19+(128*k+1)*s := by dsimp [h,span]; ring
    _ ≤ 19*(1+l)+(128*k+1)*((T+1)*(1+l)) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)
    _ = _ := by dsimp [D]; ring
  have rh : (h:ℝ)+1≤(D:ℝ)*(1+(l:ℝ)) := by exact_mod_cast nh
  have H₀ : 0≤(h:ℝ) := Nat.cast_nonneg _
  have h₁ : 1≤((h:ℝ)+1)*(1+y) := by nlinarith only [H₀,yp,mul_nonneg H₀ yp]
  have h₂ : (h:ℝ)≤((h:ℝ)+1)*(1+y) := by nlinarith only [yp,mul_nonneg H₀ yp]
  have rhs : A+B*y≤(A+B)*(1+y) := by nlinarith only [pb,mul_nonneg pa yp]
  have window : (2*(h:ℝ)+1)*(A+B*y)≤2*(A+B)*(((h:ℝ)+1)*(1+y)) := calc
    _ ≤ (2*((h:ℝ)+1))*((A+B)*(1+y)) := mul_le_mul (by linarith) rhs (by positivity) (by positivity)
    _ = _ := by ring
  have first := all S M s ready small
  change band k S M≤C*(h:ℝ)+F*(1+(2*(h:ℝ)+1)*(A+B*y)) at first
  calc
    _ ≤ V*(((h:ℝ)+1)*(1+y)) := by
      dsimp only [V]
      nlinarith only [first,mul_le_mul_of_nonneg_left h₂ cp.le,
        mul_le_mul_of_nonneg_left (add_le_add h₁ window) fp.le]
    _ ≤ V*(((D:ℝ)*(1+(l:ℝ)))*(1+y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rh (by positivity)) vp.le
    _ = _ := by change _=V*D*(1+(l:ℝ))*(1+y); ring

noncomputable def harmonicLoss (k X : ℕ) := ∑ n∈Icc 1 X,excess k n/(n:ℝ)

theorem initial_rate {k t : ℕ} (hk : 3≤k) (ht : 2^t<k) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ X : ℕ, let J := Nat.log 2 X+1
      harmonicLoss k X≤K₀*(1+(Nat.log 2 (J+1):ℝ))*(1+(J:ℝ)^(1/((t:ℝ)+1))) := by
  obtain ⟨K₀,pos,all⟩ := translated_rate hk ht
  obtain ⟨C,_,nonneg⟩ := bounded_excess hk
  refine ⟨K₀,pos,?_⟩
  intro X J
  have cover : Icc 1 X ⊆ Ico (2^0) (2^(0+J)) := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    exact mem_Ico.mpr ⟨by simpa,by simpa [J] using hi.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) X)⟩
  have unif : harmonicLoss k X ≤ band k 0 J := by
    apply sum_le_sum_of_subset_of_nonneg cover
    intro n hn _
    have np : 0<n := (Nat.two_pow_pos _).trans_le (mem_Ico.mp hn).1
    exact div_nonneg (nonneg np).1 (Nat.cast_nonneg n)
  simpa only [Nat.zero_add] using unif.trans (all 0 J)

#print axioms translated_rate
#print axioms initial_rate
end Erdos142MeanLoss
