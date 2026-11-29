import ModuloDeContinuidade

/-! At scale Q=6 the factor one in a putative exact modulus fails.
The Roth numbers at 6,12,14 are classical finite data (OEIS A003002).
The 12-point upper estimate tests the 792 seven-element subsets directly
in the kernel. The associated relative-increment obstruction is derived here. -/
namespace Erdos142Modulus
open Finset Real ProgressionProduct
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private def triple (S : Finset ℕ) : Prop := ∃ a∈S, ∃ b∈S, a<b ∧ 2*b-a∈S
private instance decTriple (S : Finset ℕ) : Decidable (triple S) := by unfold triple; infer_instance

private theorem finite_bound : ∀ S ∈ (Icc 1 12 : Finset ℕ).powersetCard 7, triple S := by
  decide +kernel

private theorem no_triple {S : Finset ℕ} (h : (S:Set ℕ).IsAPOfLengthFree 3) : ¬triple S := by
  rintro ⟨a,ha,b,hb,low,hc⟩
  apply no_positive_step (by decide : 1<3) h ⟨a,b-a,by omega,?_⟩
  intro i hi
  interval_cases i
  · simpa using ha
  · simpa [show a+(b-a)=b by omega] using hb
  · simpa only [Finset.mem_coe,show a+2*(b-a)=2*b-a by omega] using hc

private theorem lower_of_test {S : Finset ℕ} {n : ℕ} (sub : S⊆Icc 1 n) (safe : ¬triple S) :
    S.card≤r 3 n := by
  apply witness_lower (by decide : 2≤3) sub
  rintro ⟨a,d,hd,all⟩
  have f := all 0 (by decide)
  have g := all 1 (by decide)
  have last := all 2 (by decide)
  simp only [zero_mul,add_zero,one_mul] at f g
  exact safe ⟨a,f,a+d,g,by omega,by simpa only [show 2*(a+d)-a=a+2*d by omega] using last⟩

theorem twelve : r 3 12=6 := by
  let S : Finset ℕ := {1,2,4,5,10,11}
  have lower := lower_of_test (S:=S) (n:=12) (by decide) (by decide)
  have ss : S.card=6 := by decide
  rw [ss] at lower
  apply le_antisymm _ lower
  by_contra! more
  obtain ⟨A,sub,free,sz⟩ := extremizer (k:=3) (by decide) 12
  obtain ⟨B,bs,bc⟩ := exists_subset_card_eq (s:=A) (show 7≤A.card by omega)
  have tri := finite_bound B (mem_powersetCard.mpr ⟨bs.trans sub,bc⟩)
  apply no_triple (S:=A) free
  obtain ⟨a,ha,b,hb,ab,hc⟩ := tri
  exact ⟨a,bs ha,b,bs hb,ab,bs hc⟩

theorem strict_example : (4:ℝ)/3 ≤ (r 3 6:ℝ)*modulus 3 6 := by
  let B : Finset ℕ := {1,2,4,5,10,11,13,14}
  let C : Finset ℕ := {1,2,4,5}
  have hb := lower_of_test (S:=B) (n:=14) (by decide) (by decide)
  have hc := lower_of_test (S:=C) (n:=6) (by decide) (by decide)
  have bsize : B.card=8 := by decide
  have csize : C.card=4 := by decide
  rw [bsize] at hb
  rw [csize] at hc
  have attained : jump 3 12 2∈increments 3 6 := ⟨12,2,by decide,by decide,rfl⟩
  have bd : BddAbove (increments 3 6) := by
    refine ⟨1/(r 3 (halfUp 6):ℝ),?_⟩
    rintro x ⟨n,h,hp,fit,rfl⟩
    exact upper (by decide) (by decide) hp fit
  have hit := le_csSup bd attained
  have delta : 2 ≤ r 3 (12+2)-r 3 12 := by change 2≤r 3 14-r 3 12; rw [twelve]; omega
  have d : (2:ℝ)≤((r 3 (12+2)-r 3 12:ℕ):ℝ) := by exact_mod_cast delta
  have s : (1:ℝ)/3≤jump 3 12 2 := by
    change _≤((r 3 (12+2)-r 3 12:ℕ):ℝ)/(r 3 12:ℝ)
    conv_rhs => rhs; rw [twelve]
    norm_num
    linarith only [d]
  have pos : (1:ℝ)/3≤ modulus 3 6 := s.trans hit
  have wt := mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (4:ℝ)≤r 3 6)
    (le_trans (by norm_num : (0:ℝ)≤1/3) pos)
  linarith only [pos,wt]

#print axioms twelve
#print axioms strict_example
end Erdos142Modulus
