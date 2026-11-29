import NovoModuloDoPrefixo
import PrimosQueDetectamOCurvamento
import DiferencasDePassoGrande

/-! An integer-valued Newton polynomial on all nonnegative indices.
It preserves congruences whenever its coefficients have the standard lcm
divisibility. Every prime strictly above its index bound admits an
ordinary finite-field polynomial of the same or lower degree. -/
namespace Erdos142Continuation
open Finset Function Polynomial Erdos142Newton
open scoped fwdDiff
set_option maxHeartbeats 2600000

def form (A : ℕ → ℤ) (m x : ℕ) : ℤ := ∑ i∈range (m+1),(x.choose i:ℤ)*A i

theorem form_coeff (A : ℕ → ℤ) (m k : ℕ) :
    Erdos142Newton.coeff (form A m) k=if k ≤ m then A k else 0 := by
  have fn : form A m=∑ i∈range (m+1),A i • (fun x : ℕ => (x.choose i:ℤ)) := by
    funext x;simp [form,Finset.sum_apply,zsmul_eq_mul,mul_comm]
  rw [Erdos142Newton.coeff,fn,fwdDiff_iter_finsetSum,Finset.sum_apply]
  have factor (i : ℕ) :
      ((fwdDiff 1)^[k] (A i • (fun x : ℕ => (x.choose i:ℤ)))) 0=if k=i then A i else 0 := by
    rw [fwdDiff_iter_const_smul (1:ℕ) (A i) (fun x : ℕ => (x.choose i:ℤ)) k,
      Pi.smul_apply,fwdDiff_iter_choose_zero]
    split <;> simp
  simp_rw [factor]
  simp [mem_range_succ_iff]

theorem form_congruent {A : ℕ → ℤ} {m d x y : ℕ}
    (divis : ∀ i,i ≤ m → (Nat.lcmUpto i:ℤ)∣A i) (same : x ≡ y [MOD d]) :
    (form A m x:ZMod d)=(form A m y:ZMod d) := by
  have rule {u v : ℕ} (le : u ≤ v) (agree : u ≡ v [MOD d]) :
      (form A m u:ZMod d)=(form A m v:ZMod d) := by
    by_cases equal_ : u=v
    · rw [equal_]
    let s:=v-u
    have dp : 0 < s := by dsimp only [s];omega
    have add : u+s=v := by dsimp only [s];omega
    have ds := (Nat.modEq_iff_dvd' le).mp agree
    have dd : (d:ℤ)∣(s:ℤ) := by exact_mod_cast ds
    have whole : (d:ℤ)∣form A m v-form A m u := by
      unfold form;rw [←sum_sub_distrib];apply Finset.dvd_sum
      intro i hi
      obtain ⟨z,az⟩ := divis i (mem_range_succ_iff.mp hi)
      have loc := binom_period u s i dp
      rw [add] at loc
      have scaled := dvd_mul_of_dvd_left (dd.trans loc) z
      convert scaled using 1 <;> rw [az] <;> ring
    have residue := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr whole
    push_cast at residue;exact (sub_eq_zero.mp residue).symm
  rcases le_total x y with le|le
  · exact rule le same
  · exact (rule le same.symm).symm

theorem form_model {ell m : ℕ} [Fact ell.Prime] (A : ℕ → ℤ) (high : m < ell) :
    ∃ P : (ZMod ell)[X],P.natDegree ≤ m ∧ ∀ i : ℕ,P.eval (i:ZMod ell)=(form A m i:ZMod ell) := by
  let P := ∑ t∈range (m+1),Erdos142Newton.term (ell:=ell) A t
  refine ⟨P,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le;intro t ht
    exact (natDegree_C_mul_le ..).trans ((descPochhammer_natDegree (ZMod ell) t).le.trans (mem_range_succ_iff.mp ht))
  · intro i;dsimp only [P];rw [eval_finsetSum,form]
    push_cast
    exact sum_congr rfl (fun t ht => eval_term A ((mem_range_succ_iff.mp ht).trans_lt high) i)

theorem vanishing_difference (A : ℕ → ℤ) (m x : ℕ) :
    ((fwdDiff 1)^[m+1] (form A m)) x=0 := by
  have eq := constant_top (f:=form A m) (m:=m+1) (L:=x+m+2)
    (fun k hk _ => by rw [form_coeff,if_neg (by omega)]) x (by omega)
  simpa [form_coeff] using eq

#print axioms form_congruent
#print axioms form_model
#print axioms vanishing_difference
end Erdos142Continuation
