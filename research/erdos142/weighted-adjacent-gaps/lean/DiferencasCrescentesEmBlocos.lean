import EscalaTipicaDasDiferencas

/-! A dyadic criterion for a growing consecutive-length gap outside a set
of finite reciprocal weight. The threshold on shell j is gapScale (q j).
The tail estimate is simultaneous in the interval origin and the extra colors. -/
namespace Erdos142GrowingGaps
open Finset Filter Erdos142Seven Erdos142MixedPlateau Erdos142Adjacent
open scoped Topology
set_option maxHeartbeats 2600000

def small (k B a M n : ℕ) : Prop :=
  r (k+1) (B+n)<r k (B+n)+M ∨ w₂ (k+1) (B+n+a)<w₂ k (B+n)+M

noncomputable def reciprocal (k B a : ℕ) (q : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if small k B a (gapScale (q (Nat.log 2 n))) n then 1/(n:ℝ) else 0

noncomputable def envelope (q : ℕ→ℕ) (j : ℕ) : ℝ := 2/(2:ℝ)^(q j)

def ready (k : ℕ) (q : ℕ→ℕ) (j : ℕ) : Prop :=
  9≤q j ∧ 2^(9*q j+3)*(1+r k (k*2^j))≤2^j

theorem reciprocal_nonneg (k B a n : ℕ) (q : ℕ→ℕ) : 0≤reciprocal k B a q n := by
  classical unfold reciprocal
  split_ifs <;> positivity

theorem shell_bound {k j : ℕ} {q : ℕ→ℕ} (hk : 3≤k) (budget : ready k q j) (B a : ℕ) :
    (∑ n∈Ico (2^j) (2^(j+1)),reciprocal k B a q n)≤envelope q j := by
  classical
  let X:=2^j
  let M:=gapScale (q j)
  let E:=gapWindow k M (B+X) X ∪ mixedWindow k a M (B+X) X
  have cap:=typical_gap hk budget.1 budget.2 (B+X) a
  have num : E.card*2^(q j)≤2*X := by
    apply ((Nat.mul_le_mul_right _ (card_union_le ..))).trans
    rw [Nat.add_mul]
    exact (Nat.add_le_add cap.1 cap.2).trans_eq (by change 2^j+2^j=2*2^j;omega)
  have pos : 0<X := Nat.two_pow_pos j
  have inE (i : ℕ) (hi : i∈range X) : i∈E ↔ small k B a M (X+i) := by
    simp only [E,gapWindow,mixedWindow,small,mem_union,mem_filter,hi,true_and,Nat.add_assoc]
  have one (i : ℕ) (hi : i∈range X) :
      reciprocal k B a q (X+i) ≤ if i∈E then 1/(X:ℝ) else 0 := by
    have lt:=mem_range.mp hi
    have g : Nat.log 2 (X+i)=j := Nat.log_eq_of_pow_le_of_lt_pow
      (show 2^j ≤ X+i by change X≤X+i;omega)
      (by rw [pow_succ]; change X+i<X*2;omega)
    unfold reciprocal
    rw [g]
    by_cases yes : i∈E
    · rw [if_pos yes,if_pos ((inE i hi).mp yes)]
      exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast Nat.le_add_right X i)
    · rw [if_neg yes,if_neg (fun h => yes ((inE i hi).mpr h))]
  have entire : (range X).filter (fun i => i∈E)=E := by
    ext i;rw [mem_filter];constructor
    · exact And.right
    · intro h
      exact ⟨(mem_union.mp h).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1),h⟩
  rw [sum_Ico_eq_sum_range,show 2^(j+1)-2^j=X by rw [pow_succ];dsimp [X];omega]
  apply (sum_le_sum one).trans
  rw [←sum_filter,entire,sum_const,nsmul_eq_mul,envelope,mul_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<X) (by positivity)).mpr
  exact_mod_cast num

theorem tail_bound {k J : ℕ} {q : ℕ→ℕ} (hk : 3≤k) (after : ∀ j ≥ J,ready k q j)
    (conv : Summable (envelope q)) (B a N : ℕ) :
    (∑ n∈Ico (2^J) N,reciprocal k B a q n) ≤ ∑' i,envelope q (i+J) := by
  let f:=reciprocal k B a q
  have wholeBand (L : ℕ) : (∑ n∈Ico (2^J) (2^(J+L)), f n) ≤ ∑ i∈range L,envelope q (i+J) := by
    induction L with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,←sum_Ico_consecutive f
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : J≤J+i))
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : J+i≤J+(i+1)))]
      apply add_le_add ih
      simpa only [Nat.add_comm i J,Nat.add_assoc,f] using shell_bound hk (after (J+i) (by omega)) B a
  have major : N≤2^(J+N) := (Nat.lt_two_pow_self.le : N≤2^N).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right major) (fun n _ _ => reciprocal_nonneg k B a n q)).trans
  exact (wholeBand N).trans (((summable_nat_add_iff J).mpr conv).sum_le_tsum _ (fun i _ => by dsimp [envelope];positivity))

theorem summable_and_uniform {k : ℕ} {q : ℕ→ℕ} (hk : 3≤k) (event : ∀ᶠ j in atTop,ready k q j)
    (conv : Summable (envelope q)) :
    (∀ B a : ℕ,Summable (reciprocal k B a q)) ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ J : ℕ in atTop,∀ B a N : ℕ,
        (∑ n∈Ico (2^J) N,reciprocal k B a q n)<ε := by
  obtain ⟨J,after⟩:=eventually_atTop.mp event
  constructor
  · intro B a
    let f:=reciprocal k B a q
    apply (summable_nat_add_iff (f:=f) (2^J)).mp
    apply summable_of_sum_range_le (c:=∑' i,envelope q (i+J)) (fun i => reciprocal_nonneg ..)
    intro n
    have lim:=tail_bound hk after conv B a (2^J+n)
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at lim
    simpa only [Nat.add_comm (2^J),f] using lim
  · intro ε pos
    filter_upwards [eventually_ge_atTop J,(tendsto_sum_nat_add (envelope q)).eventually (gt_mem_nhds pos)] with T jt cheap
    intro B a N
    exact (tail_bound hk (fun j tj => after j (jt.trans tj)) conv B a N).trans_lt cheap

#print axioms shell_bound
#print axioms summable_and_uniform
end Erdos142GrowingGaps
