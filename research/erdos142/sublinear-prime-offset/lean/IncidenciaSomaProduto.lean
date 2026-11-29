import Mathlib

/-! The empty-incidence specialization of Vinh's finite-field point-line
bound. Double count pairs of lines through a point and use the variance. -/
namespace Erdos142SumProductIncidence
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev K (p : ℕ) := ZMod p

private def value (l : K p × K p) (x : K p) := l.1*x-l.2
private noncomputable def mark (l z : K p × K p) : ℝ := if z.2=value l z.1 then 1 else 0

private theorem mass (l : K p × K p) : ∑ z,mark l z=(p:ℝ) := by
  classical
  rw [Fintype.sum_prod_type]
  simp [mark,ZMod.card]

private theorem pair_mass (l r : K p × K p) :
    ∑ z,mark l z*mark r z ≤ (if l=r then (p:ℝ) else 0)+1 := by
  classical
  rw [Fintype.sum_prod_type]
  have inside (x : K p) : ∑ y : K p, mark l (x,y)*mark r (x,y) =
      if value l x=value r x then (1:ℝ) else 0 := by
    simp [mark]
    split_ifs <;> grind
  simp_rw [inside]
  by_cases eq : l=r
  · subst r; simp [ZMod.card]
  rw [if_neg eq,zero_add]
  let S := (univ : Finset (K p)).filter fun x => value l x=value r x
  have lim : S.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    change l.1*a-l.2=r.1*a-r.2 at ea
    change l.1*b-l.2=r.1*b-r.2 at eb
    by_contra ne
    have z : (l.1-r.1)*(a-b)=0 := by linear_combination ea-eb
    have same := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne))
    apply eq
    apply Prod.ext same
    rw [same] at ea
    exact sub_right_injective ea
  have sum_ind : (∑ x : K p, if value l x=value r x then (1:ℝ) else 0)=S.card := by
    simp [S]
  rw [sum_ind]
  exact_mod_cast lim

theorem empty_incidence (P L : Finset (K p × K p))
    (missing : ∀ z∈P,∀ l∈L,z.2≠value l z.1) : P.card*L.card ≤ p^3 := by
  classical
  let n : ℝ := L.card
  let q : ℝ := p
  let f (z : K p × K p) := ∑ l∈L,mark l z
  have sum_f : ∑ z,f z = q*n := by
    dsimp only [f]; rw [sum_comm]; simp [mass,n,q,mul_comm]
  have expand (z : K p × K p) : (f z)^2 = ∑ l∈L, ∑ r∈L, mark l z*mark r z := by
    simp only [f,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
  have second : ∑ z,(f z)^2 ≤ q*n+n^2 := by
    simp_rw [expand]
    rw [sum_comm]
    calc
      _ = ∑ l∈L,∑ r∈L,∑ z,mark l z*mark r z := by
        apply sum_congr rfl; intro l _; rw [sum_comm]
      _ ≤ ∑ l∈L,∑ r∈L,((if l=r then (p:ℝ) else 0)+1) := by
        gcongr with l hl r hr; apply pair_mass
      _ = q*n+n^2 := by
        simp [sum_add_distrib,n,q,pow_two,mul_comm,Finset.sum_ite_eq]
  have vary : ∑ z : K p × K p,(q*f z-n)^2 ≤ q^3*n := by
    have ex (z : K p × K p) : (q*f z-n)^2=q^2*(f z)^2-2*q*n*f z+n^2 := by ring
    simp_rw [ex]
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_prod,ZMod.card,Nat.cast_mul,sum_f]
    have cut := mul_le_mul_of_nonneg_left second (sq_nonneg q)
    change q^2*_ - 2*q*n*(q*n) + q*q*n^2 ≤ q^3*n
    nlinarith only [cut]
  have none (z : K p × K p) (hz : z∈P) : f z=0 := by
    unfold f; exact sum_eq_zero fun l hl => by simp [mark,missing z hz l hl]
  have restricted : (P.card:ℝ)*n^2 ≤ q^3*n := calc
    _ = ∑ z∈P,(q*f z-n)^2 := by simp [sum_congr rfl (fun z hz => by rw [none z hz]; ring :
          ∀ z∈P,(q*f z-n)^2=n^2)]
    _ ≤ ∑ z : K p × K p,(q*f z-n)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ _ := vary
  by_cases hn : n=0
  · have zero : L.card=0 := by dsimp [n] at hn; exact_mod_cast hn
    simp [zero]
  have pos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have cut : (P.card:ℝ)*n ≤ q^3 := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [restricted]
  dsimp [n,q] at cut
  exact_mod_cast cut

theorem no_sum_product (X Y H : Finset (K p))
    (absent : ∀ x∈X,∀ y∈Y,∀ a∈H,∀ b∈H,x*y≠a+b) :
    X.card*Y.card*H.card^2 ≤ p^3 := by
  have inc := empty_incidence (Y ×ˢ H) (X ×ˢ H) (by
    intro z hz l hl e
    obtain ⟨hy,hb⟩ := mem_product.mp hz
    obtain ⟨hx,ha⟩ := mem_product.mp hl
    apply absent l.1 hx z.1 hy l.2 ha z.2 hb
    unfold value at e
    linear_combination -e)
  simp only [card_product] at inc
  calc
    _ = (Y.card*H.card)*(X.card*H.card) := by ring
    _ ≤ _ := inc

#print axioms no_sum_product
end Erdos142SumProductIncidence
