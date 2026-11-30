import EnergiaDosCentros101

/-! Parseval forces a putative 31-set with Paley peak at most 18 to
have at least 58 peak centres. At least 27 of them are outside the set. -/
namespace Erdos142Centers
open Finset Erdos142DenseHalves

def atEighteen (A : Finset K) := univ.filter (fun t => 18≤peak A t)

private theorem square_range18 {a b v u : ℤ} (sum : a+b=v) (l : a≤u) (r : b≤u) :
    (a-b)^2 ≤ (2*u-v)^2 := by
  rw [←sum]
  nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]

private theorem center18 (A : Finset K) (sz : A.card=31) (h : ∀t,peak A t≤18) (t : K) :
    (bias A t)^2 ≤ 9+7*indicator A t+16*indicator (atEighteen A) t+
      4*indicator (atEighteen A∩A) t := by
  let u:ℤ:=if t∈atEighteen A then 18 else 17
  have bound : peak A t ≤ u := by
    by_cases yes : t∈atEighteen A
    · simpa only [u,if_pos yes] using h t
    · have low : ¬18≤peak A t:=fun e=>yes (by simp [atEighteen,e])
      simp only [u,if_neg yes]; omega
  have s:=sizes A t
  rw [sz] at s
  have bound2:=square_range18 s ((le_max_left _ _).trans bound) ((le_max_right _ _).trans bound)
  rw [difference] at bound2
  by_cases m : t∈A <;> by_cases p : t∈atEighteen A <;>
    simp [u,m,p,indicator] at bound2 ⊢ <;> linarith only [bound2]

theorem many_at_eighteen (A : Finset K) (sz : A.card=31) (h : ∀t,peak A t≤18) :
    261 ≤ 4*(atEighteen A).card+(atEighteen A∩A).card ∧
      58≤(atEighteen A).card ∧ 27≤(atEighteen A\A).card := by
  have total:=Finset.sum_le_sum (s:=(univ:Finset K)) (fun t _ => center18 A sz h t)
  simp only [sum_add_distrib,←mul_sum,sum_indicators,energy,sz] at total
  norm_num [ZMod.card] at total
  have inside:=card_le_card (inter_subset_right (s₁:=atEighteen A) (s₂:=A))
  have parts:=card_sdiff_add_card_inter (atEighteen A) A
  omega

#print axioms many_at_eighteen
end Erdos142Centers
