import EnergiaDosCentros101

/-! Multiplicity of the dense half-residue witnesses for a hypothetical
32-point set. All 101 centers are counted separately. -/
namespace Erdos142Centers
open Finset Erdos142DenseHalves
set_option maxHeartbeats 3000000

def dense (A : Finset K) := univ.filter (fun t => 19≤peak A t)

private theorem square_range {a b u v : ℤ} (sum : a+b=v) (left : a≤u) (right : b≤u) :
    (a-b)^2 ≤ (2*u-v)^2 := by
  rw [←sum]
  nlinarith only [mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]

private theorem at_center (A : Finset K) (size : A.card=32) (cap : ℤ) (all : ∀t,peak A t≤cap)
    (t : K) : (bias A t)^2 ≤ 16+9*indicator A t+
      ((2*cap-32)^2-16)*indicator (dense A) t+(4*cap-72)*indicator (dense A∩A) t := by
  let u:=if t∈dense A then cap else 18
  have bound : peak A t≤u := by
    by_cases ht : t∈dense A
    · simpa only [u,if_pos ht] using all t
    · have lt : ¬19≤peak A t:=fun h=>ht (by simp [dense,h])
      simp only [u,if_neg ht];omega
  have sz:=sizes A t
  rw [size] at sz
  have one:=square_range sz ((le_max_left _ _).trans bound) ((le_max_right _ _).trans bound)
  rw [difference] at one
  by_cases ht : t∈A <;> by_cases hd : t∈dense A <;>
    simp [u,indicator,ht,hd] at one ⊢ <;> linarith only [one]

/-- Count centers attaining at least nineteen in one quadratic half. The
weight distinguishes centers inside the tested set. -/
theorem many_centers (A : Finset K) (size : A.card=32) (cap : ℤ)
    (all : ∀t,peak A t≤cap) :
    304 ≤ ((2*cap-32)^2-16)*((dense A).card:ℤ)+(4*cap-72)*((dense A∩A).card:ℤ) := by
  have total:=Finset.sum_le_sum (s:=(univ:Finset K)) (fun t _ => at_center A size cap all t)
  simp only [sum_add_distrib,←mul_sum,sum_indicators,energy,size] at total
  norm_num [ZMod.card] at total
  linarith

theorem thirteen_centers_at_nineteen (A : Finset K) (size : A.card=32) (all : ∀t,peak A t≤19) :
    13≤(dense A).card ∧ 76≤5*(dense A).card+(dense A∩A).card := by
  have weighted:=many_centers A size 19 all
  norm_num at weighted
  have subset:=(Finset.card_le_card (inter_subset_left (s₁:=dense A) (s₂:=A)))
  omega

theorem six_centers_at_twenty (A : Finset K) (size : A.card=32) (all : ∀t,peak A t≤20) :
    6≤(dense A).card := by
  have weighted:=many_centers A size 20 all
  norm_num at weighted
  have subset:=(Finset.card_le_card (inter_subset_left (s₁:=dense A) (s₂:=A)))
  omega

theorem four_centers_at_twenty_one (A : Finset K) (size : A.card=32) (all : ∀t,peak A t≤21) :
    4≤(dense A).card := by
  have weighted:=many_centers A size 21 all
  norm_num at weighted
  have subset:=(Finset.card_le_card (inter_subset_left (s₁:=dense A) (s₂:=A)))
  omega

#print axioms many_centers
#print axioms thirteen_centers_at_nineteen
#print axioms six_centers_at_twenty
#print axioms four_centers_at_twenty_one
end Erdos142Centers
