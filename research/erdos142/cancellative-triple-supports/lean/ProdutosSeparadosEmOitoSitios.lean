import SistemasTriplosEmSetePontos

/-! Multiplicative hypotheses for the finite triple-system bounds.
Weights are positive integer labels. The product on all labels bounds
the product of every participating support. -/
namespace Erdos142Packing
open Finset
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 1000000

def product (f : α → ℕ) (A : Finset α) := ∏ x ∈ A, f x

def inBand (f : α → ℕ) (L U : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, L ≤ product f A ∧ product f A < U

def separated (f : α → ℕ) (L U : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U*f x ≤ L*f y ∨ U*f y ≤ L*f x

private theorem asymmetric {L U m a b : ℕ} (pos : 0<a) (lo : L≤m*a)
    (hi : m*b<U) (apart : U*a≤L*b) : False := by
  have z := Nat.mul_le_mul_right b lo
  have v := Nat.mul_lt_mul_of_pos_right hi pos
  have h : m*a*b=m*b*a := by ring
  omega

theorem multiplicative_cancel (f : α → ℕ) (pos : ∀ x, 0 < f x)
    (F : Finset (Finset α)) (uniform : ∀ A ∈ F, A.card = 3)
    (L U : ℕ) (band : inBand f L U F) (apart : separated f L U F) : CancelFamily F := by
  intro A hA B hB C hC ab _ _ eq
  have side {S T : Finset α} (e : S ∪ C = T ∪ C) : S \ T ⊆ C := by
    intro z hz
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hz
    have inBoth : z ∈ T ∪ C := e ▸ mem_union_left C hs
    exact (mem_union.mp inBoth).resolve_left ht
  have both := union_subset (side eq) (side eq.symm)
  have d : Disjoint (A \ B) (B \ A) := by
    apply disjoint_left.mpr
    intro z a b
    exact (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have bound := card_le_card both
  rw [card_union_of_disjoint d, uniform C hC] at bound
  have c1 := card_sdiff_add_card_inter A B
  have c2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A,uniform B hB] at c2
  rw [uniform A hA] at c1
  have different : (A \ B).card ≠ 0 := by
    intro zero
    have bzero : (B \ A).card=0 := by omega
    have ha := card_eq_zero.mp zero
    have hb := card_eq_zero.mp bzero
    exact ab (Subset.antisymm (sdiff_eq_empty_iff_subset.mp ha) (sdiff_eq_empty_iff_subset.mp hb))
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ B).card=1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (B \ A).card=1 by omega)
  have mx : x ∈ A \ B := by simp [hx]
  have my : y ∈ B \ A := by simp [hy]
  have nxy : x≠y := fun e => (mem_sdiff.mp mx).2 (e ▸ (mem_sdiff.mp my).1)
  let m := product f (A ∩ B)
  have weightA : m*f x=product f A := by
    have g := prod_union (f:=f) (disjoint_sdiff_inter A B)
    rw [sdiff_union_inter, hx,prod_singleton] at g
    simpa [m, product, Nat.mul_comm] using g.symm
  have weightB : m*f y=product f B := by
    have g := prod_union (f:=f) (disjoint_sdiff_inter B A)
    rw [sdiff_union_inter,hy,prod_singleton,inter_comm B A] at g
    simpa [m, product, Nat.mul_comm] using g.symm
  obtain ⟨la,ua⟩ := band A hA
  obtain ⟨lb,ub⟩ := band B hB
  rw [←weightA] at la ua
  rw [←weightB] at lb ub
  rcases apart C hC x (side eq mx) y (side eq.symm my) nxy with h|h
  · exact asymmetric (pos x) la ub h
  · exact asymmetric (pos y) lb ua h

theorem two_products (f : α → ℕ) (A B : Finset α) :
    product f A * product f B = product f (A∪B) * product f (A∩B) :=
  (prod_union_inter (f:=f)).symm

theorem remaining {n : ℕ} (f : Fin n → ℕ) (m : ℕ) (lower : ∀ x, m ≤ f x) (A : Finset (Fin n)) :
    product f A * m^(n-A.card) ≤ product f univ := by
  have size : Aᶜ.card=n-A.card := by simp [card_compl]
  have tail : m^(n-A.card) ≤ product f Aᶜ := by
    rw [←size, ←Finset.prod_const]
    exact prod_le_prod' (fun x _ => lower x)
  have result := Nat.mul_le_mul_left (product f A) tail
  apply result.trans_eq
  dsimp [product]
  rw [mul_comm,prod_compl_mul_prod]

private theorem no_disjoint {n : ℕ} (f : Fin n → ℕ) (m L S : ℕ)
    (lower : ∀x, m≤f x) (positive : 0<m) (cap : product f univ ≤ S)
    (space : 7 ≤ n) (strict : S < L^2*m) {A B : Finset (Fin n)}
    (a : A.card=3) (b : B.card=3) (wa : L≤product f A) (wb : L≤product f B) :
    (A∩B).Nonempty := by
  by_contra miss
  have empty : A ∩ B = ∅ := not_nonempty_iff_eq_empty.mp miss
  have sizes := card_union_add_card_inter A B
  rw [a,b,empty,card_empty] at sizes
  have e : 1 ≤ n-(A∪B).card := by omega
  have p : m ≤ m^(n-(A∪B).card) := by
    simpa only [pow_one] using Nat.pow_le_pow_right positive e
  have w : product f A * product f B = product f (A∪B) := by
    simpa [empty,product] using two_products f A B
  have lowerPair : L^2 ≤ product f (A∪B) := by
    rw [←w, pow_two];exact Nat.mul_le_mul wa wb
  exact (Nat.not_le_of_lt strict) ((Nat.mul_le_mul lowerPair p).trans ((remaining f m lower _).trans cap))

theorem sunflower_product (f : α → ℕ) (A B C : Finset α) (z : α)
    (ab : A∩B={z}) (ac : A∩C={z}) (bc : B∩C={z}) :
    product f A*product f B*product f C = product f ((A∪B)∪C)*(f z)^2 := by
  have combo : (A∪B)∩C={z} := by rw [union_inter_distrib_right,ac,bc,union_idempotent]
  have h := two_products f (A∪B) C
  rw [combo] at h
  have g := two_products f A B
  rw [ab] at g
  simp only [product,prod_singleton] at h g ⊢
  rw [g]
  linear_combination (f z) * h

theorem seven_products (f : Fin 7 → ℕ) (m M L U S : ℕ)
    (small : 0<m) (lower : ∀x, m ≤ f x) (upper : ∀x, f x ≤ M)
    (cap : product f univ ≤ S) (room : S < L^2*m) (petalCost : S*M^2 < L^3)
    (F : Finset (Finset (Fin 7))) (uniform : ∀ A ∈ F, A.card=3)
    (band : inBand f L U F) (apart : separated f L U F) : F.card ≤ 8 := by
  have pos : ∀ x, 0 < f x := fun x => lt_of_lt_of_le small (lower x)
  refine seven_sites F uniform ?_ (multiplicative_cancel f pos F uniform L U band apart) ?_
  · intro A a B b _
    exact no_disjoint f m L S lower small cap (by decide) room (uniform A a) (uniform B b)
      (band A a).1 (band B b).1
  · intro A a B b C c _ _ _ configuration
    obtain ⟨hc,hac,hbc⟩ := configuration
    obtain ⟨z,hz⟩ := card_eq_one.mp hc
    have tripleWeight := sunflower_product f A B C z hz (hac.symm.trans hz) (hbc.symm.trans hz)
    have sub : product f ((A∪B)∪C) ≤ product f univ :=
      prod_le_prod_of_subset_of_one_le' (subset_univ _) (fun x _ _ => pos x)
    have three : L^3 ≤ product f A*product f B*product f C := by
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (band A a).1 (band B b).1) (band C c).1
    rw [tripleWeight] at three
    exact (Nat.not_le_of_lt petalCost) (three.trans
      (Nat.mul_le_mul (sub.trans cap) (Nat.pow_le_pow_left (upper z) _)))

theorem eight_products (f : Fin 8 → ℕ) (m M L U S : ℕ)
    (small : 0<m) (lower : ∀x, m ≤ f x) (upper : ∀x, f x ≤ M)
    (cap : product f univ ≤ S) (room : S < L^2*m) (oneCost : S*M < L^2*m^3)
    (F : Finset (Finset (Fin 8))) (uniform : ∀ A ∈ F, A.card=3)
    (band : inBand f L U F) : F.card ≤ 6 := by
  apply eight_sites F uniform
  intro A a B b _
  have meets := no_disjoint f m L S lower small cap (by decide) room (uniform A a) (uniform B b)
    (band A a).1 (band B b).1
  by_contra! thin
  have nonzero := card_pos.mpr meets
  have single : (A∩B).card=1 := by omega
  obtain ⟨z,hz⟩ := card_eq_one.mp single
  have counts := card_union_add_card_inter A B
  rw [single,uniform A a,uniform B b] at counts
  have outside := remaining f m lower (A∪B)
  rw [show 8-(A∪B).card=3 by omega] at outside
  have eq := two_products f A B
  rw [hz] at eq
  have wz : product f {z}=f z := by simp [product]
  rw [wz] at eq
  have bound : L^2 ≤ product f (A∪B) * f z := by
    rw [←eq,pow_two]
    exact Nat.mul_le_mul (band A a).1 (band B b).1
  have full : L^2*m^3 ≤ S*M := calc
    L^2*m^3 ≤ (product f (A∪B)*f z)*m^3 := Nat.mul_le_mul_right _ bound
    _ = (product f (A∪B)*m^3)*f z := by ring
    _ ≤ S*M := Nat.mul_le_mul (outside.trans cap) (upper z)
  exact (Nat.not_le_of_lt oneCost) full

#print axioms seven_products
#print axioms eight_products
#print axioms multiplicative_cancel
#print axioms remaining
#print axioms sunflower_product
end Erdos142Packing
