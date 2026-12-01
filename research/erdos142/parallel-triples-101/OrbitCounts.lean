import CyclicNineNormalization

namespace ParallelTriples.CyclicNine
open Finset ParallelTriples101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def shape (u t : G) := nine.image (fun x => t+u*x)

private theorem inverse_shape {u : G} (nz : u≠0) (t : G) : pull (shape u t) u t = nine := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := mem_image.mp (mem_pull.mp hx)
    have eq : y=x := mul_left_cancel₀ nz (by linear_combination h)
    exact eq ▸ hy
  · intro hx
    apply mem_pull.mpr
    exact mem_image.mpr ⟨x,hx,add_comm _ _⟩

private theorem shape_count {u : G} (nz : u≠0) (t h : G) :
    (starts (shape u t) (u*h)).card=(starts nine h).card := by
  have eq := congrArg Finset.card (starts_pull (shape u t) u t h)
  rw [inverse_shape nz,card_pull _ nz] at eq
  exact eq.symm

theorem nine_iff_with (c : Result 7 0) {A : Finset G} (safe : Free A) {s : G} (nz : s≠0) :
    (starts A s).card=9 ↔ ∃ t : G, A = shape s t ∨ A = shape (-s) t := by
  constructor
  · intro h
    obtain ⟨t,alternatives⟩ := (classify_with c safe nz h.ge).2.2
    exact ⟨t,by simpa [shape,sub_eq_add_neg] using alternatives⟩
  · rintro ⟨t,rfl|rfl⟩
    · simpa using (shape_count nz t 1).trans ((extremal_directions 1).mpr (Or.inl rfl))
    · simpa using (shape_count (neg_ne_zero.mpr nz) t (-1)).trans
        ((extremal_directions (-1)).mpr (Or.inr rfl))

private theorem mass : (∑ x ∈ nine, x) = (24:G) := by decide +kernel

private theorem sum_shape {u : G} (nz : u≠0) (t : G) :
    (∑ x ∈ shape u t, x) = 27*t+24*u := by
  unfold shape
  rw [sum_image]
  · rw [sum_add_distrib,←mul_sum nine (fun x : G => x) u,mass]
    simp only [sum_const,nsmul_eq_mul,nine_statistics.1]
    push_cast; ring
  · intro x _ y _ eq; exact mul_left_cancel₀ nz (add_left_cancel eq)

private theorem stabilizer {u t : G} (nz : u≠0) (shapeEq : shape u t=nine) : u=1 ∧ t=0 := by
  have nine_count := (shape_count nz t 1).trans ((extremal_directions 1).mpr (Or.inl rfl))
  rw [shapeEq,mul_one] at nine_count
  have balance := sum_shape nz t
  rw [shapeEq,mass] at balance
  have prime : (27:G)≠0 := by decide
  rcases (extremal_directions u).mp nine_count with rfl | rfl
  · refine ⟨rfl,?_⟩
    have zero : (27:G)*t=0 := by linear_combination -balance
    exact (mul_eq_zero.mp zero).resolve_left prime
  · have value : (27:G)*13=48 := by decide
    have axis : t=13 := mul_left_cancel₀ prime (by rw [value]; linear_combination -balance)
    subst t
    exact False.elim ((by decide +kernel : shape (-1) 13 ≠ nine) shapeEq)

private theorem relative {u v a b : G} (nv : v≠0) (eq : shape u a=shape v b) :
    shape (u/v) ((a-b)/v)=nine := by
  let back := fun x : G => (x-b)/v
  have norm (s t : G) : (shape s t).image back=shape (s/v) ((t-b)/v) := by
    unfold shape
    rw [image_image]
    apply image_congr
    intro x _
    dsimp [back]
    ring
  have h := congrArg (fun A : Finset G => A.image back) eq
  rw [norm,norm,div_self nv,sub_self,zero_div] at h
  simpa [shape] using h

theorem affine_parameters {u v a b : G} (nu : u≠0) (nv : v≠0)
    (eq : shape u a=shape v b) : u=v ∧ a=b := by
  obtain ⟨ratio,displacement⟩ := stabilizer (div_ne_zero nu nv) (relative nv eq)
  exact ⟨(div_eq_one_iff_eq nv).mp ratio,sub_eq_zero.mp ((div_eq_zero_iff.mp displacement).resolve_right nv)⟩

def unitFamily : Finset (Finset G) := (univ.image (shape 1)) ∪ (univ.image (shape (-1)))

theorem unit_family_card : unitFamily.card=202 := by
  have one : (1:G)≠0 := by decide
  have neg := neg_ne_zero.mpr one
  have inj {u : G} (nz : u≠0) : Function.Injective (shape u) := fun _ _ h => (affine_parameters nz nz h).2
  have apart : Disjoint (univ.image (shape 1)) (univ.image (shape (-1))) := by
    apply disjoint_left.mpr
    intro A l r
    obtain ⟨x,_,ex⟩ := mem_image.mp l
    obtain ⟨y,_,ey⟩ := mem_image.mp r
    exact (by decide : (1:G)≠ -1) (affine_parameters one neg (ex.trans ey.symm)).1
  rw [unitFamily,card_union_of_disjoint apart,card_image_of_injective _ (inj one),card_image_of_injective _ (inj neg)]
  decide

abbrev Multiplier := {u : G // u≠0}
def allShapes : Finset (Finset G) := univ.image (fun p : Multiplier × G => shape p.1 p.2)

theorem all_shapes_card : allShapes.card=10100 := by
  have inj : Function.Injective (fun p : Multiplier × G => shape p.1 p.2) := by
    intro x y h
    obtain ⟨sc,off⟩ := affine_parameters x.1.property y.1.property h
    exact Prod.ext (Subtype.ext sc) off
  rw [allShapes,card_image_of_injective _ inj,card_univ,Fintype.card_prod]
  decide

#print axioms nine_iff_with
#print axioms affine_parameters
#print axioms unit_family_card
#print axioms all_shapes_card
end ParallelTriples.CyclicNine
