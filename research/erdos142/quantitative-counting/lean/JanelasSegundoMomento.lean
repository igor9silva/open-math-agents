import Mathlib

/-! A second-moment incidence inequality for two disjoint templates over a finite
field. Every ordered pair of distinct source positions determines a unique affine
map to any prescribed ordered pair of target positions, allowing zero slope in
the intermediate count. -/
namespace Erdos142AffineMoments
open Finset
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1300000

private def mark (A : Finset K) (x : K) : ℤ := if x∈A then 1 else 0

def load (A S : Finset K) (p : K × K) : ℤ := ∑ i∈S, mark A (p.1*i+p.2)

omit [Fintype K] in
theorem load_count (A S : Finset K) (p : K × K) :
    load A S p=((S.filter (fun i => p.1*i+p.2 ∈ A)).card : ℤ) := by
  simp [load,mark]

omit [Field K] in
private theorem sum_mark (A : Finset K) : ∑ x : K, mark A x=(A.card : ℤ) := by simp [mark]

private def pairMap (i j : K) (ne : i≠j) : K × K ≃ K × K where
  toFun p := (p.1*i+p.2,p.1*j+p.2)
  invFun q := let u := (q.1-q.2)/(i-j); (u,q.1-u*i)
  left_inv := by
    rintro ⟨u,v⟩
    change (((u*i+v)-(u*j+v))/(i-j),u*i+v-(((u*i+v)-(u*j+v))/(i-j))*i)=(u,v)
    rw [show u*i+v-(u*j+v)=u*(i-j) by ring,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]
    congr 1
    ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp
    · ring
    · field_simp [sub_ne_zero.mpr ne]
      ring

/-- Sum over affine changes of variable with nonzero slope. -/
def total (f : K × K → ℤ) := ∑ u∈(univ : Finset K).erase 0, ∑ v : K, f (u,v)

private theorem split (f : K × K → ℤ) : total f=(∑ p, f p) - ∑ v : K, f (0,v) := by
  apply eq_sub_of_add_eq
  rw [Fintype.sum_prod_type]
  exact sum_erase_add (univ : Finset K) _ (mem_univ 0)

private theorem full_load (A S : Finset K) :
    (∑ p : K×K, load A S p)=(S.card : ℤ)*Fintype.card K*A.card := by
  unfold load
  rw [sum_comm]
  have one (i : K) : (∑ p : K×K, mark A (p.1*i+p.2))=(Fintype.card K : ℤ)*A.card := by
    rw [Fintype.sum_prod_type]
    have inner (u : K) : (∑ v : K, mark A (u*i+v))=A.card :=
      (Equiv.sum_comp (Equiv.addLeft (u*i)) (mark A)).trans (sum_mark A)
    simp [inner]
  simp [one,mul_assoc]

private theorem full_cross (A S T : Finset K) (sep : Disjoint S T) :
    (∑ p : K×K, load A S p * load A T p)=(S.card : ℤ)*T.card*A.card*A.card := by
  have one (i j : K) (ne : i≠j) :
      (∑ p : K×K, mark A (p.1*i+p.2)*mark A (p.1*j+p.2))=(A.card : ℤ)*A.card := by
    calc
      _ = ∑ q : K×K, mark A q.1*mark A q.2 := Equiv.sum_comp (pairMap i j ne) _
      _ = _ := by simp [Fintype.sum_prod_type,←mul_sum,←sum_mul,sum_mark]
  unfold load
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  have per (i : K) (hi : i∈S) :
      (∑ p : K×K, ∑ j∈T, mark A (p.1*i+p.2)*mark A (p.1*j+p.2))=
      (T.card : ℤ)*((A.card : ℤ)*A.card) := by
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun j hj => one i j (fun e => disjoint_left.mp sep hi (e ▸ hj))))
    simp
  rw [sum_congr rfl per]
  simp [mul_assoc]

omit [Fintype K] in
private theorem zero_load (A S : Finset K) (b : K) :
    load A S (0,b)=(S.card : ℤ)*mark A b := by simp [load]

theorem first (A S : Finset K) :
    total (load A S)=((Fintype.card K : ℤ)-1)*S.card*A.card := by
  rw [split,full_load]
  simp only [zero_load,←mul_sum,sum_mark]
  ring

theorem mixed (A S T : Finset K) (sep : Disjoint S T) :
    total (fun p => load A S p * load A T p)=(S.card : ℤ)*T.card*A.card*(A.card-1 : ℤ) := by
  rw [split,full_cross A S T sep]
  have point (b : K) : load A S (0,b)*load A T (0,b)=(S.card : ℤ)*T.card*mark A b := by
    simp only [zero_load,mark]
    split <;> ring
  simp only [point,←mul_sum,sum_mark]
  ring

theorem total_add (f g : K×K→ℤ) : total (fun p => f p+g p)=total f+total g := by
  simp [total,sum_add_distrib]
theorem total_sub (f g : K×K→ℤ) : total (fun p => f p-g p)=total f-total g := by
  simp [total,sum_sub_distrib]
theorem total_scale (c : ℤ) (f : K×K→ℤ) : total (fun p => c*f p)=c*total f := by
  simp only [total,mul_sum]
theorem total_const (c : ℤ) : total (K:=K) (fun _ => c)=(Fintype.card K : ℤ)*(Fintype.card K-1 : ℤ)*c := by
  rw [split]
  simp [Fintype.card_prod]
  ring

/-- If two disjoint index sets have occupancies at most `U,V` under every
invertible affine map, then their simultaneous caps constrain the size of `A`. -/
theorem two_windows (A S T : Finset K) (sep : Disjoint S T) (U V : ℤ)
    (capS : ∀ u v : K, u≠0 → load A S (u,v)≤U)
    (capT : ∀ u v : K, u≠0 → load A T (u,v)≤V) :
    ((Fintype.card K : ℤ)-1)*A.card*((T.card : ℤ)*U+S.card*V) ≤
      (Fintype.card K : ℤ)*(Fintype.card K-1 : ℤ)*U*V +
      (S.card : ℤ)*T.card*A.card*(A.card-1 : ℤ) := by
  have positive : 0≤total (fun p => (U-load A S p)*(V-load A T p)) :=
    sum_nonneg fun u hu => sum_nonneg fun v _ => mul_nonneg
      (sub_nonneg.mpr (capS u v (mem_erase.mp hu).1))
      (sub_nonneg.mpr (capT u v (mem_erase.mp hu).1))
  have expansion (p : K×K) : (U-load A S p)*(V-load A T p)=
      (U*V-V*load A S p-U*load A T p)+load A S p*load A T p := by ring
  simp only [expansion,total_add,total_sub,total_scale,total_const,first,mixed A S T sep] at positive
  linarith only [positive]

#print axioms two_windows
end Erdos142AffineMoments
