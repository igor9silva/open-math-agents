import EscalasBehrend

/-! The degree-two five-point sphere argument in Rankin's construction.
The fourth finite difference of a squared quadratic is six times the square
of its constant second difference. Behrend's digit map transfers the two
third-difference equations without carries. -/
namespace Erdos142Rankin
open Finset
open scoped BigOperators
set_option maxHeartbeats 2200000

abbrev Vec (n : ℕ) := Fin n → ℕ

def radius {n : ℕ} (x : Vec n) := ∑ i, x i^2

def Rel (a b c d : ℕ) : Prop := a+3*c=d+3*b

def QuadraticFree (S : Finset ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, ∀ e∈S, Rel a b c d → Rel b c d e → a=b ∧ b=c

/-- A carry-free digit map reflects an equality of two sums with coefficients 1 and t. -/
theorem lift_relation {n D B : ℕ} (t : ℕ) (wide : (t+1)*D ≤ B) {a b c e : Vec n}
    (ha : a∈Behrend.box n D) (hb : b∈Behrend.box n D) (hc : c∈Behrend.box n D) (he : e∈Behrend.box n D)
    (eq : Behrend.map B a+t*Behrend.map B c=Behrend.map B e+t*Behrend.map B b) :
    ∀ i, a i+t*c i=e i+t*b i := by
  have cap (x y : Vec n) (hx : x∈Behrend.box n D) (hy : y∈Behrend.box n D) (i : Fin n) :
      (x+t•y) i < B := by
    change x i+t*y i < B
    calc
      _ < D+t*D := Nat.add_lt_add_of_lt_of_le (Behrend.mem_box.mp hx i)
        (Nat.mul_le_mul_left _ (Behrend.mem_box.mp hy i).le)
      _ = (t+1)*D := by ring
      _ ≤ _ := wide
  have maps : Behrend.map B (a+t•c)=Behrend.map B (e+t•b) := by
    rw [map_add,map_add,map_nsmul,map_nsmul]
    exact eq
  exact fun i => congrFun (Behrend.map_injOn (cap a c ha hc) (cap e b he hb) maps) i

private theorem fourth (a b c d e : ℤ) (r₀ : a+3*c=d+3*b) (r₁ : b+3*d=e+3*c) :
    a^2-4*b^2+6*c^2-4*d^2+e^2=6*(c-2*b+a)^2 := by
  have dform : d=a+3*c-3*b := by linarith
  have eform : e=3*a+6*c-8*b := by linarith
  rw [dform,eform]
  ring

theorem sphere_quadratic {n D R : ℕ} {a b c d e : Vec n}
    (ha : a∈Behrend.sphere n D R) (hb : b∈Behrend.sphere n D R) (hc : c∈Behrend.sphere n D R)
    (hd : d∈Behrend.sphere n D R) (he : e∈Behrend.sphere n D R)
    (r₀ : ∀ i, Rel (a i) (b i) (c i) (d i)) (r₁ : ∀ i, Rel (b i) (c i) (d i) (e i)) : a=b ∧ b=c := by
  have norm (x : Vec n) (mem : x∈Behrend.sphere n D R) : (∑ i,(x i:ℤ)^2)=(R:ℤ) := by
    exact_mod_cast (mem_filter.mp mem).2
  let diff (i : Fin n) := (c i:ℤ)-2*(b i:ℤ)+(a i:ℤ)
  have identity (i : Fin n) : (a i:ℤ)^2-4*(b i:ℤ)^2+6*(c i:ℤ)^2-4*(d i:ℤ)^2+(e i:ℤ)^2=6*(diff i)^2 :=
    fourth _ _ _ _ _ (by exact_mod_cast (r₀ i : a i+3*c i=d i+3*b i)) (by exact_mod_cast (r₁ i : b i+3*d i=e i+3*c i))
  have zero : 6*(∑ i,(diff i)^2)=0 := calc
    _ = ∑ i,6*(diff i)^2 := mul_sum _ _ _
    _ = ∑ i,((a i:ℤ)^2-4*(b i:ℤ)^2+6*(c i:ℤ)^2-4*(d i:ℤ)^2+(e i:ℤ)^2) :=
      sum_congr rfl (fun i _ => (identity i).symm)
    _ = 0 := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,norm _ ha,norm _ hb,norm _ hc,norm _ hd,norm _ he]; ring
  have line : a+c=b+b := by
    funext i
    have val := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈(univ : Finset (Fin n))) => sq_nonneg (diff i))).mp
      (show (∑ i,(diff i)^2)=0 by omega) i (mem_univ i)
    have one : diff i=0 := sq_eq_zero_iff.mp val
    dsimp [diff] at one
    change a i+c i=b i+b i
    omega
  have ab : a=b := Behrend.threeAPFree_sphere ha hb hc line
  exact ⟨ab,by rw [ab] at line; exact (add_left_cancel line).symm⟩

theorem encoded_quadratic {n D B R : ℕ} (wide : 4*D ≤ B) :
    QuadraticFree ((Behrend.sphere n D R).image (Behrend.map B)) := by
  rintro _ h₀ _ h₁ _ h₂ _ h₃ _ h₄ h0 h1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h₁
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h₂
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h₃
  obtain ⟨e,he,rfl⟩ := mem_image.mp h₄
  have first := lift_relation 3 wide (Behrend.sphere_subset_box ha) (Behrend.sphere_subset_box hb)
    (Behrend.sphere_subset_box hc) (Behrend.sphere_subset_box hd) h0
  have last := lift_relation 3 wide (Behrend.sphere_subset_box hb) (Behrend.sphere_subset_box hc)
    (Behrend.sphere_subset_box hd) (Behrend.sphere_subset_box he) h1
  obtain ⟨ab,bc⟩ := sphere_quadratic ha hb hc hd he first last
  exact ⟨congrArg _ ab,congrArg _ bc⟩

theorem map_lt {n B : ℕ} (_positive : 0 < B) {x : Vec n} (digits : ∀ i, x i < B) : Behrend.map B x < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Behrend.map_succ',pow_succ]
    have last := ih (x:=x ∘ Fin.succ) (fun i => digits i.succ)
    have first := digits 0
    calc
      _ < B+Behrend.map B (x ∘ Fin.succ)*B := Nat.add_lt_add_right first _
      _ = (Behrend.map B (x ∘ Fin.succ)+1)*B := (by ring)
      _ ≤ _ := Nat.mul_le_mul_right B last

/-- A large digit sphere gives a set of radii free of five-term polynomial progressions of degree at most two. -/
theorem radius_set (n D B : ℕ) (positive : 0 < B) (wide : 4*D ≤ B) :
    ∃ S ⊆ range (B^n), QuadraticFree S ∧ (D:ℝ)^n/((n:ℝ)*D^2) ≤ S.card := by
  obtain ⟨R,large⟩ := Behrend.exists_large_sphere n D
  let S := (Behrend.sphere n D R).image (Behrend.map B)
  have digits {x : Vec n} (hx : x∈Behrend.sphere n D R) (i : Fin n) : x i < B :=
    (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i).trans_le (by omega)
  refine ⟨S,?_,encoded_quadratic wide,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (map_lt positive (digits hx))
  · have count : S.card=(Behrend.sphere n D R).card := card_image_of_injOn (Behrend.map_injOn.mono
      (fun x hx => digits hx))
    rw [count]
    simpa only [Nat.cast_pow,Nat.cast_mul] using large

#print axioms radius_set
end Erdos142Rankin
