import Erdos142Product
import SecoesDePollard
import Mathlib.Algebra.Field.ZMod

/-! Integer progressions lift through affine sampling modulo a prime larger
than twice the ambient interval. This is the no-wraparound detail in the
appendix of Pollard and Codex (27 November 2026). -/
namespace Erdos142ModularSampling
open Finset Erdos142Seven
set_option maxHeartbeats 2100000

theorem rigid_sequence {k n : ℕ} (hk : 1<k) (U : ℕ → ℕ) (loc : ∀ i<k, U i≤n)
    (mid : ∀ i, i+2<k → U i+U (i+2)=2*U (i+1)) (nonconstant : U 0≠U 1)
    {C : Finset ℕ} (hit : ∀ i<k, U i∈C) : ¬(C : Set ℕ).IsAPOfLengthFree k := by
  intro free
  rw [free_iff hk] at free
  by_cases up : U 0≤U 1
  · have line := ProgressionProduct.upper_affine U up mid
    apply free (U 0) (U 1-U 0) (by omega)
    intro i hi
    exact (line i hi) ▸ hit i hi
  · let V := fun i => n-U i
    have loc₀ := loc 0 (by omega)
    have loc₁ := loc 1 (by omega)
    have m (i : ℕ) (hi : i+2<k) : V i+V (i+2)=2*V (i+1) := by
      have a := loc i (by omega)
      have b := loc (i+1) (by omega)
      have c := loc (i+2) hi
      have d := mid i hi
      dsimp [V]; omega
    have line := ProgressionProduct.upper_affine V (by dsimp [V]; omega) m
    let d := V 1-V 0
    have dp : 0<d := by dsimp [d,V]; omega
    apply free (U (k-1)) d dp
    intro i hi
    have x := line (k-1) (by omega)
    have y := line (k-1-i) (by omega)
    have a := loc (k-1) (by omega)
    have b := loc (k-1-i) (by omega)
    have id : (k-1-i)*d+i*d=(k-1)*d := by rw [←Nat.add_mul]; congr 1; omega
    change n-U (k-1)=n-U 0+(k-1)*d at x
    change n-U (k-1-i)=n-U 0+(k-1-i)*d at y
    exact (show U (k-1)+i*d=U (k-1-i) by omega) ▸ hit (k-1-i) (by omega)

section
variable {P : ℕ} [Fact P.Prime]
abbrev K (P : ℕ) := ZMod P

def index (z : K P × K P) (x : ℕ) := (z.1*(x:K P)+z.2).val
def slice (B : Finset ℕ) (m : ℕ) (z : K P × K P) := B.filter (fun x => index z x∈Icc 1 m)

theorem cast_injective {x y : ℕ} (hx : x<P) (hy : y<P) (eq : (x:K P)=y) : x=y := by
  have h := congrArg ZMod.val eq
  simpa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using h

theorem modular_projection {k n m : ℕ} (hk : 1<k) (room : 2*n<P)
    {B C : Finset ℕ} (inside : B⊆Icc 1 n) {z : K P×K P} (nz : z.1≠0)
    (sub : C⊆slice B m z) (free : (C:Set ℕ).IsAPOfLengthFree k) : C.card≤r k m := by
  classical
  let T := C.image (index z)
  have bounds (x : ℕ) (hx : x∈C) := mem_Icc.mp (inside (mem_filter.mp (sub hx)).1)
  have inT : T⊆Icc 1 m := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (sub hx)).2
  have inject : Set.InjOn (index z) (C : Set ℕ) := by
    intro x hx y hy h
    have eq := ZMod.val_injective P h
    change z.1*(x:K P)+z.2=z.1*(y:K P)+z.2 at eq
    exact cast_injective (by have := bounds x hx; omega) (by have := bounds y hy; omega)
      (mul_left_cancel₀ nz (add_right_cancel eq))
  have fT : (T:Set ℕ).IsAPOfLengthFree k := by
    rw [free_iff hk]
    intro a d hd seq
    choose b hb using fun i : Fin k => mem_image.mp (seq i.val i.isLt)
    let U := fun i : ℕ => if hi : i<k then b ⟨i,hi⟩ else 0
    have s (i : ℕ) (hi : i<k) : U i∈C ∧ index z (U i)=a+i*d := by
      simpa only [U,dif_pos hi] using hb ⟨i,hi⟩
    have loc (i : ℕ) (hi : i<k) := (bounds _ (s i hi).1).2
    have fieldEq (i : ℕ) (hi : i<k) :
        z.1*(U i:K P)+z.2=((a+i*d:ℕ):K P) := by
      rw [←(s i hi).2]
      exact (ZMod.natCast_zmod_val _).symm
    have mid (i : ℕ) (hi : i+2<k) : U i+U (i+2)=2*U (i+1) := by
      have acc : (z.1*(U i:K P)+z.2)+(z.1*(U (i+2):K P)+z.2)=2*(z.1*(U (i+1):K P)+z.2) := by
        rw [fieldEq i (by omega),fieldEq (i+1) (by omega),fieldEq (i+2) hi]
        push_cast; ring
      apply cast_injective (P:=P) (by have := loc i (by omega); have := loc (i+2) hi; omega)
        (by have := loc (i+1) (by omega); omega)
      apply mul_left_cancel₀ nz
      push_cast
      linear_combination acc
    have distinct : U 0≠U 1 := by
      intro eq
      have a0 := (s 0 (by omega)).2
      have a1 := (s 1 (by omega)).2
      rw [eq] at a0
      simp only [zero_mul,one_mul,add_zero] at a0 a1
      omega
    exact rigid_sequence hk U loc mid distinct (fun i hi => (s i hi).1) free
  simpa only [T,card_image_of_injOn inject] using ProgressionProduct.card_le_maxCard inT fT
end

#print axioms modular_projection
end Erdos142ModularSampling
