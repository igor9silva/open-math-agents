import ProjecaoAfimModular
import DualAfim101

/-! Exact one- and two-point incidence sums for affine images of a short grid
over a prime field. The affine moment identities were also used in the
finite search for four-term progressions modulo 101. -/
namespace Erdos142ModularSampling
open Finset Erdos142AffineMoments Erdos142AffineDual
set_option maxHeartbeats 1700000
variable {P : ℕ} [Fact P.Prime]

def residues (P m : ℕ) := (Icc 1 m).image (fun i : ℕ => (i:K P))
def mark (P : ℕ) [Fact P.Prime] (m x : ℕ) (z : K P×K P) : ℤ :=
  if index z x∈Icc 1 m then 1 else 0

theorem residue_mem {m : ℕ} (hm : m<P) (y : K P) : y∈residues P m ↔ y.val∈Icc 1 m := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rwa [ZMod.val_natCast_of_lt ((mem_Icc.mp hi).2.trans_lt hm)]
  · intro h
    exact mem_image.mpr ⟨y.val,h,ZMod.natCast_zmod_val _⟩

theorem residue_size {m : ℕ} (hm : m<P) : (residues P m).card=m := by
  have inj : Set.InjOn (fun i : ℕ => (i:K P)) (Icc 1 m : Finset ℕ) := by
    intro i hi j hj eq
    exact cast_injective ((mem_Icc.mp hi).2.trans_lt hm) ((mem_Icc.mp hj).2.trans_lt hm) eq
  simp [residues,card_image_of_injOn inj]

theorem mark_as_load {m : ℕ} (hm : m<P) (x : ℕ) (z : K P×K P) :
    mark P m x z=load (residues P m) {(x:K P)} z := by
  change _ = signs (residues P m) z (x:K P)
  simp only [signs_eq,residue_mem hm,mark,index]
  split <;> rename_i h <;> simp [h]

theorem one_total {m : ℕ} (hm : m<P) (x : ℕ) :
    total (mark P m x)=((P:ℤ)-1)*m := by
  have h := first (residues P m) ({(x:K P)} : Finset (K P))
  rw [←funext (mark_as_load hm x)] at h
  simpa [ZMod.card,residue_size hm] using h

theorem pair_total {m x y : ℕ} (hm : m<P) (hx : x<P) (hy : y<P) (ne : x≠y) :
    total (fun z => mark P m x z*mark P m y z)=(m:ℤ)*(m-1:ℤ) := by
  have fieldNe : (x:K P)≠y := fun h => ne (cast_injective hx hy h)
  have sep : Disjoint ({(x:K P)} : Finset (K P)) {(y:K P)} := by simpa using fieldNe
  have h := mixed (residues P m) _ _ sep
  simp_rw [mark_as_load hm] 
  simpa [residue_size hm] using h

theorem total_sum {α : Type*} (T : Finset α) (f : α → K P×K P → ℤ) :
    total (fun z => ∑ x ∈ T, f x z)=∑ x ∈ T,total (f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [total]
  | @insert a T ha ih =>
    simp only [sum_insert ha,total_add,ih]

theorem total_mono {a b : K P×K P → ℤ}
    (h : ∀ u v : K P, u≠0 → a (u,v)≤b (u,v)) : total a≤total b :=
  sum_le_sum (fun u hu => sum_le_sum (fun v _ => h u v (mem_erase.mp hu).1))

theorem sum_slice {m : ℕ} (hm : m<P) (B : Finset ℕ) :
    total (fun z : K P×K P => ((slice B m z).card:ℤ)) = (B.card:ℤ)*((P:ℤ)-1)*m := by
  have point (z : K P×K P) : ((slice B m z).card:ℤ)=∑ x∈B,mark P m x z := by
    simp [slice,mark]
  rw [funext point,total_sum]
  simp only [one_total hm,sum_const,nsmul_eq_mul]
  ring

#print axioms sum_slice
#print axioms pair_total
end Erdos142ModularSampling
