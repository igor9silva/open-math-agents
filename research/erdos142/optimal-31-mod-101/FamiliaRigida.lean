import TrocasClasses101
import Normaliza31

/-! At least 70,700 cyclic four-progression-free 31-sets admit no single-point exchange. -/
namespace Erdos142Rigidity
open Erdos142Reduction Erdos142Moments Erdos142Classes Erdos142ClassOrbits
  Erdos142Exchanges Erdos142ExchangeData Erdos142Classification
set_option maxRecDepth 16000

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def Rigid (A : Finset G) : Prop := ∀ x∈A, ∀ y∉A, ¬Free (exchange A x y)

theorem reflects {A : Finset G} {u v : G} (hu : u≠0) (h : Free (image A u v)) : Free A := by
  have restored := (preserves h (u⁻¹,-(u⁻¹*v)) (inv_ne_zero hu)).2
  change Free (image (image A u v) u⁻¹ (-(u⁻¹*v))) at restored
  rw [image_image,inv_mul_cancel₀ hu,add_neg_cancel] at restored
  simpa [image] using restored

theorem affine_exchange (A : Finset G) (x y u v : G) (hu : u≠0) :
    exchange (image A u v) (u*x+v) (u*y+v)=image (exchange A x y) u v := by
  have inj : Function.Injective (fun t : G => u*t+v) :=
    fun _ _ h => mul_left_cancel₀ hu (add_right_cancel h)
  simp only [exchange,image,Finset.image_insert,Finset.image_erase inj]

theorem rigid_image {A : Finset G} (rigid : Rigid A) (u v : G) (hu : u≠0) :
    Rigid (image A u v) := by
  intro x hx y hy candidate
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  let b := u⁻¹*(y-v)
  have eb : u*b+v=y := by
    dsimp [b]
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]
  have hb : b∉A := fun h => hy (Finset.mem_image.mpr ⟨b,h,eb⟩)
  apply rigid a ha b hb
  apply reflects (v:=v) hu
  rwa [←affine_exchange _ _ _ _ _ hu,eb]

theorem isolated (i : Fin 16) (empty : row i=[]) : Rigid (representative i) := by
  intro x hx y hy good
  have found := (exchange_iff i hx hy).mp good
  simp only [listed,empty,List.map_nil,List.not_mem_nil] at found

/-- A lower bound independent of upper-bound searches or a complete classification. -/
theorem rigid_70700 : ∃ F : Finset (Finset G), F.card=70700 ∧
    ∀ A∈F, A.card=31 ∧ Free A ∧ Rigid A := by
  let I := (Finset.univ : Finset (Fin 16)).filter (fun i => row i=[])
  have count : I.card=7 := by decide +kernel
  refine ⟨family I,by rw [card_family,count],?_⟩
  intro A ha
  obtain ⟨i,hi,u,v,hn,rfl⟩ := mem_family.mp ha
  obtain ⟨sz,good⟩ := preserves (free i) (u,v) hn
  exact ⟨sz.trans (size i),good,rigid_image (isolated i (Finset.mem_filter.mp hi).2) u v hn⟩

#print axioms rigid_70700
end Erdos142Rigidity
