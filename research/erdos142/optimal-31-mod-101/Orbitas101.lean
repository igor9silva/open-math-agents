import Representantes101
import Reflexao101

/-! The sixteen certified affine orbits give 161,600 different 31-point sets. -/
namespace Erdos142ClassOrbits
open Erdos142Reduction Erdos142Mirror Erdos142Moments Erdos142Classes
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem preserves {A : Finset G} (free : Free A) (p : G × G) (nz : p.1≠0) :
    (image A p.1 p.2).card=A.card ∧ Free (image A p.1 p.2) := by
  have inj : Function.Injective (fun x => p.1*x+p.2) := by
    intro x y eq
    exact mul_left_cancel₀ nz (add_right_cancel eq)
  refine ⟨Finset.card_image_of_injective _ inj,?_⟩
  rintro a d nd ⟨h0,h1,h2,h3⟩
  obtain ⟨x0,m0,e0⟩ := Finset.mem_image.mp h0
  obtain ⟨x1,m1,e1⟩ := Finset.mem_image.mp h1
  obtain ⟨x2,m2,e2⟩ := Finset.mem_image.mp h2
  obtain ⟨x3,m3,e3⟩ := Finset.mem_image.mp h3
  have diff : p.1*(x1-x0)=d := by linear_combination e1-e0
  have step : x1-x0≠0 := by
    intro zero
    rw [zero,mul_zero] at diff
    exact nd diff.symm
  apply free x0 (x1-x0) step
  have eq2 : x0+2*(x1-x0)=x2 := inj (by linear_combination 2*e1-e0-e2)
  have eq3 : x0+3*(x1-x0)=x3 := inj (by linear_combination 3*e1-2*e0-e3)
  exact ⟨m0,by simpa using m1,eq2.symm ▸ m2,eq3.symm ▸ m3⟩

theorem same_map {A : Finset G} (size : A.card=31) (free : Free A)
    (p q : G × G) (pnz : p.1 ≠ 0) (qnz : q.1 ≠ 0)
    (same : image A p.1 p.2 = image A q.1 q.2) : p=q := by
  let u := p.1/q.1
  let v := (p.2-q.2)/q.1
  have slope : u*q.1=p.1 := div_mul_cancel₀ _ qnz
  have shift : v*q.1=p.2-q.2 := div_mul_cancel₀ _ qnz
  have forward (x : G) : q.1*(u*x+v)+q.2=p.1*x+p.2 := by
    linear_combination x*slope+shift
  have action (x : G) (hx : x∈A) : u*x+v∈A := by
    have mem : p.1*x+p.2 ∈ image A p.1 p.2 := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [same] at mem
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp mem
    have val : y=u*x+v := mul_left_cancel₀ qnz (by linear_combination eq-forward x)
    exact val ▸ hy
  obtain ⟨hu,hv⟩ := trivial_affine_stabilizer size free (div_ne_zero pnz qnz) action
  change u=1 at hu
  rw [hu,one_mul] at slope
  rw [hv,zero_mul] at shift
  exact Prod.ext slope.symm (sub_eq_zero.mp shift.symm)

private def domain (I : Finset (Fin 16)) :=
  I ×ˢ (((Finset.univ : Finset G).erase 0) ×ˢ (Finset.univ : Finset G))

private def entry (p : Fin 16 × (G × G)) := image (representative p.1) p.2.1 p.2.2

def family (I : Finset (Fin 16)) := (domain I).image entry

private theorem domain_iff (I : Finset (Fin 16)) (p : Fin 16 × (G × G)) :
    p ∈ domain I ↔ p.1∈I ∧ p.2.1≠0 := by
  simp [domain]

theorem card_family (I : Finset (Fin 16)) : (family I).card=I.card*10100 := by
  have distinct : Set.InjOn entry (domain I) := by
    rintro ⟨i,p⟩ hp ⟨j,q⟩ hq eq
    have hn := ((domain_iff I _).mp hp).2
    have hm := ((domain_iff I _).mp hq).2
    obtain rfl := independent hn hm eq
    exact Prod.ext rfl (same_map (size i) (free i) p q hn hm eq)
  rw [family,Finset.card_image_of_injOn distinct]
  simp [domain,Finset.card_erase_of_mem,ZMod.card]

theorem mem_family {I : Finset (Fin 16)} {B : Finset G} : B∈family I ↔
    ∃ i∈I, ∃ u v : G, u≠0 ∧ image (representative i) u v=B := by
  constructor
  · intro hb
    obtain ⟨⟨i,u,v⟩,h,eq⟩ := Finset.mem_image.mp hb
    obtain ⟨hi,hn⟩ := (domain_iff I _).mp h
    exact ⟨i,hi,u,v,hn,eq⟩
  · rintro ⟨i,hi,u,v,hn,eq⟩
    exact Finset.mem_image.mpr ⟨(i,u,v),(domain_iff I _).mpr ⟨hi,hn⟩,eq⟩

/-- All entries are distinct sets of the size attained by the cyclic examples. -/
theorem family_161600 : ∃ F : Finset (Finset G), F.card=161600 ∧
    ∀ B∈F, B.card=31 ∧ Free B := by
  refine ⟨family Finset.univ,by rw [card_family]; decide,?_⟩
  intro B hb
  obtain ⟨i,_,u,v,nz,rfl⟩ := mem_family.mp hb
  obtain ⟨card,good⟩ := preserves (free i) (u,v) nz
  exact ⟨card.trans (size i),good⟩

#print axioms family_161600
end Erdos142ClassOrbits
