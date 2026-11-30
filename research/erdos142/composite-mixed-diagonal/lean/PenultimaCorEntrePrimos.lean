import ParidadeDosLocaisOmitidos

/-! When c=k−1, the step equal to the preceding prime appears. Two
progressions of this step force opposite phases, which is impossible
because consecutive interior holes have opposite parity. -/
namespace Erdos142OrderedSites
open Finset Erdos142MissingSites Erdos142MixedPlateau Erdos142Composite Erdos142PrimeRigidity
set_option maxHeartbeats 2300000

theorem penultimate_lower {p m : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) :
    (p+m-1)*p+2 ≤ w₂ (p+m) (p+m-1) := by
  let c:=p+m-1
  let n:=c*p+1
  let H:=regularSites p 1 c
  have cp : p < c := by dsimp only [c];omega
  have p2:=pr.two_le
  have fit : H⊆Icc 1 n := by
    intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have cap:=Nat.mul_le_mul_right p ((mem_Icc.mp hi).2.trans (Nat.sub_le c 1))
    exact mem_Icc.mpr ⟨by omega,by dsimp only [n];omega⟩
  have sz : H.card=c-1 := by
    dsimp only [H,regularSites];rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_right pr.pos (Nat.add_left_cancel h)
  have met : hits (p+m) n H := by
    rintro ⟨a,e⟩ ⟨a1,ep,edge⟩
    change 1 ≤ a at a1
    change 0 < e at ep
    change a+c*e ≤ c*p+1 at edge
    have ec : e ≤ p := by
      by_contra! high
      have large:=Nat.mul_le_mul_left c (show p+1 ≤ e by omega)
      rw [Nat.mul_succ] at large;omega
    by_cases equal : p=e
    · subst e
      have aeq : a=1 := by omega
      refine ⟨1,by omega,?_⟩
      change a+1*p∈regularSites p 1 c
      rw [aeq];exact regular_mem (by decide) (by omega)
    let inst : NeZero p:=⟨pr.ne_zero⟩
    let z:ZMod p:=((1:ZMod p)-a)*(e:ZMod p)⁻¹
    have cop : e.Coprime p := (Nat.coprime_of_lt_prime ep.ne' (by omega) pr).symm
    have id_ : z*e+(a:ZMod p)=1 := by
      dsimp only [z];rw [mul_assoc,mul_comm (e:ZMod p)⁻¹,ZMod.coe_mul_inv_eq_one e cop,mul_one,sub_add_cancel]
    let i:=z.val
    let x:=a+i*e
    have ip : i < p := z.val_lt
    have residue : x%p=1%p := (ZMod.natCast_eq_natCast_iff ..).mp (by
      change ((a+z.val*e:ℕ):ZMod p)=((1:ℕ):ZMod p)
      push_cast;rw [ZMod.natCast_zmod_val];linear_combination id_)
    let h:=row p x
    have eq:=index_in_column pr.pos (c:=1) le_rfl (by omega) (show 1 ≤ x by dsimp [x];omega) residue
    change x=h*p+1 at eq
    have later:=Nat.mul_le_mul_right e (show i+1 ≤ c by omega)
    rw [Nat.succ_mul] at later
    have small : h < c := by
      by_contra! too
      have pay:=Nat.mul_le_mul_right p too
      dsimp only [x] at eq;omega
    by_cases zero : h=0
    · rw [zero,Nat.zero_mul,Nat.zero_add] at eq
      have aeq : a=1 := by dsimp only [x] at eq;omega
      refine ⟨p,by omega,?_⟩
      change a+p*e∈regularSites p 1 c
      rw [aeq,Nat.mul_comm p e];exact regular_mem ep (by omega)
    · refine ⟨i,by omega,?_⟩
      change x∈regularSites p 1 c
      rw [eq,Nat.add_comm];exact regular_mem (by omega) small
  have force:=mixed_gt_of_hit (by omega : 1 < p+m) fit met (by omega : H.card < c)
  change c*p+2 ≤ w₂ (p+m) c
  exact force

theorem penultimate_upper {p m d : ℕ} (pr : p.Prime) (odd : Odd p) (m2 : 2 ≤ m) (mp : m < p)
    (d2 : 2 ≤ d) (dc : d < p+m-1) (cover : CoveredAbove p (p+m) d) (price : m*(3*d+1) ≤ p+m) :
    w₂ (p+m) (p+m-1) ≤ (p+m-1)*p+2 := by
  let c:=p+m-1
  let n:=c*p+2
  have cn:=Nat.le_mul_of_pos_right c pr.pos
  apply mixed_le_of_no_hit (by omega) (show c ≤ n by dsimp only [n];omega)
  intro H fit hit few
  obtain ⟨F,hf,box,sz⟩:=exists_subsuperset_card_eq fit (show H.card ≤ c-1 by omega)
    (by simpa using (show c-1 ≤ n by dsimp only [n];omega) : c-1 ≤ (Icc 1 n).card)
  have met : hits (p+m) n F := by
    intro e ok;obtain ⟨i,ik,h⟩:=hit e ok;exact ⟨i,ik,hf h⟩
  obtain ⟨y,ord⟩:=ordered_exists (by dsimp only [c];omega) box sz
  have both:=near_rigid ord (by omega) met d2 dc cover price (show c*p ≤ n by dsimp only [n];omega)
  have phase (a : ℕ) (a1 : 1 ≤ a) (a2 : a ≤ 2) : (y 1+1)%2=a%2 := by
    obtain ⟨t,_,mem⟩:=met (a,p) ⟨a1,pr.pos,by change a+c*p ≤ c*p+2;omega⟩
    obtain ⟨i,i1,ic,eq⟩:=ord.support.mp mem
    change y i=a+t*p at eq
    obtain ⟨hi,lo⟩:=endpoint_bounds ord (by omega) met (fun j j1 jc => (both j j1 jc).1)
      (show c*p+2 ≤ n from le_rfl) i1 ic
    have same : t=i := by
      rcases lt_trichotomy t i with less|equal|more
      · have cap:=Nat.mul_le_mul_right p (show t+1 ≤ i by omega)
        rw [Nat.succ_mul] at cap;omega
      · exact equal
      · have cap:=Nat.mul_le_mul_right p (show i+1 ≤ t by omega)
        rw [Nat.succ_mul] at cap;omega
    rw [same] at eq
    have parity_:=parity_phase (c:=c) (y:=y) (fun j j1 jc => (both j j1 jc).2) i1 ic
    obtain ⟨v,vp⟩:=odd
    have even_ : i*p+i=2*(i*(v+1)) := by rw [vp];ring
    rw [eq, Nat.add_assoc,even_] at parity_
    omega
  have left_:=phase 1 le_rfl (by decide)
  have right_:=phase 2 (by decide) le_rfl
  omega

theorem penultimate_exact {p m d : ℕ} (pr : p.Prime) (odd : Odd p) (m2 : 2 ≤ m) (mp : m < p)
    (d2 : 2 ≤ d) (dc : d < p+m-1) (cover : CoveredAbove p (p+m) d) (price : m*(3*d+1) ≤ p+m) :
    w₂ (p+m) (p+m-1)=(p+m-1)*p+2 :=
  Nat.le_antisymm (penultimate_upper pr odd m2 mp d2 dc cover price) (penultimate_lower pr m2)

#print axioms penultimate_lower
#print axioms penultimate_exact
end Erdos142OrderedSites
