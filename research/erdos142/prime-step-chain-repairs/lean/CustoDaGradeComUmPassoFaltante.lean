import DefeitoExatoDeUmPasso

/-! A regular grid meeting every permitted step except its own. The
additive repair cost b−1 also suffices for simultaneous all-step repair. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2400000

def grid (b N r : ℕ) := (range N).filter (fun x => x%b=r)
def HitsAll (p N : ℕ) (H : Finset ℕ) := ∀ d,0<d→HitsStep p d N H

theorem coprime_grid {p b d N r : ℕ} (hb : 0<b) (bp : b≤p) (hr : r<b)
    (cop : Nat.Coprime d b) : HitsStep p d N (grid b N r) := by
  let : NeZero b:=⟨by omega⟩
  intro a inside
  let u:=ZMod.unitOfCoprime d cop
  let k:=((r:ZMod b)-(a:ZMod b))*(↑(u⁻¹):ZMod b)
  have index := ZMod.val_lt k
  have loc : ((a+k.val*d : ℕ):ZMod b)=(r:ZMod b) := by
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,k]
    rw [←ZMod.coe_unitOfCoprime d cop]
    change (a:ZMod b)+((r:ZMod b)-(a:ZMod b))*(↑(u⁻¹):ZMod b)*(u:ZMod b)=r
    rw [mul_assoc,Units.inv_mul, mul_one];ring
  have rem := (ZMod.natCast_eq_natCast_iff' _ _ _).mp loc
  have md:=Nat.mul_le_mul_right d (show k.val≤p-1 by omega)
  refine ⟨k.val,by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  simpa only [Nat.mod_eq_of_lt hr] using rem

theorem grid_defects {p b t r : ℕ} (hp : 0<p) (hr : r<b) (room : t+b≤p*b) :
    defects p b t (grid b (p*b+t) r)=(range b).erase r := by
  classical
  have width : (p-1)*b+b=p*b := by
    conv_rhs => rw [show p=(p-1)+1 by omega,Nat.add_mul,Nat.one_mul]
  let z:=(p-1)*b+r
  have rem : z%b=r := by simp [z,Nat.add_mod,Nat.mod_eq_of_lt hr]
  have mid : Centered p b t (grid b (p*b+t) r) r := by
    have bounds : t≤z ∧ z<p*b := by dsimp [z];omega
    exact ⟨z,mem_filter.mpr ⟨mem_range.mpr (by omega),rem⟩,rem,bounds⟩
  ext c
  rw [mem_defects,mem_erase,mem_range]
  constructor
  · rintro ⟨cb,fail⟩
    refine ⟨?_,cb⟩
    intro eq
    subst c
    exact fail (Or.inl mid)
  · rintro ⟨different,cb⟩
    refine ⟨cb,?_⟩
    rintro (⟨x,hx,xc,_,_⟩|⟨x,hx,_,_,_,_,_,xc,_,_⟩)
    all_goals exact different (xc.symm.trans (mem_filter.mp hx).2)

theorem all_of_grid_step {p b t r : ℕ} (prime : b.Prime) (bp : b≤p) (one : p<2*b)
    (hr : r<b) (maxStep : p*b+t≤(p-1)*(p+1)) (J : Finset ℕ)
    (single : HitsStep p b (p*b+t) (grid b (p*b+t) r∪J)) :
    HitsAll p (p*b+t) (grid b (p*b+t) r∪J) := by
  intro d hd
  by_cases same : d=b
  · simpa only [same] using single
  by_cases real : d≤p
  · have nodiv : ¬ b∣d := by
      rintro ⟨q,hq⟩
      rcases q with _|q
      · simp_all
      rcases q with _|q
      · simp_all
      · have big:=Nat.mul_le_mul_left b (show 2≤q+1+1 by omega)
        omega
    have covers:=coprime_grid (N:=p*b+t) prime.pos bp hr (prime.coprime_iff_not_dvd.mpr nodiv).symm
    intro a fits
    obtain ⟨i,hi,ok⟩:=covers a fits
    exact ⟨i,hi,mem_union_left _ ok⟩
  · intro a fits
    have far:=Nat.mul_le_mul_left (p-1) (show p+1≤d by omega)
    omega

theorem sharp_grid_all_steps {p b t r : ℕ} (prime : b.Prime) (bp : b≤p) (one : p<2*b)
    (hr : r<b) (room : t+b≤p*b) (maxStep : p*b+t≤(p-1)*(p+1)) :
    IsLeast {n : ℕ | ∃ J : Finset ℕ,Disjoint (grid b (p*b+t) r) J ∧ J⊆range (p*b+t) ∧
      J.card=n ∧ HitsAll p (p*b+t) (grid b (p*b+t) r∪J)} (b-1) := by
  classical
  have hp : 0<p:=prime.pos.trans_le bp
  have num : (defects p b t (grid b (p*b+t) r)).card=b-1 := by
    rw [grid_defects hp hr room,card_erase_of_mem (mem_range.mpr hr),card_range]
  have best:=sharp_additive_defect hp prime.pos room (grid b (p*b+t) r)
  rw [num] at best
  obtain ⟨J,disj,sub,sz,single⟩:=best.1
  constructor
  · exact ⟨J,disj,sub,sz,all_of_grid_step prime bp one hr maxStep J single⟩
  · rintro n ⟨J,disj,sub,rfl,full⟩
    exact best.2 ⟨J,disj,sub,rfl,full b prime.pos⟩

#print axioms coprime_grid
#print axioms sharp_grid_all_steps
end Erdos142StepFringes
