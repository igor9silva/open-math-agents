import ContagemDasDuasColunas

/-! The lower-bound coloring from Landman, Robertson and Culver, in the
near-diagonal range k=p+2 with at most p colors. Reflection fixes the
middle residue 2 on the interval of length r*p+3. -/
namespace Erdos142NearDiagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
open Erdos142Composite Erdos142CompositeExtremal Erdos142MixedPlateau
set_option maxHeartbeats 3000000

def column (p colors : ℕ) := (Icc 1 (colors-1)).image (fun h => 2+h*p)

theorem column_mem {p colors h : ℕ} (hi : 1 ≤ h) (hc : h<colors) : 2+h*p∈column p colors :=
  mem_image.mpr ⟨h,mem_Icc.mpr ⟨hi,by omega⟩,rfl⟩

theorem column_valid {p colors : ℕ} (prime : p.Prime) (p3 : 3 ≤ p) (lo : 2 ≤ colors) (cp : colors ≤ p) :
    column p colors⊆Icc 1 (colors*p+3) ∧ (column p colors).card=colors-1 ∧
    hits (p+2) (colors*p+3) (column p colors) := by
  refine ⟨?_,?_,?_⟩
  · intro x m;obtain ⟨h,hh,rfl⟩:=mem_image.mp m
    have cmp:=Nat.mul_le_mul_right p ((mem_Icc.mp hh).2.trans (Nat.sub_le colors 1))
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · unfold column
    rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_right prime.pos (Nat.add_left_cancel eq)
  rintro ⟨a,d⟩ ⟨a1,dp,last_⟩
  change 1 ≤ a at a1
  change 0<d at dp
  change a+(p+2-1)*d ≤ colors*p+3 at last_
  rw [show p+2-1=p+1 by omega,Nat.succ_mul] at last_
  have small : d<p := by
    by_contra! high
    have t:=Nat.mul_le_mul_left p high
    have s:=Nat.mul_le_mul_right p cp
    omega
  let inst : NeZero p:=⟨prime.ne_zero⟩
  let z:ZMod p:=((2:ZMod p)-(a+d))*(d:ZMod p)⁻¹
  have cop : d.Coprime p := (Nat.coprime_of_lt_prime dp.ne' small prime).symm
  have ident : z*d+((a+d:ℕ):ZMod p)=2 := by
    dsimp only [z];push_cast
    rw [mul_assoc,mul_comm (d:ZMod p)⁻¹,ZMod.coe_mul_inv_eq_one d cop,mul_one,sub_add_cancel]
  let i:=z.val+1
  let y:=a+i*d
  have zl:=z.val_lt
  have iy : 1 ≤ i ∧ i ≤ p := by dsimp only [i];omega
  have same : y%p=2%p := (ZMod.natCast_eq_natCast_iff ..).mp (by
    change ((a+(z.val+1)*d:ℕ):ZMod p)=((2:ℕ):ZMod p)
    push_cast;rw [ZMod.natCast_zmod_val];push_cast at ident;linear_combination ident)
  let h:=row p y
  have before:=Nat.mul_le_mul_right d iy.2
  have after:=Nat.mul_le_mul_right d iy.1
  rw [Nat.one_mul] at after
  have y1 : 1 ≤ y := by dsimp [y];omega
  have form:=index_in_column prime.pos (by decide : 1 ≤ 2) (by omega) y1 same
  change y=h*p+2 at form
  by_cases first : h=0
  · rw [first,Nat.zero_mul,Nat.zero_add] at form
    have ap : a=1 ∧ d=1 := by dsimp only [y] at form;omega
    refine ⟨p+1,by omega,?_⟩
    change a+(p+1)*d∈column p colors
    rw [ap.1,ap.2,Nat.mul_one,show 1+(p+1)=2+1*p by omega]
    exact column_mem (by decide) (by omega)
  by_cases center : h<colors
  · refine ⟨i,by omega,?_⟩
    change y∈column p colors
    rw [form,Nat.add_comm];exact column_mem (by omega) center
  have edge:=Nat.mul_le_mul_right p (show colors ≤ h by omega)
  have one : d=1 := by dsimp only [y] at form;omega
  have touch : a=2+(colors-1)*p := by
    have rowid:=congrArg (·*p) (Nat.sub_add_cancel (show 1 ≤ colors by omega))
    rw [Nat.add_mul,Nat.one_mul] at rowid
    dsimp only [y] at form
    rw [one,Nat.mul_one] at last_ before form
    omega
  refine ⟨0,by omega,?_⟩
  change a+0*d∈column p colors
  rw [Nat.zero_mul,Nat.add_zero,touch]
  exact column_mem (by omega) (by omega)

theorem landman_lower {p colors : ℕ} (prime : p.Prime) (p3 : 3 ≤ p) (lo : 2 ≤ colors) (cp : colors ≤ p) :
    colors*p+4 ≤ w₂ (p+2) colors := by
  obtain ⟨fit,card,hit⟩:=column_valid prime p3 lo cp
  exact mixed_gt_of_hit (by omega) fit hit (by omega)

#print axioms column_valid
#print axioms landman_lower
end Erdos142NearDiagonal
