import IncidenciaSomaProduto
import EmparelhamentoParcial

namespace Erdos142ColumnMatching
open Finset Erdos142SumProductIncidence
set_option maxHeartbeats 1800000

def shared (p Q h u b : ℕ) : Prop := ∃ a,1 ≤ a ∧ a ≤ 2*h ∧
    (b:ZMod p) = -((a:ZMod p)*Q*u)
def single (p j d b : ℕ) : Prop := ∃ l,1 ≤ l ∧ l ≤ p-1-j/d ∧
    (b:ZMod p) = -((l:ZMod p)*d)

theorem natural_injective {p a b : ℕ} (ha : a < p) (hb : b < p)
    (eq : (a:ZMod p)=(b:ZMod p)) : a=b := by
  have z := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using z

theorem nonzero {p a : ℕ} (pos : 0 < a) (small : a < p) : (a:ZMod p)≠0 := by
  intro eq
  have same := natural_injective small (by omega : 0 < p) (by simpa using eq)
  omega

theorem empty_shared {p Q h : ℕ} (prime : p.Prime) (Q1 : 0 < Q) (Qp : Q < p)
    (hp : h < p) (U B : Finset ℕ)
    (units : ∀ u∈U,0 < u ∧ u < p) (bound : ∀ b∈B,b < p)
    (no : ∀ u∈U,∀ b∈B,¬shared p Q h u b) : U.card*B.card*h^2 ≤ p^3 := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  let x (u : ℕ) : ZMod p := -((Q:ZMod p)*u)⁻¹
  let cast (b : ℕ) : ZMod p := b
  let H := Icc 1 h
  have q0 := nonzero Q1 Qp
  have cardU : (U.image x).card=U.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have equal := inv_inj.mp (neg_inj.mp eq)
    apply natural_injective (units a ha).2 (units b hb).2
    exact mul_left_cancel₀ q0 equal
  have cardB : (B.image cast).card=B.card := card_image_of_injOn
    (fun a ha b hb eq => natural_injective (bound a ha) (bound b hb) eq)
  have cardH : (H.image cast).card=h := by
    rw [card_image_of_injOn]; simp [H]
    intro a ha b hb eq
    exact natural_injective ((mem_Icc.mp ha).2.trans_lt hp) ((mem_Icc.mp hb).2.trans_lt hp) eq
  have inc := no_sum_product (U.image x) (B.image cast) (H.image cast) (by
    intro xc hxc bc hbc a ha z hz eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hxc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hbc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have ib := mem_Icc.mp hi
    have jb := mem_Icc.mp hj
    apply no u hu b hb
    refine ⟨i+j,by omega,by omega,?_⟩
    have u0 := nonzero (units u hu).1 (units u hu).2
    change -((Q:ZMod p)*u)⁻¹*(b:ZMod p)=(i:ZMod p)+j at eq
    push_cast
    field_simp [q0,u0] at eq
    linear_combination -eq)
  simpa only [cardU,cardB,cardH] using inc

theorem empty_single {p j d : ℕ} (prime : p.Prime) (jp : j < p) (d1 : 0 < d) (dp : d < p)
    (B : Finset ℕ) (fit : ∀ b∈B,0 < b ∧ b < p)
    (no : ∀ b∈B,¬single p j d b) : B.card ≤ j/d := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  let coef (b : ℕ) : ZMod p := -(b:ZMod p)/(d:ZMod p)
  let idx (b : ℕ) := (coef b).val
  have d0 := nonzero d1 dp
  have invert (b : ℕ) : (b:ZMod p) = -((idx b:ZMod p)*d) := by
    dsimp [idx,coef]; rw [ZMod.natCast_zmod_val]; field_simp
  have inject : Set.InjOn idx (B:Set ℕ) := by
    intro a ha b hb eq
    apply natural_injective (fit a ha).2 (fit b hb).2
    rw [invert a,eq,←invert b]
  have count : (B.image idx).card=B.card := card_image_of_injOn inject
  have sub : B.image idx ⊆ Icc (p-j/d) (p-1) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have lt_ : idx b < p := ZMod.val_lt _
    have positive : 0 < idx b := by
      have bz := nonzero (fit b hb).1 (fit b hb).2
      have ne : coef b≠0 := div_ne_zero (neg_ne_zero.mpr bz) d0
      exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ne)
    have must := no b hb
    have forbid : ¬idx b ≤ p-1-j/d := fun cap => must ⟨idx b,positive,cap,invert b⟩
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have raw := card_le_card sub
  have dle := Nat.div_le_self j d
  rw [count,Nat.card_Icc,show p-1+1=p by omega] at raw
  rwa [Nat.sub_sub_self (dle.trans jp.le)] at raw

#print axioms empty_shared
#print axioms empty_single
end Erdos142ColumnMatching
