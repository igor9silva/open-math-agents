import ColisoesEntreDuasLinhas

/-! A pair of constant runs of different columns produces a divisor witness
for every moderately large step up to the shorter run length. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 1900000

theorem shift_representative {p d : ℕ} (prime : p.Prime) (dp : 0 < d) (small : d < p)
    (b g : ℕ) : ∃ α,α < d ∧ α*p+b ≡ g [MOD d] := by
  let : NeZero d := ⟨dp.ne'⟩
  have cop := prime.coprime_iff_not_dvd.mpr (fun h => small.not_ge (Nat.le_of_dvd dp h))
  let z : ZMod d := ((g:ZMod d)-b)*(p:ZMod d)⁻¹
  refine ⟨z.val,z.val_lt,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have inv := ZMod.coe_mul_inv_eq_one p cop
  dsimp only [z]; rw [mul_assoc,mul_comm (p:ZMod d)⁻¹,inv,mul_one,sub_add_cancel]

def collisionSteps (p s b g : ℕ) := (range (s+1)).biUnion (fun z => (gap (z*p+b) g).divisors)

theorem gap_location {p s b g z : ℕ} (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p)
    (distinct : b ≠ g) (sp : s ≤ p) (zs : z ≤ s) : gap (z*p+b) g∈Icc 1 (2*p^2) := by
  have neq : z*p+b ≠ g := by
    by_cases zz : z=0
    · simpa [zz] using distinct
    · have zpos := Nat.mul_le_mul_right p (show 1 ≤ z by omega)
      simp only [one_mul] at zpos;omega
  have cap := Nat.mul_le_mul_right p (zs.trans sp)
  have upper : z*p+b ≤ 2*p^2 := by nlinarith only [cap,bp,Nat.le_mul_self p]
  have gcap : g ≤ 2*p^2 := by nlinarith only [gp,Nat.le_mul_self p]
  unfold gap;split <;> apply mem_Icc.mpr <;> omega

theorem collision_count {p s b g : ℕ} (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p)
    (distinct : b ≠ g) (sp : s ≤ p) : (collisionSteps p s b g).card ≤ (s+1)*divisorBound (2*p^2) := by
  have each (z : ℕ) (hz : z∈range (s+1)) : (gap (z*p+b) g).divisors.card ≤ divisorBound (2*p^2) :=
    Finset.le_sup (f:=fun v : ℕ => v.divisors.card) (gap_location bl bp gl gp distinct sp (by have := mem_range.mp hz;omega))
  simpa [collisionSteps] using (Finset.card_biUnion_le.trans (sum_le_sum each))

theorem collision_mem {p d s z b g : ℕ} (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p)
    (distinct : b ≠ g) (sp : s ≤ p) (zs : z ≤ s) (rel : z*p+b ≡ g [MOD d]) : d∈collisionSteps p s b g := by
  have loc := (mem_Icc.mp (gap_location bl bp gl gp distinct sp zs)).1
  have div : d ∣ gap (z*p+b) g := by
    by_cases h : z*p+b ≤ g
    · simpa only [gap,if_pos h] using rel.dvd'
    · simpa only [gap,if_neg h] using rel.symm.dvd'
  exact mem_biUnion.mpr ⟨z,mem_range.mpr (by omega),Nat.mem_divisors.mpr ⟨div,by omega⟩⟩

theorem two_band_cover {p N R u A B e J b g : ℕ} {H : Finset ℕ}
    (prime : p.Prime) (Rp : R < p) (fits : R*p ≤ N) (last : u+A+e+B ≤ R)
    (hit : hits p N H) (budget : H.card ≤ R+J)
    (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p) (distinct : b ≠ g)
    (left : ∀ i,i < A → (u+i)*p+b∈H) (right : ∀ i,i < B → (u+A+e+i)*p+g∈H) :
    Icc (4*(e+J+3)) (min A B) ⊆ collisionSteps p (e+J) b g ∪ collisionSteps p (e+J) g b := by
  classical
  let low := 4*(e+J+3)
  let s := e+J
  change Icc low (min A B) ⊆ collisionSteps p s b g ∪ collisionSteps p s g b
  intro d hd
  obtain ⟨lo,high⟩ := mem_Icc.mp hd
  have dA := high.trans (min_le_left ..)
  have dB := high.trans (min_le_right ..)
  have sp : s ≤ p := by dsimp only [s,low] at *;omega
  have dp : 0 < d := by dsimp only [low] at lo;omega
  obtain ⟨α,αd,rel⟩ := shift_representative prime dp (by omega) b g
  let L := (d-e)/2
  let start := u+(A-L)
  have width : e+J < L ∧ e+J < d-L ∧ L ≤ A ∧ L+e ≤ d := by dsimp [L,low] at *;omega
  have eq : start+L=u+A := by dsimp [start];omega
  have short := short_shift (p:=p) (start:=start) (R:=R) (d:=d) (L:=L) (e:=e) (J:=J)
    prime.pos dp (by omega) fits hit budget bl bp gl gp width.1 width.2.1 αd rel (by
      intro r rL;rw [show start+r=u+(A-L+r) by dsimp [start];omega];exact left _ (by omega)) (by
      intro t tL td;rw [show start+t=u+A+e+(t-(L+e)) by omega];exact right _ (by omega))
  rcases short with small|small
  · exact mem_union_left _ (collision_mem bl bp gl gp distinct sp small rel)
  · have reflected : (d-α)*p+g ≡ b [MOD d] := by
      have shift := rel.symm.add_left ((d-α)*p)
      have eq' : (d-α)*p+(α*p+b)=d*p+b := by rw [←Nat.add_assoc,←Nat.add_mul];congr 2;omega
      rw [eq'] at shift
      exact shift.trans (by simp [Nat.ModEq,Nat.add_mod])
    exact mem_union_right _ (collision_mem gl gp bl bp distinct.symm sp small reflected)

/-- `A` left rows and `B` right rows separated by `e` rows, with a total
excess allowance of `J` holes, cannot both be long at different columns. -/
theorem shorter_run_bound {p N R u A B e J b g : ℕ} {H : Finset ℕ}
    (prime : p.Prime) (Rp : R < p) (fits : R*p ≤ N) (last : u+A+e+B ≤ R)
    (hit : hits p N H) (budget : H.card ≤ R+J)
    (bl : 1 ≤ b) (bp : b ≤ p) (gl : 1 ≤ g) (gp : g ≤ p) (distinct : b ≠ g)
    (left : ∀ i,i < A → (u+i)*p+b∈H) (right : ∀ i,i < B → (u+A+e+i)*p+g∈H) :
    min A B ≤ 4*(e+J+3)+2*(e+J+1)*divisorBound (2*p^2) := by
  classical
  let low := 4*(e+J+3)
  let s := e+J
  by_cases empty : min A B < low
  · dsimp only [low] at empty;omega
  have sp : s ≤ p := by dsimp only [s,low] at *;omega
  have cover := two_band_cover prime Rp fits last hit budget bl bp gl gp distinct left right
  change Icc low (min A B) ⊆ collisionSteps p s b g ∪ collisionSteps p s g b at cover
  have counts := (card_le_card cover).trans (card_union_le ..)
  have a := collision_count bl bp gl gp distinct sp
  have b' := collision_count gl gp bl bp distinct.symm sp
  rw [Nat.card_Icc] at counts
  dsimp only [s,low] at *
  rw [show 2*(e+J+1)*divisorBound (2*p^2)=(e+J+1)*divisorBound (2*p^2)+(e+J+1)*divisorBound (2*p^2) by ring]
  omega

#print axioms shorter_run_bound
end Erdos142PrimeRigidity
