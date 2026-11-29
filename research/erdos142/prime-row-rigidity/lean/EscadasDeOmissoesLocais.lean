import CriterioLocalDasLinhas
import DuasEscalasDeLinhas

/-! A monotone staircase with jumps divisible by lcm(1,...,L) can be
superimposed on any admissible affine row trace. A single jump already
produces a nonaffine local extremizer, improving the finite size condition
in the binary construction of 555tery's logarithmic obstruction. -/
namespace Erdos142LocalRows
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Seven
set_option maxHeartbeats 2300000

def stair (p q M : ℕ) (level : ℕ → ℕ) (i : ℕ) := p-(i*q+M*level i)

theorem staircase_hits {p L q b M : ℕ} {level : ℕ → ℕ} (lp : L < p) (line : q+b=p)
    (all_ : ∀ d,0 < d → d ≤ L → d∣M) (cop : ∀ d,0 < d → d ≤ L → d.Coprime b)
    (mon : ∀ i k,i ≤ k → k < L → level i ≤ level k)
    (fit : ∀ i,i < L → i*q+M*level i < p) :
    hits p (L*p) (holes p L (stair p q M level)) := by
  let c:=stair p q M level
  let y (i : ℕ) := i*p+c i
  have col (i : ℕ) (hi : i < L) : 1 ≤ c i ∧ c i ≤ p := by
    have bound := fit i hi;dsimp only [c,stair];omega
  have loc (i d : ℕ) (hi : i < L) (dp : 0 < d) (dL : d ≤ L) : y i ≡ p+i*b [MOD d] := by
    have bound := fit i hi
    have mul := congrArg (i*·) line
    rw [Nat.mul_add] at mul
    have eq : y i+M*level i=p+i*b := by dsimp only [y,c,stair];omega
    rw [←eq]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (all_ d dp dL) _)).symm
  apply local_hitting lp col
  · intro i k ik kl
    have rise := Nat.mul_le_mul_left M (mon i k ik kl)
    have drift := Nat.mul_le_mul_right q ik
    dsimp only [c,stair];omega
  · intro d dp dL
    let image_ := (range d).image (fun i => (y i)%d)
    have inside : image_⊆range d := by
      intro r hr;obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ dp)
    apply eq_of_subset_of_card_le inside
    change _ ≤ ((range d).image (fun i => (y i)%d)).card
    rw [card_image_of_injOn]
    intro i hi k hk eq
    have il := mem_range.mp hi
    have kl := mem_range.mp hk
    have same : y i ≡ y k [MOD d] := eq
    have both := ((loc i d (by omega) dp dL).symm.trans same).trans (loc k d (by omega) dp dL)
    have products := Nat.ModEq.add_left_cancel' p both
    exact (Nat.ModEq.cancel_right_of_coprime (cop d dp dL) products).eq_of_lt_of_lt il kl
  · intro i d dp il
    have dL : d ≤ L := by omega
    have mod_ : p+i*b ≡ p+(i+d)*b [MOD d] := by simp [Nat.ModEq,Nat.add_mul,Nat.add_mod]
    exact ((loc i d (by omega) dp dL).trans mod_).trans (loc (i+d) d il dp dL).symm

theorem extremal_local {p L : ℕ} {c : ℕ → ℕ} (pk : 1 < p)
    (col : ∀ i,i < L → 1 ≤ c i ∧ c i ≤ p) (hit : hits p (L*p) (holes p L c)) :
    r p (L*p)=L*(p-1) := by
  let H:=holes p L c
  have Hcard : H.card=L := by
    dsimp only [H,holes];rw [card_image_of_injOn,card_range]
    intro i hi k hk eq
    have il := col i (mem_range.mp hi)
    have kl := col k (mem_range.mp hk)
    have comp := congrArg (row p) eq
    rwa [fixed_row (by omega) il.1 il.2,fixed_row (by omega) kl.1 kl.2] at comp
  have fit : H⊆Icc 1 (L*p) := by
    intro y hy;obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have il := mem_range.mp hi
    have bound := col i il
    have room := Nat.mul_le_mul_right p (show i+1 ≤ L by omega)
    rw [Nat.succ_mul] at room
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  let S:=Icc 1 (L*p) \ H
  have free : Set.IsAPOfLengthFree (S:Set ℕ) p := by
    apply (free_iff pk _).mpr
    intro a d dp all_
    have first_ := (mem_Icc.mp (mem_sdiff.mp (all_ 0 (by omega))).1).1
    have last_ := (mem_Icc.mp (mem_sdiff.mp (all_ (p-1) (by omega))).1).2
    obtain ⟨i,ip,inh⟩ := hit (a,d) ⟨by simpa using first_,dp,last_⟩
    exact (mem_sdiff.mp (all_ i ip)).2 inh
  have card := card_sdiff_add_card_eq_card fit
  change S.card+H.card=(Icc 1 (L*p)).card at card
  rw [Hcard,Nat.card_Icc] at card
  have lower := ProgressionProduct.card_le_maxCard (S:=S) sdiff_subset free
  change S.card ≤ r p (L*p) at lower
  have upper_ : r p (L*p) ≤ L*p-L := by
    apply upper pk
    intro D meets _
    have need := window_minimum (v:=0) (k:=L) (by omega : 0 < p) meets (by simp)
    exact need.trans (card_le_card inter_subset_left)
  have dim := congrArg (L*·) (show p-1+1=p by omega)
  rw [Nat.mul_add,Nat.mul_one] at dim;omega

theorem single_jump {p L : ℕ} (prime : p.Prime) (lp : L < p) (len : 3 ≤ L)
    (room : Nat.lcmUpto L < p) :
    ∃ c : ℕ → ℕ,(∀ i,i < L → 1 ≤ c i ∧ c i ≤ p) ∧ hits p (L*p) (holes p L c) ∧
      c 0=c 1 ∧ c 2 < c 1 ∧ r p (L*p)=L*(p-1) := by
  let M:=Nat.lcmUpto L
  let level (i : ℕ) := if i < 2 then 0 else 1
  let c:=stair p 0 M level
  have pos : 0 < M := Nat.lcmUpto_pos L
  have gate (i : ℕ) (hi : i < L) : i*0+M*level i < p := by
    have pp := prime.pos
    dsimp only [level];split <;> simp_all [M]
  have col (i : ℕ) (hi : i < L) : 1 ≤ c i ∧ c i ≤ p := by have lim := gate i hi;dsimp only [c,stair];omega
  have hits_ : hits p (L*p) (holes p L c) := by
    apply staircase_hits (q:=0) (b:=p) lp (by simp) _ _ _ gate
    · intro d dp dL;exact Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨dp,dL⟩)
    · intro d dp dL;exact (prime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd dp h).not_gt (by omega))).symm
    · intro i k ik kl;dsimp only [level];split_ifs <;> omega
  refine ⟨c,col,hits_,by simp [c,stair,level],?_,extremal_local prime.one_lt col hits_⟩
  change M < p at room
  simp [c,stair,level];omega

#print axioms staircase_hits
#print axioms single_jump
end Erdos142LocalRows
