import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A necessary imbalance in the pair counts of a 31-element set modulo 101

If no sum has six representations by unordered unequal marked pairs, at
least one sum has at most one. The difference-side integer energy bound
and the endpoints on the sum side are both sharp before the mass congruence.
The preliminary double-counting identities are shared with Centros101.
-/
namespace Erdos142Centres31
open scoped BigOperators
set_option maxRecDepth 12000
private abbrev G := ZMod 101
private abbrev P := G × G

private def freq (U : Finset P) (f : P → G) (z : G) := (U.filter (fun p => f p=z)).card

private theorem mass (U : Finset P) (f : P → G) : (∑ z, freq U f z)=U.card := by
  simp [freq,Finset.sum_card_fiberwise_eq_card_filter]

private def collisions (U : Finset P) (f : P → G) :=
  (U ×ˢ U).filter (fun q => f q.1=f q.2)

private theorem second_moment (U : Finset P) (f : P → G) :
    (∑ z, (freq U f z)^2) = (collisions U f).card := by
  have each (z : G) : (freq U f z)^2 =
      ((collisions U f).filter (fun q => f q.1=z)).card := by
    rw [pow_two,freq,← Finset.card_product]
    congr 1
    ext q
    simp only [collisions,Finset.mem_product,Finset.mem_filter]
    aesop
  simp_rw [each]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private def plus (p : P) := p.1+p.2
private def minus (p : P) := p.1-p.2
private def swap (q : P × P) : P × P := ((q.1.1,q.2.2),(q.2.1,q.1.2))

private theorem same_energy (A : Finset G) :
    (∑ z, (freq (A ×ˢ A) plus z)^2) = ∑ z, (freq (A ×ˢ A) minus z)^2 := by
  rw [second_moment,second_moment]
  have toMinus (q : P × P) (h : q∈collisions (A ×ˢ A) plus) :
      swap q ∈collisions (A ×ˢ A) minus := by
    rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩
    obtain ⟨hAB,hCD⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hAB
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hCD
    have eq : a+b=c+d := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hd⟩,Finset.mem_product.mpr ⟨hc,hb⟩⟩,
      sub_eq_sub_iff_add_eq_add.mpr eq⟩
  apply Finset.card_bij (fun q _ => swap q) toMinus
  · intro q _ t _ eq
    exact congrArg swap eq
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    refine ⟨((a,d),(c,b)),?_,rfl⟩
    obtain ⟨hAB,hCD⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hAB
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hCD
    have eq : a-b=c-d := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hd⟩,Finset.mem_product.mpr ⟨hc,hb⟩⟩,
      sub_eq_sub_iff_add_eq_add.mp eq⟩

private theorem energy_lower (A : Finset G) (size : A.card=31) :
    9631 ≤ ∑ z, (freq (A ×ˢ A) plus z)^2 := by
  rw [same_energy]
  let U := A ×ˢ A
  have all : U.card=961 := by simp [U,size]
  change 9631 ≤ ∑ z, (freq U minus z)^2
  have at0 : freq U minus 0=31 := by
    have eq : U.filter (fun p => minus p=0)=A.diag := by
      rw [Finset.diag_eq_filter]
      apply Finset.filter_congr
      intro p _
      exact sub_eq_zero
    rw [freq,eq,Finset.diag_card,size]
  let nonzero := (Finset.univ : Finset G).erase 0
  have cnt : nonzero.card=100 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  have sumD : (∑ z ∈ nonzero, freq U minus z)+31=961 := by
    rw [← at0,Finset.sum_erase_add _ _ (Finset.mem_univ _),mass,all]
  have sumSq : (∑ z ∈ nonzero, (freq U minus z)^2) + 31^2 = ∑ z, (freq U minus z)^2 := by
    rw [← at0,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have single (n : ℕ) : 19*n≤n^2+90 := by
    by_cases low : n ≤ 9
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ n by omega)
      nlinarith
  have lb := Finset.sum_le_sum (s:=nonzero) (fun z _ => single (freq U minus z))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,cnt,
    nsmul_eq_mul,Nat.cast_ofNat] at lb
  omega

def pairCount (A : Finset (ZMod 101)) (z : ZMod 101) : ℕ :=
  ((A.offDiag.filter (fun p => p.1+p.2=z)).filter (fun p => p.1.val<p.2.val)).card

private theorem twice (A : Finset G) (z : G) : freq A.offDiag plus z = 2 * pairCount A z := by
  let Q := A.offDiag.filter (fun p => p.1+p.2=z)
  let forward (p : P) := p.1.val<p.2.val
  have flipped {p : P} (hp : p∈Q) : p.swap∈Q := by
    obtain ⟨hd,eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2,ne⟩ := Finset.mem_offDiag.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2,h1,ne.symm⟩,by
      change p.2+p.1=z
      rwa [add_comm]⟩
  have distinct {p : P} (hp : p∈Q) : p.1.val≠p.2.val :=
    fun h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2 ((ZMod.val_injective 101) h)
  have split := Q.card_filter_add_card_filter_not forward
  have equal : (Q.filter forward).card=(Q.filter (fun p => ¬forward p)).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p h
      obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨flipped hp,not_lt_of_ge (le_of_lt hlt)⟩
    · intro p _ q _ eq
      exact congrArg Prod.swap eq
    · intro p h
      obtain ⟨hp,hge⟩ := Finset.mem_filter.mp h
      have ne := distinct hp
      change ¬p.1.val<p.2.val at hge
      exact ⟨p.swap,Finset.mem_filter.mpr ⟨flipped hp,by change p.2.val<p.1.val; omega⟩,rfl⟩
  change Q.card = 2*(Q.filter forward).card
  rw [← equal] at split
  exact split.symm.trans (two_mul _).symm

theorem five_pairs (A : Finset (ZMod 101)) (size : A.card=31) :
    ∃ z, 5 ≤ pairCount A z := by
  by_contra! cap
  have each (z : G) : freq A.offDiag plus z ≤ 8 := by
    rw [twice]
    have := cap z
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => each z)
  simp [mass,Finset.offDiag_card,size,ZMod.card] at total

private theorem point_bound (d o : ℕ) (di : d ≤ 1) (lo : 4 ≤ o) (hi : o ≤ 10) :
    (d+o)^2+40 ≤ 14*o+21*d := by
  interval_cases d <;> interval_cases o <;> decide

private theorem inside_bound (d o : ℕ) (di : d ≤ 1) (lo : 5 ≤ o) (hi : o ≤ 9) :
    (d+o)^2+40+1 ≤ 14*o+21*d := by
  interval_cases d <;> interval_cases o <;> decide

theorem sparse_or_six (A : Finset (ZMod 101)) (size : A.card=31) :
    (∃ z, pairCount A z ≤ 1) ∨ (∃ z, 6 ≤ pairCount A z) := by
  by_contra! bounds
  let U := A ×ˢ A
  have diag (z : G) : freq A.diag plus z ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
    obtain ⟨hab,e⟩ := Finset.mem_filter.mp hab
    obtain ⟨hcd,f⟩ := Finset.mem_filter.mp hcd
    have ab : a=b := (Finset.mem_diag.mp hab).2
    have cd : c=d := (Finset.mem_diag.mp hcd).2
    subst b
    subst d
    have double (x : G) : 51*(x+x)=x := by
      rw [←two_mul,←mul_assoc,show (51:G)*2=1 by decide,one_mul]
    have e' : a+a=c+c := e.trans f.symm
    have eq : a=c := by rw [← double a,← double c,e']
    exact Prod.ext eq eq
  have decomposition (z : G) : freq U plus z = freq A.diag plus z + freq A.offDiag plus z := by
    unfold freq
    rw [show U=A.diag ∪ A.offDiag by exact A.diag_union_offDiag.symm,
      Finset.filter_union,Finset.card_union_of_disjoint]
    exact A.disjoint_diag_offDiag.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have offMass : (∑ z, freq A.offDiag plus z) = 930 := by
    rw [mass,Finset.offDiag_card,size]
  have interior : ∃ z, freq A.offDiag plus z ≠ 4 ∧ freq A.offDiag plus z ≠ 10 := by
    by_contra! only
    have each (z : G) : freq A.offDiag plus z = 4 + (if freq A.offDiag plus z=10 then 1 else 0)*6 := by
      by_cases h : freq A.offDiag plus z=10
      · simp [h]
      · simp only [if_neg h,zero_mul,Nat.add_zero]
        by_contra h4
        exact h (only z h4)
    have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => each z)
    simp only [offMass,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat] at e
    omega
  obtain ⟨z₀,low,high⟩ := interior
  have point (z : G) : (freq U plus z)^2+40+(if z=z₀ then 1 else 0) ≤
      14*freq A.offDiag plus z + 21*freq A.diag plus z := by
    rw [decomposition]
    have t := twice A z
    have l := bounds.1 z
    have h := bounds.2 z
    by_cases atPoint : z=z₀
    · subst z
      simpa using inside_bound (freq A.diag plus z₀)
        (freq A.offDiag plus z₀) (diag z₀) (by omega) (by omega)
    · simp only [if_neg atPoint,Nat.add_zero]
      exact point_bound _ _ (diag _) (by omega) (by omega)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => point z)
  simp [Finset.sum_add_distrib,←Finset.mul_sum,mass,Finset.offDiag_card,size,ZMod.card] at upper
  have lower := energy_lower A size
  change 9631 ≤ ∑ z, (freq U plus z)^2 at lower
  omega

#print axioms five_pairs
#print axioms sparse_or_six
end Erdos142Centres31
