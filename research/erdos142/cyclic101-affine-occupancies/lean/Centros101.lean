import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A necessary symmetric core for a 32-set modulo 101
Count additive quadruples once by sums and once by differences.
-/
namespace Erdos142Centres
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

private theorem energy_lower (A : Finset G) (size : A.card=32) :
    10864 ≤ ∑ z, (freq (A ×ˢ A) plus z)^2 := by
  rw [same_energy]
  let U := A ×ˢ A
  have all : U.card=1024 := by simp [U,size]
  change 10864 ≤ ∑ z, (freq U minus z)^2
  have at0 : freq U minus 0=32 := by
    have eq : U.filter (fun p => minus p=0)=A.diag := by
      rw [Finset.diag_eq_filter]
      apply Finset.filter_congr
      intro p _
      exact sub_eq_zero
    rw [freq,eq,Finset.diag_card,size]
  let nonzero := (Finset.univ : Finset G).erase 0
  have cnt : nonzero.card=100 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  have sumD : (∑ z ∈ nonzero, freq U minus z)+32=1024 := by
    rw [← at0,Finset.sum_erase_add _ _ (Finset.mem_univ _),mass,all]
  have sumSq : (∑ z ∈ nonzero, (freq U minus z)^2) + 32^2 = ∑ z, (freq U minus z)^2 := by
    rw [← at0,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have single (n : ℕ) : 20*n≤n^2+100 := by
    zify
    nlinarith [sq_nonneg ((n:ℤ)-10)]
  have lb := Finset.sum_le_sum (s:=nonzero) (fun z _ => single (freq U minus z))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,cnt,
    nsmul_eq_mul,Nat.cast_ofNat] at lb
  omega

private theorem local_square (d o : ℕ) (diag : d≤1) (off : o≤12) :
    (d+o)^2 ≤ 10*(d+o)+11*d+(if 10<o then 28 else 0) := by
  interval_cases d <;> interval_cases o <;> decide

/-- If every sum occurs in at most six unordered unequal pairs, then at least
ten distinct sums each have six such pairs. The formal counts below use both orders. -/
theorem many_six_pair_centres (A : Finset (ZMod 101)) (size : A.card=32)
    (cap : ∀ z : ZMod 101, (A.offDiag.filter (fun p => p.1+p.2=z)).card ≤ 12) :
    10 ≤ (Finset.univ.filter (fun z : ZMod 101 =>
        10 < (A.offDiag.filter (fun p => p.1+p.2=z)).card)).card := by
  let U := A ×ˢ A
  have all : U.card=1024 := by simp [U,size]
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
  have point (z : G) : (freq U plus z)^2 ≤ 10*freq U plus z + 11*freq A.diag plus z +
      (if 10<freq A.offDiag plus z then 1 else 0)*28 := by
    rw [decomposition z]
    have e (o : ℕ) : (if 10<o then 1 else 0)*28 = (if 10<o then 28 else 0) := by
      by_cases h : 10<o <;> simp [h]
    rw [e]
    exact local_square _ _ (diag z) (cap z)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => point z)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.card_filter,
    mass,all,Finset.diag_card,size] at upper
  have lower : 10864 ≤ ∑ z, (freq U plus z)^2 := energy_lower A size
  change 10 ≤ (Finset.univ.filter (fun z : G => 10<freq A.offDiag plus z)).card
  omega

/-- More than ten ordered unequal pairs have the same sum. -/
theorem common_sum (A : Finset (ZMod 101)) (size : A.card=32) :
    ∃ z : ZMod 101, 10 < (A.offDiag.filter (fun p => p.1+p.2=z)).card := by
  by_contra! capped
  have many := many_six_pair_centres A size (fun z => (capped z).trans (by decide))
  have empty : (Finset.univ.filter (fun z : ZMod 101 =>
      10 < (A.offDiag.filter (fun p => p.1+p.2=z)).card)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun z _ => not_lt.mpr (capped z))
  rw [empty,Finset.card_empty] at many
  omega

/-- Six unordered opposite pairs, oriented by their unique representatives in [0,100]. -/
theorem six_opposite_pairs (A : Finset (ZMod 101)) (size : A.card=32) :
    ∃ c : ZMod 101, 6 ≤ (A.offDiag.filter (fun p =>
      p.1+p.2=c+c ∧ p.1.val<p.2.val)).card := by
  obtain ⟨z,large⟩ := common_sum A size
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
  let c : G := 51*z
  have center : c+c=z := by
    change 51*z+51*z=z
    rw [← add_mul,show (51:G)+51=1 by decide,one_mul]
  refine ⟨c,?_⟩
  rw [center]
  have hcard : 6≤(Q.filter forward).card := by
    change 10<Q.card at large
    rw [← equal] at split
    omega
  simpa only [Q,forward,Finset.filter_filter] using hcard

#print axioms many_six_pair_centres
#print axioms common_sum
#print axioms six_opposite_pairs
end Erdos142Centres
