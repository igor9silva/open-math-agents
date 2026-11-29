import EmparelhamentoDeAusencias
import CustoPeloMinimoMultiplo

/-! At least floor(v/p) holes lie in any v consecutive sites. After
reserving A specified holes in an interval of Ap sites, only j further
holes can be available there, including at either boundary of the grid. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2000000

def sliceH (H : Finset ℕ) (a b : ℕ) := H.filter (fun x => a < x ∧ x ≤ b)

theorem packed_slice {p N : ℕ} {H : Finset ℕ} (pp : 0 < p) (hit : hits p N H)
    (a q : ℕ) (fit : a+q*p ≤ N) : q ≤ (sliceH H a (a+q*p)).card := by
  classical
  induction q with
  | zero => omega
  | succ q ih =>
    rw [Nat.succ_mul] at fit ⊢
    have old := ih (by omega)
    obtain ⟨i,ip,hy⟩ := hit (a+q*p+1,1) (by
      change 1 ≤ a+q*p+1 ∧ 0 < 1 ∧ a+q*p+1+(p-1)*1 ≤ N
      simp only [Nat.mul_one];omega)
    let y := a+q*p+1+i
    have mem : y∈H := by simpa only [sites,Nat.mul_one,y] using hy
    have outside : y∉sliceH H a (a+q*p) := fun h => by
      have t := (mem_filter.mp h).2.2;dsimp only [y] at t;omega
    have sub : insert y (sliceH H a (a+q*p)) ⊆ sliceH H a (a+(q*p+p)) := by
      intro z hz;rcases mem_insert.mp hz with rfl|h
      · exact mem_filter.mpr ⟨mem,by dsimp only [y];omega,by dsimp only [y];omega⟩
      · obtain ⟨m,lo,hi⟩ := mem_filter.mp h;exact mem_filter.mpr ⟨m,lo,by omega⟩
    have size := card_le_card sub
    rw [card_insert_of_notMem outside] at size
    omega

theorem slice_cost {p N : ℕ} {H : Finset ℕ} (pp : 0 < p) (hit : hits p N H)
    {a b : ℕ} (ab : a ≤ b) (fits : b ≤ N) : (b-a)/p ≤ (sliceH H a b).card := by
  let q := (b-a)/p
  have qp : q*p ≤ b-a := Nat.div_mul_le_self _ _
  have old := packed_slice pp hit a q (by omega)
  apply old.trans (card_le_card ?_)
  intro y hy;obtain ⟨mem,lo,hi⟩ := mem_filter.mp hy;exact mem_filter.mpr ⟨mem,lo,by omega⟩

theorem slice_budget_rows {R p N A j v : ℕ} {H : Finset ℕ} (pp : 0 < p) (hit : hits p N H)
    (space : R*p ≤ N) (budget : H.card ≤ R+j-1) (fits : v+A*p ≤ N) (hj : 1 ≤ j)
    {anchors : Finset ℕ} (incl : anchors ⊆ sliceH H v (v+A*p)) (count : anchors.card=A) :
    (sliceH H v (v+A*p) \ anchors).card ≤ j := by
  classical
  let e := v+A*p
  let L := sliceH H 0 v
  let T := sliceH H e N
  let W := sliceH H v e
  have left := slice_cost pp hit (a:=0) (b:=v) (by omega) (by omega)
  rw [Nat.sub_zero] at left
  have right := slice_cost pp hit (a:=e) (b:=N) fits le_rfl
  have lw : Disjoint L W := by
    apply disjoint_left.mpr;intro x l w
    have h := (mem_filter.mp l).2.2;have h' := (mem_filter.mp w).2.1;omega
  have lt_ : Disjoint L T := by
    apply disjoint_left.mpr;intro x l t
    have h := (mem_filter.mp l).2.2;have h' := (mem_filter.mp t).2.1
    change v+A*p < x at h';omega
  have wt : Disjoint W T := by
    apply disjoint_left.mpr;intro x w t
    have h := (mem_filter.mp w).2.2;have h' := (mem_filter.mp t).2.1;omega
  have sub : (L ∪ W) ∪ T ⊆ H := union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have total := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨lt_,wt⟩),card_union_of_disjoint lw] at total
  have arithmetic : R ≤ v/p+(N-e)/p+A+1 := by
    by_contra! small
    have bound := Nat.mul_le_mul_right p (show v/p+(N-e)/p+A+2 ≤ R by omega)
    have a0 := Nat.mod_add_div v p
    have a1 := Nat.mod_add_div (N-e) p
    rw [Nat.mul_comm p] at a0 a1
    have r0 := Nat.mod_lt v pp
    have r1 := Nat.mod_lt (N-e) pp
    simp only [Nat.add_mul,Nat.two_mul] at bound
    dsimp only [e] at *;omega
  have cut := card_sdiff_add_card_eq_card incl
  change (W \ anchors).card+anchors.card=W.card at cut
  change v/p ≤ L.card at left
  change (N-e)/p ≤ T.card at right
  change (W \ anchors).card ≤ j;omega

theorem slice_budget {p N A j v : ℕ} {H : Finset ℕ} (pp : 0 < p) (hit : hits p N H)
    (space : (p-1)*p ≤ N) (budget : H.card ≤ p+j-2) (fits : v+A*p ≤ N) (hj : 1 ≤ j)
    {anchors : Finset ℕ} (incl : anchors ⊆ sliceH H v (v+A*p)) (count : anchors.card=A) :
    (sliceH H v (v+A*p) \ anchors).card ≤ j :=
  slice_budget_rows pp hit space (by omega) fits hj incl count

#print axioms slice_budget
end Erdos142PrimeRigidity
