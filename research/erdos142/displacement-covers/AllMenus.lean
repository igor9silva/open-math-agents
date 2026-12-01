import GeneralMenu
import OptimalHost

/-! The local-to-global displacement criterion, with optimal asymptotic
orders in size and diameter, for every finite positive step menu. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.Comparison ParallelTriples.Singer

private theorem local_of_rows {B : Finset ℕ} {s d x : ℕ} (safe : Free B)
    (r : row B s x) (t : row B s (x+d)) : Free (six s d) := by
  have inc (j : ℕ) (hj : j ∈ six s d) : x+j ∈ B := by
    simp [six] at hj
    rcases hj with h|h|h|h|h|h <;> subst j
    · simpa using r.1
    · exact r.2.1
    · exact r.2.2
    · exact t.1
    · simpa [Nat.add_assoc] using t.2.1
    · simpa [Nat.add_assoc] using t.2.2
  intro a h hp hits
  exact safe (x+a) h hp ⟨inc _ hits.1, by simpa [Nat.add_assoc] using inc _ hits.2.1,
    by simpa [Nat.add_assoc] using inc _ hits.2.2.1, by simpa [Nat.add_assoc] using inc _ hits.2.2.2⟩

theorem simultaneous_iff {S : Finset ℕ} (positive : ∀ s ∈ S, 0<s) :
    legal S ↔ ∃ K L : ℕ, ∀ Q : ℕ, ∃ B : Finset ℕ, Free B ∧
      B.card ≤ K*((Q+1).sqrt+1) ∧ (∀ j ∈ B, j ≤ L*(Q+1)) ∧
      ∀ d ≤ Q, ∃ s ∈ S, ∃ x, row B s x ∧ row B s (x+d) := by
  constructor
  · intro good
    let M := S.sup id
    let m := 4*(M+1)
    let k := Fintype.card (TileIndex m)
    have steps (s : ℕ) (hs : s ∈ S) : s ≤ M := le_sup (f := id) hs
    refine ⟨k*(384*6),3^k*(8*m*37624+(3*m+2*M)+1),?_⟩
    intro Q
    obtain ⟨C, freeC, count, extent, distances⟩ := optimal_host (Q+1)
    have cap : (Q+1)/31+1 ≤ Q+1 := by omega
    have root := Nat.sqrt_le_sqrt cap
    have csmall : C.card ≤ 384*((Q+1).sqrt+1) := by omega
    have wC (j : ℕ) (hj : j ∈ C) : j ≤ 37624*(Q+1) := by have := extent j hj; omega
    have basis (h : ℕ) (hh : h ≤ Q+1) : ∃ a ∈ C, a+h ∈ C := by
      obtain ⟨_, _, a, r, r'⟩ := distances h hh
      exact ⟨a,r.1,r'.1⟩
    obtain ⟨B,hB,nB,wB,all⟩ := menu_from_basis good steps freeC wC basis
    refine ⟨B,hB,?_,?_,fun d hd => all d (by omega)⟩
    · calc
        B.card ≤ k*(C.card*6) := nB
        _ ≤ k*((384*((Q+1).sqrt+1))*6) := by gcongr
        _ = _ := by ring
    · intro j hj
      let extra := 3*m+2*M+1
      have more : extra ≤ extra*(Q+1) := Nat.le_mul_of_pos_right _ (by omega)
      calc
        j ≤ 3^k*(8*m*(37624*(Q+1))+(3*m+2*M)+1) := wB j hj
        _ = 3^k*(8*m*(37624*(Q+1))+extra) := by dsimp [extra]; ring
        _ ≤ 3^k*(8*m*(37624*(Q+1))+extra*(Q+1)) := by gcongr
        _ = _ := by dsimp [extra]; ring
  · rintro ⟨K,L,all⟩ d _
    obtain ⟨B, safe, _, _, cover⟩ := all d
    obtain ⟨s, hs, x, r, r'⟩ := cover d le_rfl
    exact ⟨s,hs,positive s hs,local_of_rows safe r r'⟩

/-- Every sufficient menu supplies many pairs for every prescribed displacement
simultaneously. The comparison holds for each free competitor in the interval. -/
theorem menu_frequency {S : Finset ℕ} (positive : ∀ s ∈ S, 0<s) (good : legal S) :
    ∃ C : ℕ, ∀ N Q : ℕ, ∀ A : Finset ℕ, A ⊆ Icc 1 N → Free A →
      ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ Free B ∧ ∀ d ≤ Q, ∃ s ∈ S,
        A.card ≤ (2*(C*(Q+1))+1)*(paired B s d).card+C*(Q+1) := by
  obtain ⟨_, C, hosts⟩ := (simultaneous_iff positive).mp good
  refine ⟨C, ?_⟩
  intro N Q A bound safe
  obtain ⟨D,safeD,_,width,witness⟩ := hosts Q
  obtain ⟨B,T,boundB,freeB,count,copy⟩ := frequent_template D safeD width bound safe
  refine ⟨B,boundB,freeB,?_⟩
  intro d hd
  obtain ⟨s,hs,x,r,r'⟩ := witness d hd
  have move {t z : ℕ} (ht : t ∈ T) (hit : row D s z) : row B s (t+z) :=
    ⟨copy t ht _ hit.1, by simpa [Nat.add_assoc] using copy t ht _ hit.2.1,
      by simpa [Nat.add_assoc] using copy t ht _ hit.2.2⟩
  have sub : T.image (·+x) ⊆ paired B s d := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have fst := move ht r
    have snd := move ht r'
    exact mem_filter.mpr ⟨fst.1,fst.2.1,fst.2.2,
      by simpa [Nat.add_assoc] using snd.1,by simpa [Nat.add_assoc] using snd.2.1,
      by simpa [Nat.add_assoc] using snd.2.2⟩
  have cap := card_le_card sub
  rw [card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)] at cap
  exact ⟨s,hs,count.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)⟩

#print axioms menu_frequency
#print axioms simultaneous_iff
end ParallelTriples.Menus
