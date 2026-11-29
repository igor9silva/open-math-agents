import Reducao101

/-! Disjoint obstructions to increasing a progression-free set after a bounded
number of deletions. The supplied certificate chooses the progressions only. -/
namespace Erdos142LocalPacking
open Finset Erdos142Reduction
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

def run (a d : G) : Finset G := {a,a+d,a+2*d,a+3*d}

/-- Each successive progression can use the forced points again. Its other
points must come from the part of `D` unused by earlier progressions. -/
def covers (Y : Finset G) : List (G × G) → Finset G → Bool
| [], _ => true
| (a,d)::rs, D => decide (d≠0 ∧ run a d ⊆ D∪Y) && covers Y rs (D \ run a d)

theorem missing {A Y : Finset G} (free : Free A) (forced : Y⊆A)
    (rs : List (G × G)) (D : Finset G) (ok : covers Y rs D=true) : rs.length≤(D \ A).card := by
  induction rs generalizing D with
  | nil => simp
  | cons p rs ih =>
    obtain ⟨a,d⟩ := p
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd,covered⟩ := of_decide_eq_true h
    have fails : ¬run a d⊆A := fun sub => free a d hd
      ⟨sub (by simp [run]),sub (by simp [run]),sub (by simp [run]),sub (by simp [run])⟩
    obtain ⟨x,hx,hout⟩ := not_subset.mp fails
    have old : x∈D := (mem_union.mp (covered hx)).resolve_right (fun hy => hout (forced hy))
    have smaller : ((D \ run a d) \ A) ⊂ D \ A := by
      apply ssubset_iff_exists_subset_erase.mpr
      refine ⟨x,mem_sdiff.mpr ⟨old,hout⟩,?_⟩
      intro z hz
      obtain ⟨ds,na⟩ := mem_sdiff.mp hz
      obtain ⟨dd,nr⟩ := mem_sdiff.mp ds
      exact mem_erase.mpr ⟨fun eq => nr (eq ▸ hx),mem_sdiff.mpr ⟨dd,na⟩⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ rest) (card_lt_card smaller))

inductive Tree where
| room
| veto (runs : List (G × G))
| split (yes no : Tree)

/-- The remaining list can be in any order. It lists all undecided outsiders. -/
def check (h : ℕ) (D : Finset G) : Tree → Finset G → List G → Bool
| .room, Y, left => decide (Y.card + left.length≤h)
| .veto rs, Y, _ => decide (h<rs.length) && covers Y rs D
| .split yes no, Y, x::xs => check h D yes (insert x Y) xs && check h D no Y xs
| .split _ _, _, [] => false

theorem sound {D A : Finset G} {h : ℕ} (free : Free A) (budget : (D \ A).card≤h)
    (tree : Tree) (Y : Finset G) (left : List G) (inside : Y⊆A)
    (possible : A \ D ⊆ Y∪left.toFinset) (ok : check h D tree Y left=true) :
    (A \ D).card≤h := by
  induction tree generalizing Y left with
  | room =>
    have enough := of_decide_eq_true ok
    exact (card_le_card possible).trans ((card_union_le _ _).trans <|
      (Nat.add_le_add_left (List.toFinset_card_le _) _).trans enough)
  | veto rs =>
    obtain ⟨above,covered⟩ := Bool.and_eq_true_iff.mp ok
    exact False.elim ((Nat.not_lt_of_ge ((missing free inside rs D covered).trans budget))
      (of_decide_eq_true above))
  | split yes no iy ino =>
    cases left with
    | nil => simp [check] at ok
    | cons x xs =>
      obtain ⟨accept,reject⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hx : x∈A
      · apply iy _ xs (insert_subset hx inside) _ accept
        intro z hz
        have loc := possible hz
        simpa [or_assoc,or_comm,or_left_comm] using loc
      · apply ino Y xs inside _ reject
        intro z hz
        have loc := possible hz
        simp only [mem_union,List.mem_toFinset,List.mem_cons] at loc ⊢
        exact loc.elim Or.inl (fun l => Or.inr (l.resolve_left (fun eq => hx (eq ▸ (mem_sdiff.mp hz).1))))

theorem start {D A : Finset G} {h : ℕ} (free : Free A) (budget : (D \ A).card≤h)
    {left : List G} (outsiders : ∀ x : G, x∉D → x∈left) {tree : Tree}
    (ok : check h D tree ∅ left=true) : (A \ D).card≤h := by
  apply sound free budget tree ∅ left (empty_subset _) _ ok
  intro x hx
  exact mem_union_right _ (List.mem_toFinset.mpr (outsiders x (mem_sdiff.mp hx).2))

#print axioms start
end Erdos142LocalPacking
