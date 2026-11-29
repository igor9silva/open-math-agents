import VerificaExtensao

/-! A variable-capacity checker using explicit color classes. Only pairs in the
same class are tested. The union and every individual rejection are verified. -/
namespace Erdos142GroupCheck
open Erdos142Reduction Erdos142ExtensionCheck
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def bits : List G → ℕ
| [] => 0
| a::l => 2^a.val ||| bits l

private theorem mem_bits (l : List G) (x : G) : (bits l).testBit x.val=true ↔ x∈l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr (Iff.intro (fun e => (ZMod.val_injective 101 e).symm)
      (fun e => congrArg ZMod.val e.symm)) Iff.rfl

def Valid (cap m b table : ℕ) (groups : List (List G)) : Prop :=
  groups.length≤cap ∧
  (∀ x : G, (bits groups.flatten).testBit x.val=false →
    b.testBit x.val=true ∨ veto m table x=true) ∧
  ∀ g∈groups, ∀ x∈g, ∀ y∈g, x.val<y.val → clash m x y=true

instance (k m b t : ℕ) (groups : List (List G)) : Decidable (Valid k m b t groups) := by
  unfold Valid
  infer_instance

private theorem leaf_sound {cap m b table : ℕ} {groups : List (List G)} {A : Finset G}
    (must : ∀ z : G, m.testBit z.val=true → z∈A) (out : ∀ x∈A, b.testBit x.val=false)
    (good : Free A) (ok : Valid cap m b table groups) : A.card≤cap := by
  obtain ⟨budget,coverage,conflict⟩ := ok
  have covered {x : G} (hx : x∈A) : x∈groups.flatten := by
    apply (mem_bits _ _).mp
    cases h : (bits groups.flatten).testBit x.val with
    | true => rfl
    | false =>
      rcases coverage x h with banned|blocked
      · rw [out x hx] at banned
        contradiction
      · exact False.elim (impossible must good hx hx blocked)
  let classPart (g : List G) := A ∩ g.toFinset
  have small {g : List G} (hg : g∈groups) : (classPart g).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xa,xg⟩ := Finset.mem_inter.mp hx
    obtain ⟨ya,yg⟩ := Finset.mem_inter.mp hy
    have hit {u v : G} (ua : u∈A) (va : v∈A) (ug : u∈g.toFinset) (vg : v∈g.toFinset)
        (lt : u.val<v.val) : False := clash_impossible must good ua va
      (conflict g hg u (List.mem_toFinset.mp ug) v (List.mem_toFinset.mp vg) lt)
    rcases lt_trichotomy x.val y.val with less|same|more
    · exact False.elim (hit xa ya xg yg less)
    · exact ZMod.val_injective 101 same
    · exact False.elim (hit ya xa yg xg more)
  calc
    A.card ≤ (groups.toFinset.biUnion classPart).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨g,hg,xg⟩ := List.mem_flatten.mp (covered hx)
      exact Finset.mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,
        Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr xg⟩⟩
    _ ≤ ∑ g∈groups.toFinset, (classPart g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g∈groups.toFinset, 1 := Finset.sum_le_sum (fun _ h => small (List.mem_toFinset.mp h))
    _ = groups.toFinset.card := by simp
    _ ≤ groups.length := List.toFinset_card_le _
    _ ≤ cap := budget

inductive Tree where
| leaf (table : ℕ) (groups : List (List G))
| split (x : G) (yes no : Tree)

def check (cap : ℕ) : Tree → ℕ → ℕ → Bool
| .leaf table groups, m, b => decide (Valid cap m b table groups)
| .split x yes no, m, b =>
  check cap yes (m ||| 2^x.val) b && check cap no m (b ||| 2^x.val)

theorem sound (tree : Tree) {cap m b : ℕ} {A : Finset G}
    (must : ∀ z : G, m.testBit z.val=true → z∈A)
    (out : ∀ x∈A, b.testBit x.val=false) (good : Free A)
    (pass : check cap tree m b=true) : A.card≤cap := by
  induction tree generalizing m b with
  | leaf table groups => exact leaf_sound must out good (of_decide_eq_true pass)
  | split x yes no iy ino =>
    obtain ⟨py,pn⟩ := Bool.and_eq_true_iff.mp pass
    by_cases hx : x∈A
    · apply iy _ out py
      intro z mem
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at mem
      rcases mem with h|h
      · exact must z h
      · exact ZMod.val_injective 101 h ▸ hx
    · apply ino must _ pn
      intro z hz
      have ne : x.val≠z.val := fun h => hx ((ZMod.val_injective 101 h).symm ▸ hz)
      simp [out z hz,ne]

#print axioms sound
end Erdos142GroupCheck
