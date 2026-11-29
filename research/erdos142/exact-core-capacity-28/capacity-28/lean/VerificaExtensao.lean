import Reducao101

/-! A coloring-tree checker for arbitrary four-progression-free extensions in ZMod 101.
Each leaf colors every still possible residue with one of 31 colors. A certified
progression rules out every distinct pair of the same color. -/
namespace Erdos142ExtensionCheck
open Erdos142Reduction
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def mark (m : ℕ) (x y z : G) : Bool :=
  m.testBit z.val || decide (z=x) || decide (z=y)

def hit (m : ℕ) (x y a d : G) : Bool :=
  decide (d≠0) && mark m x y a && mark m x y (a+d) &&
    mark m x y (a+2*d) && mark m x y (a+3*d)

theorem impossible {A : Finset G} {m : ℕ}
    (must : ∀ z : G, m.testBit z.val=true → z∈A) (good : Free A)
    {x y a d : G} (hx : x∈A) (hy : y∈A) (proof : hit m x y a d=true) : False := by
  have mem {z : G} (h : mark m x y z=true) : z∈A := by
    simp only [mark,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h | rfl) | rfl
    · exact must _ h
    · exact hx
    · exact hy
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨⟨⟨nz,a0⟩,a1⟩,a2⟩,a3⟩ := proof
  exact good a d nz ⟨mem a0,mem a1,mem a2,mem a3⟩

private def pairRuns (x y : G) : List (G × G) :=
  let d := y-x
  let e := 51*d
  [(x,d),(x-d,d),(x-2*d,d),(x,e),(x-e,e),(x,34*d)]

def clash (m : ℕ) (x y : G) : Bool := (pairRuns x y).any (fun p => hit m x y p.1 p.2)

theorem clash_impossible {A : Finset G} {m : ℕ}
    (must : ∀ z : G, m.testBit z.val=true → z∈A) (good : Free A)
    {x y : G} (hx : x∈A) (hy : y∈A) (c : clash m x y=true) : False := by
  obtain ⟨⟨a,d⟩,_,cert⟩ := List.any_eq_true.mp c
  exact impossible must good hx hy cert

def veto (m table : ℕ) (x : G) : Bool :=
  let word := (table >>> (14*x.val)) % 16384
  hit m x x (word%101 : ℕ) (word/101 : ℕ)

private def candidates (m b table : ℕ) : Finset G :=
  Finset.univ.filter (fun x : G => b.testBit x.val=false ∧ veto m table x=false)

def color (palette : ℕ) (x : G) : Fin 31 :=
  ⟨((palette >>> (5*x.val)) % 32) % 31,Nat.mod_lt _ (by decide)⟩

def Valid (m b palette table : ℕ) : Prop :=
  let R := candidates m b table
  ∀ x∈R, ∀ y∈R, x.val<y.val → color palette x=color palette y → clash m x y=true

instance (m b p t : ℕ) : Decidable (Valid m b p t) := by unfold Valid; infer_instance

private theorem leaf_sound {m b p t : ℕ} {A : Finset G}
    (must : ∀ z : G, m.testBit z.val=true → z∈A)
    (out : ∀ x∈A, b.testBit x.val=false) (good : Free A) (ok : Valid m b p t) : A.card≤31 := by
  have possible {x} (hx : x∈A) : x∈candidates m b t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,out _ hx,?_⟩
    cases h : veto m t x with
    | false => rfl
    | true => exact False.elim (impossible must good hx hx h)
  have distinct {x y : G} (hx : x∈A) (hy : y∈A) (lt : x.val<y.val)
      (same : color p x=color p y) : False := by
    obtain ⟨⟨a,d⟩,_,cert⟩ := List.any_eq_true.mp (ok x (possible hx) y (possible hy) lt same)
    exact impossible must good hx hy cert
  have inj : Set.InjOn (color p) A := by
    intro x hx y hy same
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact False.elim (distinct hx hy h same)
    · exact ZMod.val_injective 101 h
    · exact False.elim (distinct hy hx h same.symm)
  have bound := Finset.card_le_card_of_injOn (color p)
    (t:=Finset.univ) (fun _ (_ : _ ∈ A) => Finset.mem_univ _) inj
  simpa using bound

inductive Tree where
| leaf (palette table : ℕ)
| split (x : G) (yes no : Tree)

def check : Tree → ℕ → ℕ → Bool
| .leaf p t, m, b => decide (Valid m b p t)
| .split x yes no, m, b => check yes (m ||| 2^x.val) b && check no m (b ||| 2^x.val)

theorem sound (tree : Tree) {A : Finset G} {m b : ℕ}
    (must : ∀ z : G, m.testBit z.val=true → z∈A)
    (out : ∀ x∈A, b.testBit x.val=false) (good : Free A)
    (pass : check tree m b=true) : A.card≤31 := by
  induction tree generalizing m b with
  | leaf p t => exact leaf_sound must out good (of_decide_eq_true pass)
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
end Erdos142ExtensionCheck
