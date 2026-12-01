import LivroDeClassificacao101
import LiteraisDeCertificados101

/-! Independently checked subtrees may be joined at their exact boundary literals. -/
namespace Erdos142SplitTrees
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142Packed Erdos142QuarterForest Erdos142ClassifiedForest
open Erdos142ParallelColors (Cases subset_bit)
open Erdos142Streaming (layoutChecksFast layoutChecksFast_eq)
open Erdos142SquareExamples Erdos142Classes Erdos142ClassOrbits
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def Under (R : Finset G → Prop) (p z : ℕ) : Prop :=
  ∀ A : Finset G, Free A → (∀ x : G, p.testBit x.val = true → x ∈ A) →
    (∀ x ∈ A, z.testBit (x : G).val = false) → R A

def Result (m k : ℕ) (models : Finset (Finset G)) (A : Finset G) : Prop :=
  A.card ≤ m ∨ (half ∩ A).card ≤ k ∨ A ∈ models

theorem split {R : Finset G → Prop} (p z : ℕ) (x : G)
    (yes : Under R (p ||| 2^x.val) z) (no : Under R p (z ||| 2^x.val)) : Under R p z := by
  intro A safe fixed absent
  by_cases hx : x ∈ A
  · apply yes A safe _ absent
    intro y h
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim (fixed y) (fun eq => (ZMod.val_injective 101 eq) ▸ hx)
  · apply no A safe fixed
    intro y hy
    have ne : x.val ≠ y.val := fun eq => hx ((ZMod.val_injective 101 eq).symm ▸ hy)
    simp [Nat.testBit_or, ne, absent y hy]

theorem negative {p z mode m k : ℕ} (tree : Cases) (whole square : Sheet)
    (checked : layoutChecksFast (layout tree p z) mode whole square m k = true)
    (models : Finset (Finset G)) : Under (Result m k models) p z := by
  intro A safe fixed absent
  rw [layoutChecksFast_eq, decide_eq_true_eq] at checked
  obtain ⟨j, row, pos, neg⟩ := layout_pick tree p z A fixed absent
  exact (two_caps row pos neg safe checked.1 checked.2.1 checked.2.2).elim Or.inl (Or.inr ∘ Or.inl)

theorem positive {p z w m k : ℕ} {models : Finset (Finset G)}
    (inside : w &&& p = w) (model : decoded w ∈ family univ) (listed : decoded w ∈ models) :
    Under (Result m k models) p z := by
  intro A safe fixed _
  have contained : decoded w ⊆ A := by
    intro x hx
    exact fixed x (subset_bit inside (mem_filter.mp hx).2)
  exact Or.inr (Or.inr ((Erdos142ClosedFamily.saturated model safe contained) ▸ listed))

theorem affine_model (w : ℕ) (i : Fin 16) (u v : G) (nz : u ≠ 0)
    (eq : Erdos142Moments.image (representative i) u v = decoded w) : decoded w ∈ family univ :=
  mem_family.mpr ⟨i, mem_univ _, u, v, nz, eq⟩

theorem root {R : Finset G → Prop} (w p z : ℕ)
    (hp : wordSites w true = p) (hz : wordSites w false = z) (bound : Under R p z)
    (A : Finset G) (safe : Free A) (atWord : quarterWord A = w) : R A := by
  obtain ⟨j, row, pos, neg⟩ := forest_pick (.root w .stop) A atWord
  change j < 1 at row
  have eq : j = 0 := by omega
  subst j
  apply bound A safe
  · simpa only [forestLayout, layout, Known, readAt, sample, position, Nat.mul_zero,
      Nat.zero_add, hp] using pos
  · simpa only [forestLayout, layout, readAt, sample, position, Nat.mul_zero,
      Nat.zero_add, hz] using neg

structure Page (R : Finset G → Prop) (page : ℕ) where
  mask : ℕ
  holds (A : Finset G) (safe : Free A) (loc : quarterWord A / 2^18 = page)
    (hit : mask.testBit (quarterWord A % 2^18) = true) : R A

def Page.one {R : Finset G → Prop} (w : ℕ)
    (checked : ∀ A : Finset G, Free A → quarterWord A = w → R A) : Page R (w / 2^18) where
  mask := (Forest.root w .stop).markers 18 (w / 2^18)
  holds A safe loc hit := by
    rw [←loc] at hit
    exact checked A safe ((Forest.root w .stop).has_of_bit hit)

def Page.merge {R : Finset G → Prop} {p : ℕ} (a b : Page R p) : Page R p where
  mask := a.mask ||| b.mask
  holds A safe loc hit := by
    rw [Nat.testBit_or, Bool.or_eq_true] at hit
    exact hit.elim (a.holds A safe loc) (b.holds A safe loc)

def Page.empty {R : Finset G → Prop} (p : ℕ) : Page R p where
  mask := 0
  holds _ _ _ hit := by simp at hit

def Page.map {P Q : Finset G → Prop} {p : ℕ} (g : Page P p)
    (f : ∀ A, P A → Q A) : Page Q p where
  mask := g.mask
  holds A safe loc hit := f A (g.holds A safe loc hit)

def toRegister {m k : ℕ} (pages : (p : Fin 128) → Page (outcome m k) p.val) :
    Register m k where
  masks := Vector.ofFn fun p => (pages p).mask
  holds p A safe loc hit := by
    simp only [Vector.getElem_ofFn] at hit
    exact (pages p).holds A safe loc hit

#print axioms negative
#print axioms positive
#print axioms root
end Erdos142SplitTrees
