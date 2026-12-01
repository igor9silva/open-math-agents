import IntervalTriples

/-! Small colorings certify that a family of triple starts is too small. -/
namespace ParallelTriples.Interval
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cover_count (t : Finset ℕ) (groups : List (List ℕ))
    (covered : ∀ x ∈ t, ∃ g ∈ groups, x ∈ g)
    (unique : ∀ g ∈ groups, ∀ x ∈ t, x ∈ g → ∀ y ∈ t, y ∈ g → x=y) : t.card ≤ groups.length := by
  induction groups generalizing t with
  | nil =>
    have empty : t=∅ := eq_empty_iff_forall_notMem.mpr (by intro x hx; simpa using covered x hx)
    simp [empty]
  | cons g gs ih =>
    let front := t.filter (fun x => x ∈ g)
    have sub : front ⊆ t := filter_subset _ _
    have small : front.card ≤ 1 := card_le_one.mpr (by
      intro x hx y hy; exact unique g (by simp) x (mem_filter.mp hx).1 (mem_filter.mp hx).2
        y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    have rest : (t \ front).card ≤ gs.length := by
      apply ih
      · intro x hx
        obtain ⟨xt,notfront⟩ := mem_sdiff.mp hx
        obtain ⟨row,hr,inrow⟩ := covered x xt
        rcases List.mem_cons.mp hr with rfl | inrest
        · exact False.elim (notfront (mem_filter.mpr ⟨xt,inrow⟩))
        · exact ⟨row,inrest,inrow⟩
      · intro row hr x hx xi y hy yi
        exact unique row (List.mem_cons_of_mem _ hr) x (mem_sdiff.mp hx).1 xi y (mem_sdiff.mp hy).1 yi
    have total := card_sdiff_add_card_eq_card sub
    simp only [List.length_cons]; omega

def colorsOK (width s k w z : ℕ) (groups : List (List ℕ)) : Bool :=
  let lim := (width-1)/3
  decide (groups.length < k) &&
    ((List.range (width-2*s)).all fun x =>
      z.testBit x || (groups.any fun g => decide (x ∈ g)) || !cap lim (w ||| run s x)) &&
    (groups.all fun g => g.all fun x => g.all fun y =>
      decide (y≤x) || !cap lim ((w ||| run s x) ||| run s y))

def Bound (width s k w z : ℕ) : Prop :=
  ∀ (A t : Finset ℕ), Free A → inside w A → t ⊆ range (width-2*s) →
    (∀ x ∈ t, fits A s x = true) → (∀ x ∈ t, z.testBit x = false) → t.card < k

theorem colors_bound {width s k w z : ℕ} (gs : List (List ℕ))
    (ok : colorsOK width s k w z gs = true) : Bound width s k w z := by
  simp only [colorsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨num,cover⟩,conflict⟩ := ok
  intro A t safe known bounded fit absent
  apply lt_of_le_of_lt (cover_count t gs _ _) num
  · intro x hx
    have has := cover x (List.mem_range.mpr (mem_range.mp (bounded hx)))
    have valid := allowed safe (enlarged known (fit x hx)) ((width-1)/3)
    simpa [absent x hx,valid,List.any_eq_true] using has
  · intro g hg x hx ix y hy iy
    by_contra ne
    have ordered {u v : ℕ} (hu : u ∈ t) (hv : v ∈ t) (iu : u ∈ g) (iv : v ∈ g)
        (lt : u<v) : False := by
      have bad := conflict g hg u iu v iv
      have valid := allowed safe (enlarged (enlarged known (fit u hu)) (fit v hv)) ((width-1)/3)
      simp [valid,Nat.not_le_of_lt lt] at bad
    rcases lt_or_gt_of_ne ne with a | b
    · exact ordered hx hy ix iy a
    · exact ordered hy hx iy ix b

theorem split_bound {width s k : ℕ} (w z x : ℕ)
    (yes : Bound width s k (w ||| run s x) z) (no : Bound width s k w (z ||| 2^x)) :
    Bound width s k w z := by
  intro A t safe known bounded fit absent
  by_cases hx : x ∈ t
  · exact yes A t safe (enlarged known (fit x hx)) bounded fit absent
  · apply no A t safe known bounded fit
    intro y hy
    have ne : x≠y := fun e => hx (e ▸ hy)
    simp [Nat.testBit_or,absent y hy,ne]

inductive Decision where
  | leaf (groups : List (List ℕ))
  | split (x : ℕ) (yes no : Decision)

def verifyTree (width s k : ℕ) : Decision → ℕ → ℕ → Bool
  | .leaf gs, w, z => colorsOK width s k w z gs
  | .split x yes no, w, z => verifyTree width s k yes (w ||| run s x) z &&
      verifyTree width s k no w (z ||| 2^x)

theorem checkedTree (d : Decision) {width s k w z : ℕ}
    (h : verifyTree width s k d w z = true) : Bound width s k w z := by
  induction d generalizing w z with
  | leaf gs => exact colors_bound gs h
  | split x yes no iy ino =>
    exact split_bound w z x (iy (Bool.and_eq_true_iff.mp h).1) (ino (Bool.and_eq_true_iff.mp h).2)

def startSet (width s : ℕ) (A : Finset ℕ) := (range (width-2*s)).filter fun x => fits A s x

theorem interval_bound {width s k : ℕ} (b : Bound width s k 0 0) {A : Finset ℕ} (safe : Free A) :
    (startSet width s A).card < k := by
  apply b A _ safe (by intro x hx; simp at hx) (filter_subset _ _)
  · intro x hx; exact (mem_filter.mp hx).2
  · simp

#print axioms colors_bound
#print axioms split_bound
#print axioms interval_bound
#print axioms checkedTree
end ParallelTriples.Interval
