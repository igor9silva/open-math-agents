import IntervalColoring
import IntervalWitnesses

/-! A minimum-width family reaches both endpoints. Exhaust the remaining choices
with ordinary color bounds and a separate saturation check for each equality case. -/
namespace ParallelTriples.Interval
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem endpoints {width s k : ℕ} {A : Finset ℕ} (safe : Free A)
    (lower : ∀ B : Finset ℕ, Free B → (startSet width s B).card < k)
    (many : k ≤ (startSet (width+1) s A).card) :
    0 ∈ startSet (width+1) s A ∧ width-2*s ∈ startSet (width+1) s A := by
  let t := startSet (width+1) s A
  constructor
  · by_contra absent
    let B := (range width).filter fun j => j+1 ∈ A
    have safeB : Free B := by
      intro a d pos
      rintro ⟨h0,h1,h2,h3⟩
      apply safe (a+1) d pos
      exact ⟨(mem_filter.mp h0).2,by simpa [Nat.add_right_comm] using (mem_filter.mp h1).2,
        by simpa [Nat.add_right_comm] using (mem_filter.mp h2).2,
        by simpa [Nat.add_right_comm] using (mem_filter.mp h3).2⟩
    have positive {x : ℕ} (h : x ∈ t) : 0 < x := by
      by_contra! e
      have zero : x=0 := by omega
      exact absent (zero ▸ h)
    have sub : t.card ≤ (startSet width s B).card := by
      apply card_le_card_of_injOn (fun x : ℕ => x-1)
      · intro x hx
        change x-1 ∈ startSet width s B
        have nz := positive hx
        obtain ⟨xl,hit⟩ := mem_filter.mp hx
        have less := mem_range.mp xl
        obtain ⟨m0,m1,m2⟩ := of_decide_eq_true hit
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),?_⟩
        apply decide_eq_true
        exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show x-1+1=x by omega]⟩,
          mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show x-1+s+1=x+s by omega]⟩,
          mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show x-1+2*s+1=x+2*s by omega]⟩⟩
      · intro x hx y hy eq
        have := positive hx
        have := positive hy
        change x-1=y-1 at eq
        omega
    exact (Nat.not_lt_of_ge (le_trans many sub)) (lower B safeB)
  · by_contra absent
    have sub : t ⊆ startSet width s A := by
      intro x hx
      obtain ⟨xl,hit⟩ := mem_filter.mp hx
      have ne : x≠width-2*s := fun h => absent (h ▸ hx)
      have := mem_range.mp xl
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩
    exact (Nat.not_lt_of_ge (le_trans many (card_le_card sub))) (lower A safe)

def saturatedIn (width w : ℕ) := (List.range width).all fun x =>
  w.testBit x || !cap ((width-1)/3) (w ||| 2^x)

theorem forced_set {width w : ℕ} (sat : saturatedIn width w = true)
    {A : Finset ℕ} (safe : Free A) (extent : A ⊆ range width) (part : inside w A) :
    A = points width w := by
  ext x
  constructor
  · intro hx
    apply mem_filter.mpr
    refine ⟨extent hx,?_⟩
    have test := (List.all_eq_true.mp sat) x (List.mem_range.mpr (mem_range.mp (extent hx)))
    have inside' : inside (w ||| 2^x) A := by
      intro y hy
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hy
      rcases hy with h | h
      · exact part y h
      · exact h ▸ hx
    simpa [allowed safe inside' ((width-1)/3)] using test
  · intro hx
    exact part x (mem_filter.mp hx).2

def Matches (models : List (ℕ × ℕ)) (width s : ℕ) (A : Finset ℕ) :=
  ∃ w, (s,w) ∈ models ∧ A = points width w

def Classified (models : List (ℕ × ℕ)) (width s k w z : ℕ) : Prop :=
  ∀ (A t : Finset ℕ), Free A → A ⊆ range width → inside w A → t ⊆ range (width-2*s) →
    (∀ x ∈ t, fits A s x = true) → (∀ x ∈ t, z.testBit x = false) →
    t.card < k ∨ Matches models width s A

theorem discard {models width s k w z} (b : Bound width s k w z) :
    Classified models width s k w z := by
  intro A t safe _ inc ran hit ex
  exact Or.inl (b A t safe inc ran hit ex)

inductive EndpointTree where
  | colors (gs : List (List ℕ))
  | full
  | split (x : ℕ) (yes no : EndpointTree)

def endpointCheck (models : List (ℕ × ℕ)) (width s k : ℕ) : EndpointTree → ℕ → ℕ → Bool
  | .colors gs, w, z => colorsOK width s k w z gs
  | .full, w, _ => decide ((s,w) ∈ models) && saturatedIn width w
  | .split x y n, w, z => endpointCheck models width s k y (w ||| run s x) z &&
      endpointCheck models width s k n w (z ||| 2^x)

theorem checkedEndpoints (models : List (ℕ × ℕ)) {width s k w z} (tree : EndpointTree)
    (h : endpointCheck models width s k tree w z = true) : Classified models width s k w z := by
  induction tree generalizing w z with
  | colors gs => exact discard (colors_bound gs h)
  | full =>
    obtain ⟨mem,sat⟩ := Bool.and_eq_true_iff.mp h
    intro A t safe extent inc _ _ _
    exact Or.inr ⟨w,of_decide_eq_true mem,forced_set sat safe extent inc⟩
  | split x yes no ih jh =>
    obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp h
    intro A t safe extent inc ran hit ex
    by_cases occ : x ∈ t
    · exact ih pos A t safe extent (enlarged inc (hit x occ)) ran hit ex
    · apply jh neg A t safe extent inc ran hit
      intro y hy
      have ne : x≠y := fun e => occ (e ▸ hy)
      simp [Nat.testBit_or,ex y hy,ne]

theorem from_endpoints {models width s k} {A : Finset ℕ} (safe : Free A)
    (extent : A ⊆ range (width+1)) (lower : ∀ B : Finset ℕ, Free B → (startSet width s B).card < k)
    (many : k ≤ (startSet (width+1) s A).card)
    (b : Classified models (width+1) s k ((0 ||| run s 0) ||| run s (width-2*s)) 0) :
    Matches models (width+1) s A := by
  obtain ⟨first,last⟩ := endpoints safe lower many
  have inc := enlarged (enlarged (show inside 0 A by intro x h; simp at h)
    (mem_filter.mp first).2) (mem_filter.mp last).2
  exact (b A (startSet (width+1) s A) safe extent inc (filter_subset _ _)
    (fun x hx => (mem_filter.mp hx).2) (by simp)).resolve_left (Nat.not_lt_of_ge many)

#print axioms endpoints
#print axioms forced_set
#print axioms checkedEndpoints
#print axioms from_endpoints
end ParallelTriples.Interval
