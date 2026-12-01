import ParallelTriples101
import BalancedCyclicWindows

/-! A cyclic 4-AP witness excludes a proposed triple or a pair of triples.
A color certificate partitions starts in a prefix into mutually incompatible classes. -/
namespace ParallelTriples.CyclicNine
open Finset ParallelTriples101
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def fits (A : Finset G) (x : ℕ) : Prop :=
  (x:G) ∈ A ∧ (x:G)+1 ∈ A ∧ (x:G)+2 ∈ A
instance (A : Finset G) (x : ℕ) : Decidable (fits A x) := by unfold fits; infer_instance

def localStarts (A : Finset G) (w : ℕ) := (range w).filter (fits A)
def Dense (A : Finset G) := ∀ w ≤ 101, 9*w ≤ 101*(localStarts A w).card
def Inside (w : ℕ) (A : Finset G) := ∀ j, w.testBit j = true → (j : G) ∈ A
def Excluded (z : ℕ) (A : Finset G) := ∀ j, z.testBit j = true → ¬ fits A j

def triple (x : ℕ) : ℕ := 2^(x%101) ||| 2^((x+1)%101) ||| 2^((x+2)%101)

theorem enlarge {w : ℕ} {A : Finset G} (known : Inside w A) {x : ℕ} (hit : fits A x) :
    Inside (w ||| triple x) A := by
  intro j hj
  simp only [triple,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with h|((h|h)|h)
  · exact known _ h
  · subst j; simpa [ZMod.natCast_mod] using hit.1
  · subst j; simpa [ZMod.natCast_mod] using hit.2.1
  · subst j; simpa [ZMod.natCast_mod] using hit.2.2

-- The two seven-bit fields of a witness encode its origin and nonzero step.
def clash (w code : ℕ) : Bool :=
  let a := code/128
  let d := code%128
  decide (0<d ∧ d<101) && w.testBit (a%101) && w.testBit ((a+d)%101) &&
    w.testBit ((a+2*d)%101) && w.testBit ((a+3*d)%101)

theorem no_clash {A : Finset G} (safe : Free A) {w code : ℕ} (known : Inside w A)
    (bad : clash w code = true) : False := by
  let d := code%128
  let a := code/128
  simp only [clash,Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨⟨⟨⟨⟨pos,lt⟩,h0⟩,h1⟩,h2⟩,h3⟩ := bad
  have nz : (d:G)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff d 101).mp h)
  apply safe (a:G) (d:G) nz
  exact ⟨by simpa [a,ZMod.natCast_mod] using known _ h0,
    by simpa [a,d,ZMod.natCast_mod] using known _ h1,
    by simpa [a,d,ZMod.natCast_mod] using known _ h2,
    by simpa [a,d,ZMod.natCast_mod] using known _ h3⟩

def entry (proof j : ℕ) := (proof >>> (14*j)) % 16384

structure Color where
  sites : List ℕ
  pairs : ℕ

def getPair (g : Color) (x y : ℕ) :=
  entry g.pairs (g.sites.idxOf x * g.sites.length + g.sites.idxOf y)

def colorCheck (w z width single : ℕ) (groups : List Color) : Bool :=
  decide (width≤101 ∧ 101*groups.length<9*width) &&
  ((List.range width).all fun x => z.testBit x || (groups.any fun g => decide (x ∈ g.sites)) ||
    clash (w ||| triple x) (entry single x)) &&
  (groups.all fun g => g.sites.all fun x => g.sites.all fun y =>
    decide (y≤x) || clash ((w ||| triple x) ||| triple y) (getPair g x y))

private theorem card_cover (t : Finset ℕ) (gs : List Color)
    (has : ∀ x ∈ t, ∃ g ∈ gs, x ∈ g.sites)
    (inj : ∀ g ∈ gs, ∀ x ∈ t, x ∈ g.sites → ∀ y ∈ t, y ∈ g.sites → x=y) : t.card≤gs.length := by
  classical
  have index (x : t) : ∃ i : Fin gs.length, x.val ∈ (gs.get i).sites := by
    obtain ⟨g,hg,hx⟩ := has x x.property
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hg
    refine ⟨⟨i,hi⟩,?_⟩
    change x.val ∈ gs[i].sites
    rwa [e]
  let assign (x : t) := (index x).choose
  have injective : Function.Injective assign := by
    intro x y eq
    have xi := (index x).choose_spec
    have yi := (index y).choose_spec
    change x.val ∈ (gs.get (assign x)).sites at xi
    change y.val ∈ (gs.get (assign y)).sites at yi
    rw [←congrArg gs.get eq] at yi
    exact Subtype.ext (inj (gs.get (assign x)) (List.get_mem gs _) _ x.property xi _ y.property yi)
  simpa using Fintype.card_le_of_injective assign injective

theorem color_impossible {w z width single : ℕ} {groups : List Color}
    (ok : colorCheck w z width single groups = true) {A : Finset G}
    (safe : Free A) (dense : Dense A) (inc : Inside w A) (ex : Excluded z A) : False := by
  simp only [colorCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨widthOK,limit⟩,cover⟩,pairs⟩ := ok
  have upper : (localStarts A width).card ≤ groups.length := by
    apply card_cover
    · intro x hx
      obtain ⟨h,fit⟩ := mem_filter.mp hx
      have possible := cover x (List.mem_range.mpr (mem_range.mp h))
      simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at possible
      rcases possible with ((e|g)|c)
      · exact False.elim (ex x e fit)
      · exact g
      · exact False.elim (no_clash safe (enlarge inc fit) c)
    · intro g hg x hx ix y hy iy
      by_contra ne
      have ordered {u v : ℕ} (lu : u ∈ localStarts A width) (lv : v ∈ localStarts A width)
          (iu : u ∈ g.sites) (iv : v ∈ g.sites) (less : u<v) : False := by
        have fail := pairs g hg u iu v iv
        have yes : clash ((w ||| triple u) ||| triple v) (getPair g u v) = true := by
          simpa [Nat.not_le_of_lt less] using fail
        exact no_clash safe (enlarge (enlarge inc (mem_filter.mp lu).2) (mem_filter.mp lv).2) yes
      rcases lt_or_gt_of_ne ne with a | b
      · exact ordered hx hy ix iy a
      · exact ordered hy hx iy ix b
  have := dense width widthOK
  omega

def models : List ℕ := [2130662117901836754151,2132618523475227934951,554597137666494692013408525319]

def positiveCheck (w single : ℕ) : Bool :=
  decide (w ∈ models) && (List.range 101).all fun x =>
    w.testBit x || clash (w ||| 2^x) (entry single x)

def Result (w z : ℕ) := ∀ A : Finset G, Free A → Dense A → Inside w A → Excluded z A →
  ∃ m ∈ models, A = decode m

theorem positive {w z cert : ℕ} (ok : positiveCheck w cert = true) : Result w z := by
  obtain ⟨listed,full⟩ := Bool.and_eq_true_iff.mp ok
  intro A safe _incidence known _missing
  refine ⟨w,of_decide_eq_true listed,?_⟩
  ext x
  constructor
  · intro hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have := (List.all_eq_true.mp full) x.val (List.mem_range.mpr x.val_lt)
    rcases Bool.or_eq_true_iff.mp this with present | bad
    · exact present
    · exfalso
      apply no_clash safe _ bad
      intro j hj
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
      rcases hj with done | eq
      · exact known _ done
      · subst j; simpa using hx
  · intro hx
    simpa using known _ (mem_filter.mp hx).2

theorem split (w z x : ℕ) (yes : Result (w ||| triple x) z) (no : Result w (z ||| 2^x)) : Result w z := by
  intro A safe dense inc ex
  by_cases hit : fits A x
  · exact yes A safe dense (enlarge inc hit) ex
  · apply no A safe dense inc
    intro j h
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with old | same
    · exact ex j old
    · exact same ▸ hit

inductive Tree where
  | leaf (width single : ℕ) (groups : List Color)
  | model (single : ℕ)
  | branch (x : ℕ) (yes no : Tree)

def checkTree : Tree → ℕ → ℕ → Bool
  | .leaf width single gs, w,z => colorCheck w z width single gs
  | .model s,w,_ => positiveCheck w s
  | .branch x yes no,w,z => checkTree yes (w ||| triple x) z && checkTree no w (z ||| 2^x)

theorem sound (tree : Tree) {w z : ℕ} (ok : checkTree tree w z = true) : Result w z := by
  induction tree generalizing w z with
  | leaf width single gs =>
    intro A safe dense inc ex
    exact (color_impossible ok safe dense inc ex).elim
  | model s => exact positive ok
  | branch x yes no ih jh =>
    exact split w z x (ih (Bool.and_eq_true_iff.mp ok).1) (jh (Bool.and_eq_true_iff.mp ok).2)

#print axioms sound
end ParallelTriples.CyclicNine
