import CyclicNineNormalization

/-! A certificate can rule out a dense family of triple starts by bounding
the starts in a prefix or the occupied points on the whole cycle. Each
incompatibility carries the origin and step of a forbidden progression. -/
namespace ParallelTriples.CyclicSeven
open Finset ParallelTriples101 ParallelTriples.CyclicNine
set_option maxHeartbeats 0
set_option maxRecDepth 200000

inductive Kind where | point | run deriving DecidableEq

def patch : Kind → ℕ → ℕ
  | .point, x => 2^x
  | .run, x => triple x

def Hit (k : Kind) (A : Finset G) (x : ℕ) : Prop :=
  match k with | .point => (x:G) ∈ A | .run => fits A x
instance (k : Kind) (A : Finset G) (x : ℕ) : Decidable (Hit k A x) := by
  cases k <;> unfold Hit <;> infer_instance

def sites (k : Kind) (A : Finset G) (width : ℕ) := (range width).filter (Hit k A)
def Missing (k : Kind) (mask : ℕ) (A : Finset G) := ∀ j, mask.testBit j = true → ¬ Hit k A j
def DenseSeven (A : Finset G) := ∀ w ≤ 101, 7*w ≤ 101*(localStarts A w).card
def Required (w z v : ℕ) := ∀ A : Finset G, Free A → DenseSeven A → 32 ≤ A.card →
  Inside w A → Missing .run z A → Missing .point v A → False

private theorem put {k : Kind} {w x : ℕ} {A : Finset G} (known : Inside w A) (hit : Hit k A x) :
    Inside (w ||| patch k x) A := by
  cases k with
  | run => exact enlarge known hit
  | point =>
    intro j hj
    simp only [patch,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with old | eq
    · exact known _ old
    · subst j; exact hit

private theorem forbid {k : Kind} {z x : ℕ} {A : Finset G} (old : Missing k z A) (absent : ¬Hit k A x) :
    Missing k (z ||| 2^x) A := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with was | eq
  · exact old j was
  · exact eq ▸ absent

def colorOK (k : Kind) (w z width single : ℕ) (groups : List Color) : Bool :=
  ((List.range width).all fun x => z.testBit x || (groups.any fun g => decide (x ∈ g.sites)) ||
    clash (w ||| patch k x) (entry single x)) &&
  (groups.all fun g => g.sites.all fun x => g.sites.all fun y =>
    decide (y≤x) || clash ((w ||| patch k x) ||| patch k y) (getPair g x y))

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


private theorem color_bound {k : Kind} {w z width single : ℕ} {groups : List Color}
    (ok : colorOK k w z width single groups = true) {A : Finset G}
    (safe : Free A) (inc : Inside w A) (ex : Missing k z A) : (sites k A width).card ≤ groups.length := by
  simp only [colorOK,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨cover,pairs⟩ := ok
  apply card_cover
  · intro x hx
    obtain ⟨h,fit⟩ := mem_filter.mp hx
    have possible := cover x (List.mem_range.mpr (mem_range.mp h))
    simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at possible
    rcases possible with ((e|g)|c)
    · exact False.elim (ex x e fit)
    · exact g
    · exact False.elim (no_clash safe (put inc fit) c)
  · intro g hg x hx ix y hy iy
    by_contra ne
    have ordered {u v : ℕ} (lu : u ∈ sites k A width) (lv : v ∈ sites k A width)
        (iu : u ∈ g.sites) (iv : v ∈ g.sites) (less : u<v) : False := by
      have fail := pairs g hg u iu v iv
      have yes : clash ((w ||| patch k u) ||| patch k v) (getPair g u v) = true := by
        simpa [Nat.not_le_of_lt less] using fail
      exact no_clash safe (put (put inc (mem_filter.mp lu).2) (mem_filter.mp lv).2) yes
    rcases lt_or_gt_of_ne ne with a | b
    · exact ordered hx hy ix iy a
    · exact ordered hy hx iy ix b

private theorem points_card (A : Finset G) : (sites .point A 101).card=A.card := by
  have eq : sites .point A 101 = A.image (fun x : G => x.val) := by
    ext j
    constructor
    · intro hj
      obtain ⟨bound,mem⟩ := mem_filter.mp hj
      exact mem_image.mpr ⟨(j:G),mem,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp bound)]⟩
    · intro hj
      obtain ⟨x,mem,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr x.val_lt,by simpa [Hit] using mem⟩
  rw [eq,card_image_of_injective _ (ZMod.val_injective 101)]

theorem splitRun (w z v x : ℕ) (yes : Required (w ||| triple x) z v) (no : Required w (z ||| 2^x) v) :
    Required w z v := by
  intro A safe dense many inc ex absent
  by_cases hit : Hit .run A x
  · exact yes A safe dense many (put inc hit) ex absent
  · exact no A safe dense many inc (forbid ex hit) absent

theorem splitPoint (w z v x : ℕ) (yes : Required (w ||| 2^x) z v) (no : Required w z (v ||| 2^x)) :
    Required w z v := by
  intro A safe dense many inc ex absent
  by_cases hit : Hit .point A x
  · exact yes A safe dense many (put inc hit) ex absent
  · exact no A safe dense many inc ex (forbid absent hit)

inductive Cert where
  | runs (width single : ℕ) (groups : List Color)
  | points (single : ℕ) (groups : List Color)
  | run (x : ℕ) (yes no : Cert)
  | point (x : ℕ) (yes no : Cert)

def check : Cert → ℕ → ℕ → ℕ → Bool
  | .runs width single gs,w,z,_ =>
    decide (width≤101 ∧ 101*gs.length<7*width) && colorOK .run w z width single gs
  | .points single gs,w,_,v => decide (gs.length<32) && colorOK .point w v 101 single gs
  | .run x yes no,w,z,v => check yes (w ||| triple x) z v && check no w (z ||| 2^x) v
  | .point x yes no,w,z,v => check yes (w ||| 2^x) z v && check no w z (v ||| 2^x)

theorem sound (cert : Cert) {w z v : ℕ} (ok : check cert w z v = true) : Required w z v := by
  induction cert generalizing w z v with
  | runs width single gs =>
    obtain ⟨limit,colors⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨widthOK,limit⟩ := of_decide_eq_true limit
    intro A safe dense many inc ex absent
    have upper : (localStarts A width).card ≤ gs.length := color_bound colors safe inc ex
    have := dense width widthOK
    omega
  | points single gs =>
    obtain ⟨limit,colors⟩ := Bool.and_eq_true_iff.mp ok
    have small := of_decide_eq_true limit
    intro A safe dense many inc ex absent
    have upper := color_bound colors safe inc absent
    rw [points_card] at upper
    omega
  | run x yes no ih jh => exact splitRun w z v x (ih (Bool.and_eq_true_iff.mp ok).1) (jh (Bool.and_eq_true_iff.mp ok).2)
  | point x yes no ih jh => exact splitPoint w z v x (ih (Bool.and_eq_true_iff.mp ok).1) (jh (Bool.and_eq_true_iff.mp ok).2)

#print axioms sound
end ParallelTriples.CyclicSeven
