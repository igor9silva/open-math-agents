import Reducao101
import PalavrasQuadraticas

/-! Check a family of coloring certificates in parallel. Bit j of every
natural word belongs to the j-th search leaf. All arithmetic in the witnesses
uses actual four-term progressions in ZMod 101. -/
namespace Erdos142ParallelColors
open Erdos142Reduction Erdos142BitSliced Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def unionWords {α : Type*} (f : α→ℕ) : List α→ℕ
  | [] => 0
  | x::xs => f x ||| unionWords f xs

theorem union_bit {α : Type*} (f : α→ℕ) (xs : List α) (j : ℕ) :
    (unionWords f xs).testBit j=true ↔ ∃ x∈xs,(f x).testBit j=true := by
  induction xs with
  | nil => simp [unionWords]
  | cons x xs ih => simp [unionWords,Nat.testBit_or,Bool.or_eq_true,ih]

def numeral (ones : ℕ) : List ℕ → ℕ → ℕ
  | [], n => if n=0 then ones else 0
  | a::as, n => (if n%2=1 then a else ones ^^^ a) &&& numeral ones as (n/2)

theorem numeral_bit (ones : ℕ) (ws : List ℕ) (n j : ℕ) (on : ones.testBit j=true) :
    (numeral ones ws n).testBit j=true ↔ place ws j=n := by
  induction ws generalizing n with
  | nil => by_cases h : n=0 <;> simp [numeral,place,on,h,eq_comm]
  | cons a as ih =>
    have mod:=Nat.mod_lt n (by decide : 0<2)
    have write:=Nat.mod_add_div n 2
    by_cases odd : n%2=1 <;> cases h : a.testBit j <;>
      simp only [numeral,if_pos,if_neg,odd,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true_iff,
        on,h,place,Bool.toNat_false,Bool.toNat_true,ih] <;> simp_all <;> omega

def sameColor (ones : ℕ) : List ℕ → List ℕ → ℕ
  | [], bs => numeral ones bs 0
  | a::as, [] => numeral ones (a::as) 0
  | a::as, b::bs => (ones ^^^ (a ^^^ b)) &&& sameColor ones as bs

theorem sameColor_bit (ones : ℕ) (ws vs : List ℕ) (j : ℕ) (on : ones.testBit j=true)
    (same : place ws j=place vs j) : (sameColor ones ws vs).testBit j=true := by
  induction ws generalizing vs with
  | nil => exact (numeral_bit _ _ _ _ on).mpr same.symm
  | cons a as ih =>
    cases vs with
    | nil => exact (numeral_bit _ _ _ _ on).mpr same
    | cons b bs =>
      cases ha : a.testBit j <;> cases hb : b.testBit j <;>
        simp only [place,ha,hb,Bool.toNat_true,Bool.toNat_false] at same
      all_goals first | omega | skip
      all_goals
        have tail : place as j=place bs j := by omega
        simp [sameColor,Nat.testBit_and,Nat.testBit_xor,on,ha,hb,ih bs tail]

structure Batch where
  ones : ℕ
  pos : Array ℕ
  neg : Array ℕ
  can : Array ℕ
  colors : Array (List ℕ)

def get (xs : Array ℕ) (x : G) := xs[x.val]?.getD 0
def labels (t : Batch) (x : G) := t.colors[x.val]?.getD []
def filled (t : Batch) (x y z : G) := if z=x ∨ z=y then t.ones else get t.pos z
def four (t : Batch) (x y a d : G) :=
  if d=0 then 0 else filled t x y a &&& filled t x y (a+d) &&&
    filled t x y (a+2*d) &&& filled t x y (a+3*d)

def Known (t : Batch) (j : ℕ) (A : Finset G) := ∀ z : G,(get t.pos z).testBit j=true → z∈A
def Excluded (t : Batch) (j : ℕ) (A : Finset G) := ∀ z∈A,(get t.neg z).testBit j=false

theorem four_off {t : Batch} {j : ℕ} {A : Finset G} (good : Free A) (known : Known t j A)
    {x y : G} (hx : x∈A) (hy : y∈A) (a d : G) : (four t x y a d).testBit j=false := by
  by_cases dz : d=0
  · simp [four,dz]
  have inside (z : G) (hit : (filled t x y z).testBit j=true) : z∈A := by
    by_cases is_ : z=x ∨ z=y
    · rcases is_ with rfl|rfl <;> assumption
    · exact known _ (by simpa only [filled,if_neg is_] using hit)
  apply Bool.eq_false_iff.mpr
  intro all_
  simp only [four,if_neg dz,Nat.testBit_and,Bool.and_eq_true_iff] at all_
  exact good a d dz ⟨inside _ all_.1.1.1,inside _ all_.1.1.2,inside _ all_.1.2,inside _ all_.2⟩

def singlesAt (t : Batch) (x : G) (n : ℕ) : ℕ :=
  let d : G := n+1
  four t x x x d ||| four t x x (x-d) d ||| four t x x (x-2*d) d ||| four t x x (x-3*d) d

def single (t : Batch) (x : G) := unionWords (singlesAt t x) (List.range 50)

theorem single_off {t : Batch} {j : ℕ} {A : Finset G} (good : Free A) (known : Known t j A)
    {x : G} (hx : x∈A) : (single t x).testBit j=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨n,_,hit⟩:=(union_bit _ _ _).mp h
  simp only [singlesAt,Nat.testBit_or,four_off good known hx hx,Bool.or_false] at hit
  contradiction

def pair (t : Batch) (x y : G) : ℕ :=
  let d:=y-x
  let e:=51*d
  four t x y x d ||| four t x y (x-d) d ||| four t x y (x-2*d) d |||
    four t x y x e ||| four t x y (x-e) e ||| four t x y x (34*d)

theorem pair_off {t : Batch} {j : ℕ} {A : Finset G} (good : Free A) (known : Known t j A)
    {x y : G} (hx : x∈A) (hy : y∈A) : (pair t x y).testBit j=false := by
  simp only [pair,Nat.testBit_or,four_off good known hx hy,Bool.or_false]

def coverCheck (t : Batch) (x : G) := t.ones &&& (t.ones ^^^ get t.can x) &&&
  (t.ones ^^^ get t.neg x) &&& (t.ones ^^^ single t x)
def colorCheck (t : Batch) (cap : ℕ) (x : G) := get t.can x &&& (t.ones ^^^
  unionWords (numeral t.ones (labels t x)) (List.range cap))
def pairCheck (t : Batch) (x y : G) := get t.can x &&& get t.can y &&&
  sameColor t.ones (labels t x) (labels t y) &&& (t.ones ^^^ pair t x y)

/-- One certified lane bounds the size of a progression-free set compatible
with its positive and negative literals. The scope may be the full field or
a prescribed template such as the quadratic residues. -/
theorem lane_bound {t : Batch} {j cap : ℕ} {A S : Finset G} (live : t.ones.testBit j=true)
    (known : Known t j A) (out : Excluded t j A) (free : Free A)
    (cover : ∀ x∈S,coverCheck t x=0) (budget : ∀ x∈S,colorCheck t cap x=0)
    (pairs : ∀ x∈S,∀ y∈S,x.val<y.val → pairCheck t x y=0) : (S∩A).card≤cap := by
  have can {x : G} (hs : x∈S) (ha : x∈A) : (get t.can x).testBit j=true := by
    cases val : (get t.can x).testBit j with
    | true => rfl
    | false =>
      have impossible:=congrArg (fun w : ℕ => w.testBit j) (cover _ hs)
      simp [coverCheck,Nat.testBit_and,Nat.testBit_xor,live,val,out _ ha,single_off free known ha] at impossible
  let shade (x : G) := place (labels t x) j
  have lt {x : G} (h : x∈S∩A) : shade x<cap := by
    obtain ⟨hs,ha⟩:=mem_inter.mp h
    let covered:=unionWords (numeral t.ones (labels t x)) (List.range cap)
    have ok : covered.testBit j=true := by
      cases val : covered.testBit j with
      | true => rfl
      | false =>
        have impossible:=congrArg (fun w : ℕ => w.testBit j) (budget _ hs)
        change ((get t.can x) &&& (t.ones ^^^ covered)).testBit j=(0:ℕ).testBit j at impossible
        simp [Nat.testBit_and,Nat.testBit_xor,can hs ha,live,val] at impossible
    obtain ⟨k,hk,fit⟩:=(union_bit _ _ _).mp ok
    change place (labels t x) j<cap
    rw [(numeral_bit _ _ _ _ live).mp fit]
    exact List.mem_range.mp hk
  have unequal {x y : G} (hx : x∈S∩A) (hy : y∈S∩A) (xy : x.val<y.val) (eq : shade x=shade y) : False := by
    obtain ⟨xs,xa⟩:=mem_inter.mp hx
    obtain ⟨ys,ya⟩:=mem_inter.mp hy
    have impossible:=congrArg (fun w : ℕ => w.testBit j) (pairs x xs y ys xy)
    simp [pairCheck,Nat.testBit_and,Nat.testBit_xor,can xs xa,can ys ya,live,
      sameColor_bit _ _ _ _ live eq,pair_off free known xa ya] at impossible
  have inj : Set.InjOn shade (↑(S∩A : Finset G) : Set G) := by
    intro x hx y hy eq
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact (unequal hx hy h eq).elim
    · exact ZMod.val_injective 101 h
    · exact (unequal hy hx h eq.symm).elim
  simpa using card_le_card_of_injOn shade (t:=range cap) (fun _ h => mem_range.mpr (lt h)) inj

#print axioms lane_bound
end Erdos142ParallelColors
