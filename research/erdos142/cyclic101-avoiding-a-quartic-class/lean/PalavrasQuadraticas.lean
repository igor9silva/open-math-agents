import Mathlib

/-! Bit-sliced exact natural arithmetic. Each bit position of a natural word is
an independent Boolean assignment. A list of words is a binary integer in
each assignment, least significant bit first. No arithmetic carries between
different assignments. -/
namespace Erdos142BitSliced

def place (xs : List ℕ) (j : ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x::tail => (x.testBit j).toNat + 2*place tail j

def number : List Bool → ℕ
  | [] => 0
  | x::tail => x.toNat + 2*number tail

def carry (x y c : ℕ) := (x &&& y) ||| ((x ^^^ y) &&& c)

def addCore : ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _, c => [c]
  | _+1, [], [], c => [c]
  | n+1, a::as, [], c => (a ^^^ c)::addCore n as [] (a &&& c)
  | n+1, [], b::bs, c => (b ^^^ c)::addCore n [] bs (b &&& c)
  | n+1, a::as, b::bs, c => (a ^^^ b ^^^ c)::addCore n as bs (carry a b c)

def addPlanes (x y : List ℕ) (c : ℕ) :=
  addCore (max x.length y.length) x y c

private theorem half (x y : Bool) :
    (xor x y).toNat+2*(x && y).toNat=x.toNat+y.toNat := by
  cases x <;> cases y <;> decide

private theorem full (x y c : Bool) :
    (xor (xor x y) c).toNat+2*((x && y) || ((xor x y) && c)).toNat=x.toNat+y.toNat+c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem core_exact (n : ℕ) (x y : List ℕ) (c j : ℕ) (hx : x.length≤n) (hy : y.length≤n) :
    place (addCore n x y c) j=place x j+place y j+(c.testBit j).toNat := by
  induction n generalizing x y c with
  | zero =>
    have nx : x=[] := List.length_eq_zero_iff.mp (by omega)
    have ny : y=[] := List.length_eq_zero_iff.mp (by omega)
    simp [nx,ny,addCore,place]
  | succ n ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [addCore,place]
      | cons b bs =>
        simp only [List.length_cons,Nat.add_le_add_iff_right] at hy
        simp only [addCore,place,ih [] bs _ (by simp) hy,Nat.testBit_xor,Nat.testBit_and]
        have h := half (b.testBit j) (c.testBit j)
        omega
    | cons a as =>
      simp only [List.length_cons,Nat.add_le_add_iff_right] at hx
      cases y with
      | nil =>
        simp only [addCore,place,ih as [] _ hx (by simp),Nat.testBit_xor,Nat.testBit_and]
        have h := half (a.testBit j) (c.testBit j)
        omega
      | cons b bs =>
        simp only [List.length_cons,Nat.add_le_add_iff_right] at hy
        simp only [addCore,place]
        rw [ih as bs _ hx hy]
        simp only [carry,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
        have h := full (a.testBit j) (b.testBit j) (c.testBit j)
        omega

theorem add_exact (x y : List ℕ) (c j : ℕ) :
    place (addPlanes x y c) j=place x j+place y j+(c.testBit j).toNat :=
  core_exact _ x y c j (le_max_left _ _) (le_max_right _ _)

def maskWeight (digits : List Bool) (word : ℕ) : List ℕ :=
  digits.map (fun v => if v then word else 0)

theorem mask_exact (digits : List Bool) (word j : ℕ) :
    place (maskWeight digits word) j=number digits*(word.testBit j).toNat := by
  induction digits with
  | nil => simp [maskWeight,place,number]
  | cons d t ih =>
    cases d <;> simp [maskWeight,place,number,show place (t.map (fun v => if v then word else 0)) j=_
      from ih,Nat.add_mul] <;> ring

inductive Atom where
  | all
  | one (i : ℕ)
  | two (i j : ℕ)
deriving Repr

def Atom.word (ones : ℕ) (col : ℕ → ℕ) : Atom → ℕ
  | .all => ones
  | .one i => col i
  | .two i j => col i &&& col j

def Atom.truth (vals : ℕ → Bool) : Atom → Bool
  | .all => true
  | .one i => vals i
  | .two i j => vals i && vals j

structure Term where
  digits : List Bool
  atom : Atom
  complement : Bool
deriving Repr

def Term.word (ones : ℕ) (col : ℕ → ℕ) (t : Term) :=
  if t.complement then ones ^^^ t.atom.word ones col else t.atom.word ones col

def Term.truth (vals : ℕ → Bool) (t : Term) :=
  if t.complement then !(t.atom.truth vals) else t.atom.truth vals

inductive SumTree where
  | leaf (t : Term)
  | plus (l r : SumTree)
deriving Repr

def SumTree.planes (ones : ℕ) (col : ℕ → ℕ) : SumTree → List ℕ
  | .leaf t => maskWeight t.digits (t.word ones col)
  | .plus l r => addPlanes (l.planes ones col) (r.planes ones col) 0

def SumTree.value (v : ℕ → Bool) : SumTree → ℕ
  | .leaf t => number t.digits * (t.truth v).toNat
  | .plus l r => l.value v+r.value v

theorem tree_exact (e : SumTree) (ones : ℕ) (col : ℕ → ℕ) (j : ℕ) (live : ones.testBit j=true) :
    place (e.planes ones col) j=e.value (fun i => (col i).testBit j) := by
  induction e with
  | leaf t =>
    obtain ⟨digits,a,inv⟩ := t
    cases a <;> cases inv <;>
      simp [SumTree.planes,SumTree.value,mask_exact,Term.word,Term.truth,Atom.word,
        Atom.truth,Nat.testBit_xor,Nat.testBit_and,live]
  | plus l r hl hr =>
    simp [SumTree.planes,SumTree.value,add_exact,hl,hr]

theorem lower_of_bit (xs : List ℕ) (j k : ℕ) (on : (xs.getD k 0).testBit j=true) :
    2^k≤place xs j := by
  induction xs generalizing k with
  | nil => simp at on
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getD_cons_zero] at on
      simp [place,on]
    | succ k =>
      have h := ih k (by simpa using on)
      simp only [place,pow_succ]
      omega

#print axioms tree_exact
end Erdos142BitSliced
