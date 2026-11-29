import TabelaQuadratica
import ExtensaoDePadroes

/-! A reflected, signed multilinear inequality over Boolean windows. Each
monomial carries affine coordinates for certification of its average. -/
namespace Erdos142Polynomial
open Finset Erdos142BitSliced
abbrev K := ZMod 101

structure Mono where
  digits : List Bool
  negative : Bool
  sites : List ℕ
  tag : ℕ
  scale : ℕ
  shift : ℕ
deriving Repr, DecidableEq

def Mono.weight (m : Mono) : ℤ := if m.negative then -(number m.digits:ℤ) else (number m.digits:ℤ)

inductive Expr where
  | zero
  | leaf (m : Mono)
  | plus (l r : Expr)
deriving Repr

def word (ones : ℕ) (col : ℕ→ℕ) : List ℕ → ℕ
  | [] => ones
  | i::xs => col i &&& word ones col xs

theorem word_exact (ones : ℕ) (col : ℕ→ℕ) (xs : List ℕ) (j : ℕ) (live : ones.testBit j=true) :
    (word ones col xs).testBit j=xs.all (fun i => (col i).testBit j) := by
  induction xs with
  | nil => simpa [word] using live
  | cons i xs h => simp [word,Nat.testBit_and,h]

def Expr.planes (ones : ℕ) (col : ℕ→ℕ) : Expr→List ℕ
  | .zero => []
  | .leaf m => maskWeight m.digits (if m.negative then ones ^^^ word ones col m.sites else word ones col m.sites)
  | .plus l r => addPlanes (l.planes ones col) (r.planes ones col) 0

def Expr.value (v : ℕ→Bool) : Expr→ℤ
  | .zero => 0
  | .leaf m => m.weight * (if m.sites.all v then 1 else 0)
  | .plus l r => l.value v + r.value v

def Expr.offset : Expr→ℕ
  | .zero => 0
  | .leaf m => if m.negative then number m.digits else 0
  | .plus l r => l.offset+r.offset

theorem precise (e : Expr) (ones : ℕ) (col : ℕ→ℕ) (j : ℕ) (live : ones.testBit j=true) :
    (place (e.planes ones col) j : ℤ) = e.value (fun i => (col i).testBit j)+(e.offset:ℤ) := by
  induction e with
  | zero => simp [Expr.planes,place,Expr.value,Expr.offset]
  | leaf m =>
    cases neg : m.negative <;> cases val : m.sites.all (fun i => (col i).testBit j) <;>
      simp [Expr.planes,Expr.value,Expr.offset,Mono.weight,mask_exact,neg,Nat.testBit_xor,
        live,word_exact ones col _ j live,val]
  | plus l r il ir =>
    simp only [Expr.planes,Expr.value,Expr.offset,add_exact,Nat.zero_testBit,Bool.toNat_false,
      Nat.add_zero,Nat.cast_add,il,ir]
    ring

def Expr.fits (width : ℕ) : Expr→Bool
  | .zero => true
  | .leaf m => m.sites.all (fun i => decide (i<width))
  | .plus l r => l.fits width && r.fits width

theorem agrees {n : ℕ} (e : Expr) (fits : e.fits n=true)
    {a b : ℕ→Bool} (same : ∀ i<n,a i=b i) : e.value a=e.value b := by
  induction e with
  | zero => rfl
  | leaf m =>
    have h : m.sites.all a=m.sites.all b := by
      apply Bool.eq_iff_iff.mpr
      simpa only [List.all_eq_true] using (show (∀ i∈m.sites,a i=true) ↔ (∀ i∈m.sites,b i=true) from
        forall₂_congr (fun i hi => by rw [same i (of_decide_eq_true (List.all_eq_true.mp fits i hi))]))
    simp [Expr.value,h]
  | plus l r hl hr =>
    obtain ⟨fl,fr⟩ := Bool.and_eq_true_iff.mp fits
    simp [Expr.value,hl fl,hr fr]

theorem bad_bit {col : ℕ→ℕ} {j : ℕ} (rs : Runs)
    (ok : ∀ s∈rs, ¬((col s.1).testBit j=true ∧ (col (s.1+s.2)).testBit j=true ∧
      (col (s.1+2*s.2)).testBit j=true ∧ (col (s.1+3*s.2)).testBit j=true)) :
    (badWord col rs).testBit j=false := by
  induction rs with
  | nil => simp [badWord]
  | cons z zs ih =>
    have first := ok z (by simp)
    have rest := ih (fun s h => ok s (List.mem_cons_of_mem _ h))
    obtain ⟨a,d⟩ := z
    simp only [badWord,Nat.testBit_or,Nat.testBit_and,rest,Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true] at h
    exact first ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def test (k guard pad : ℕ) (rs : Runs) (e : Expr) : Bool :=
  let col := column k
  let ones := allWord k
  let p := (Expr.plus (.leaf ⟨List.ofFn (fun i : Fin (guard+1) => pad.testBit i.val),false,[],0,0,0⟩) e)
  ((p.planes ones col).getD guard 0 ||| badWord col rs)==ones

def padded (guard pad : ℕ) (e : Expr) : Expr :=
  .plus (.leaf ⟨List.ofFn (fun i : Fin (guard+1) => pad.testBit i.val),false,[],0,0,0⟩) e

theorem lower (k guard pad : ℕ) (rs : Runs) (e : Expr)
    (fits : e.fits k=true) (bounded : ∀ s∈rs, s.1+3*s.2<k) (check : test k guard pad rs e=true)
    (v : ℕ→Bool) (free : ∀ s∈rs, ¬(v s.1=true ∧ v (s.1+s.2)=true ∧ v (s.1+2*s.2)=true ∧ v (s.1+3*s.2)=true)) :
    (2:ℤ)^guard ≤ (padded guard pad e).value v+((padded guard pad e).offset:ℤ) := by
  obtain ⟨j,hj,same⟩ := realizes k v
  let ones := allWord k
  let col := column k
  let p := padded guard pad e
  have live : ones.testBit j=true := by simp [ones,allWord,hj]
  have good : (badWord col rs).testBit j=false := by
    apply bad_bit
    intro s hs
    have cap := bounded s hs
    simpa only [col,same s.1 (by omega),same (s.1+s.2) (by omega),
      same (s.1+2*s.2) (by omega),same (s.1+3*s.2) cap] using free s hs
  have eq : (p.planes ones col).getD guard 0 ||| badWord col rs = ones := eq_of_beq check
  have hit := congrArg (fun z:ℕ => z.testBit j) eq
  simp only [Nat.testBit_or,good,Bool.or_false,live] at hit
  have lb := lower_of_bit _ _ _ hit
  have le : (2:ℤ)^guard≤(place (p.planes ones col) j:ℤ) := by exact_mod_cast lb
  have pf : p.fits k=true := by simpa [p,padded,Expr.fits] using fits
  rwa [precise p ones col j live,agrees p pf same] at le

#print axioms lower
end Erdos142Polynomial
