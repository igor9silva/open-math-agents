import DoisTetosPorFloresta

/-! Aggregate disjoint or overlapping certified groups of starting words.
Only their union needs to cover the catalogue of normalized quarters. -/
namespace Erdos142QuarterForest
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142ParallelColors
set_option maxHeartbeats 2300000

structure Exclusion (m k bits page : ℕ) where
  mask : ℕ
  holds (A : Finset G) (safe : Free A) (where_ : quarterWord A/2^bits=page)
    (hit : mask.testBit (quarterWord A%2^bits)=true) : A.card ≤ m ∨ (half∩A).card ≤ k

def Exclusion.empty (m k bits page : ℕ) : Exclusion m k bits page where
  mask:=0
  holds A _ _ h:=by simp at h

def Exclusion.merge {m k bits page : ℕ} (a b : Exclusion m k bits page) : Exclusion m k bits page where
  mask:=a.mask ||| b.mask
  holds A safe loc hit:=by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (a.holds A safe loc) (b.holds A safe loc)

def fromForest (f : Forest) (g q : Batch) (m k bits page : ℕ)
    (full : g.ones ||| q.ones=2^f.size-1)
    (rows : ∀ i : Fin 101,jointRow f g q m k i.val) : Exclusion m k bits page where
  mask:=f.markers bits page
  holds A safe loc hit:=by
    rw [←loc] at hit
    exact alternative full rows A safe (f.has_of_bit hit)

theorem covered_exclusion {m k bits page mask : ℕ} (f : Exclusion m k bits page)
    (covers : mask &&& f.mask=mask) (A : Finset G) (safe : Free A)
    (loc : quarterWord A/2^bits=page) (hit : mask.testBit (quarterWord A%2^bits)=true) :
    A.card ≤ m ∨ (half∩A).card ≤ k :=
  f.holds A safe loc (subset_bit covers hit)

#print axioms covered_exclusion
end Erdos142QuarterForest
