import LivroDeClassificacao101
import FlorestaM31G000PaginasIniciais
import FlorestaM31G001PaginasIniciais
import FlorestaM31G002PaginasIniciais
import FlorestaM31G003PaginasIniciais
import FlorestaM31G004PaginasIniciais
import FlorestaM31G005PaginasIniciais
import FlorestaM31G006PaginasIniciais
import FlorestaM31G007PaginasIniciais
import FlorestaM31G008PaginasIniciais
import FlorestaM31G009PaginasIniciais
import FlorestaM31G010PaginasIniciais
import FlorestaM31G011PaginasIniciais
import FlorestaM31G012PaginasIniciais
import FlorestaM31G013PaginasIniciais
import FlorestaM31G014PaginasIniciais
import FlorestaM31G015PaginasIniciais

namespace Erdos142ClassifiedPages
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142QuarterForest Erdos142ClassifiedForest
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 3500000

/-- Insert any family of certified excluded words into the classification register. -/
def ofExclusions {m k : ℕ} (guards : (p : Fin 128) → Exclusion m k 18 p.val) : Register m k where
  masks := Vector.ofFn fun p => (guards p).mask
  holds p A safe loc hit := by
    simp only [Vector.getElem_ofFn] at hit
    rcases (guards p).holds A safe loc hit with small | sparse
    · exact Or.inl small
    · exact Or.inr (Or.inl sparse)

def group22 : Exclusion 30 17 18 22 :=
  (Exclusion.merge (Exclusion.merge FlorestaM31G000PaginasIniciais.guard FlorestaM31G001PaginasIniciais.guard) (Exclusion.merge FlorestaM31G002PaginasIniciais.guard FlorestaM31G003PaginasIniciais.guard))
theorem covers22 : required9 22 &&& group22.mask = required9 22 := by decide +kernel

def group25 : Exclusion 30 17 18 25 :=
  (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM31G004PaginasIniciais.guard (Exclusion.merge FlorestaM31G005PaginasIniciais.guard FlorestaM31G006PaginasIniciais.guard)) (Exclusion.merge FlorestaM31G007PaginasIniciais.guard (Exclusion.merge FlorestaM31G008PaginasIniciais.guard FlorestaM31G009PaginasIniciais.guard))) (Exclusion.merge (Exclusion.merge FlorestaM31G010PaginasIniciais.guard (Exclusion.merge FlorestaM31G011PaginasIniciais.guard FlorestaM31G012PaginasIniciais.guard)) (Exclusion.merge FlorestaM31G013PaginasIniciais.guard (Exclusion.merge FlorestaM31G014PaginasIniciais.guard FlorestaM31G015PaginasIniciais.guard))))
theorem covers25 : required9 25 &&& group25.mask = required9 25 := by decide +kernel

def guardAt : (p : ℕ) → Exclusion 30 17 18 p
  | 22 => group22
  | 25 => group25
  | p => .empty _ _ _ p

def firstPages : Register 30 17 := ofExclusions fun p => guardAt p.val

theorem covers_first_pages (p : Fin 128) (included : p.val = 22 ∨ p.val = 25) :
    required9 p.val &&& firstPages.masks[p.val] = required9 p.val := by
  simp only [firstPages, ofExclusions, Vector.getElem_ofFn]
  rcases p with ⟨p,hp⟩
  change p = 22 ∨ p = 25 at included
  rcases included with h | h
  · subst p; exact covers22
  · subst p; exact covers25

/-- In these two pages, a normalized free set with 18 squares has at most 30 points. -/
theorem exclusions_first_pages (A : Finset G) (safe : Free A) (squares : 18 ≤ (half ∩ A).card)
    (heavy : 9 ≤ (quarter ∩ A).card)
    (minimum : ∀ i : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) i.val)
    (page : quarterWord A / 2^18 = 22 ∨ quarterWord A / 2^18 = 25) : A.card ≤ 30 := by
  have hit := in_required9 A safe heavy minimum
  rcases page with p | p
  · rw [p] at hit
    rcases covered_exclusion group22 covers22 A safe p hit with small | sparse
    · exact small
    · omega
  · rw [p] at hit
    rcases covered_exclusion group25 covers25 A safe p hit with small | sparse
    · exact small
    · omega

#print axioms covers_first_pages
#print axioms exclusions_first_pages
end Erdos142ClassifiedPages
