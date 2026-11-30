import LivroDeClassificacao101

/-! A checked list of quartic starting words recognizes an optimum from any
affine placement meeting the square quota. The placement need not maximize
the number of squares and the other catalogue pages may still be open. -/
namespace Erdos142PositiveSlices
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142ClassifiedForest Erdos142AffineNormal Erdos142ClassOrbits
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

def hasWord (acc : Register 30 17) (w : ℕ) : Bool :=
  if h : w/2^18<128 then acc.masks[w/2^18].testBit (w%2^18) else false

def covers (acc : Register 30 17) (words : List ℕ) : Bool := words.all (hasWord acc)

theorem class_of_word {acc : Register 30 17} {words : List ℕ}
    (covered : covers acc words=true) (B : Finset G) (safe : Free B)
    (large : 31≤B.card) (many : 18≤(half∩B).card) (hit : quarterWord B∈words) :
    B∈family univ := by
  have picked := List.all_eq_true.mp covered (quarterWord B) hit
  have small := word_bounded B
  have bound : quarterWord B/2^18<128 := by omega
  let p : Fin 128 := ⟨quarterWord B/2^18,bound⟩
  change hasWord acc (quarterWord B)=true at picked
  simp only [hasWord,dif_pos bound] at picked
  have conclusion := acc.holds p B safe rfl picked
  change B.card≤30 ∨ (half∩B).card≤17 ∨ B∈family univ at conclusion
  rcases conclusion with low|sparse|known
  · omega
  · omega
  · exact known

theorem class_of_placement {acc : Register 30 17} {words : List ℕ}
    (covered : covers acc words=true) (A : Finset G) (safe : Free A) (large : 31≤A.card)
    (u v : G) (nz : u≠0) (many : 18≤(half∩pull A u v nz).card)
    (hit : quarterWord (pull A u v nz)∈words) : A∈family univ := by
  have size : (pull A u v nz).card=A.card := card_map _
  exact transport_family (class_of_word covered _ (free_pull A safe u v nz)
    (by simpa only [size] using large) many hit) (orbit_symm (pull_in_orbit A u v nz))

theorem excluded_from_every_placement {acc : Register 30 17} {words : List ℕ}
    (covered : covers acc words=true) {A : Finset G} (safe : Free A) (large : 31≤A.card)
    (other : A∉family univ) (u v : G) (nz : u≠0) (many : 18≤(half∩pull A u v nz).card) :
    quarterWord (pull A u v nz)∉words :=
  fun hit => other (class_of_placement covered A safe large u v nz many hit)

#print axioms class_of_word
#print axioms class_of_placement
#print axioms excluded_from_every_placement
end Erdos142PositiveSlices
