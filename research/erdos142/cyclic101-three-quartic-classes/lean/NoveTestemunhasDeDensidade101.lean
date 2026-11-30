import ExemplosEmPalavras101

/-! Witnesses of quartic density for nine explicitly listed modular sets.
Each has an affine fourth-power class with at least twelve points. -/
namespace Erdos142NineQuarticRecords
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142SquareExamples Erdos142AffineMoments
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private def wordData : Array ℕ := #[1426926326682872243613228622038, 13425602934219286418189992566, 2070031403382219458326130172046, 1270629899186005760080020130898, 1792586634538393252399700639814, 287978700012583825901537591938, 20776989323864438432263715010, 1721635694529181550032019638, 79562799309226211870232424554]
def word (i : Fin 9) := wordData[i.val]?.getD 0
private def slopeData : Array K := #[8, 8, 8, 8, 8, 4, 8, 8, 8]
def slope (i : Fin 9) := slopeData[i.val]?.getD 0
private def shiftData : Array K := #[9, 63, 90, 49, 9, 48, 27, 48, 99]
def shift (i : Fin 9) := shiftData[i.val]?.getD 0
def member (A : Finset K) : Prop := ∃ i : Fin 9, A=decoded (word i)

private theorem witnesses : ∀i : Fin 9, slope i≠0 ∧
    12≤(quarter.filter (fun x=> (word i).testBit (slope i*x+shift i).val)).card := by
  decide +kernel

theorem dense_quarter (A : Finset K) (hit : member A) :
    ∃ u v : K, ∃ nz : u≠0,12≤(quarter∩pull A u v nz).card := by
  obtain ⟨i,rfl⟩:=hit
  obtain ⟨nz,many⟩:=witnesses i
  refine ⟨slope i,shift i,nz,?_⟩
  have actual:=load_card (decoded (word i)) quarter (slope i) (shift i) nz
  rw [load_count] at actual
  simp only [decoded,mem_filter,mem_univ,true_and] at actual
  have eq : (quarter.filter (fun x=> (word i).testBit (slope i*x+shift i).val)).card =
      (quarter∩pull (decoded (word i)) (slope i) (shift i) nz).card := by exact_mod_cast actual
  exact many.trans_eq eq

#print axioms dense_quarter
end Erdos142NineQuarticRecords
