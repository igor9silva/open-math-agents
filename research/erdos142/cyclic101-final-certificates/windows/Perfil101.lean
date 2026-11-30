import Fibras101
import Orbitas101

/-! All 102 truncated final periods have explicit certified choices of a 31-point cyclic support. -/
namespace Erdos142PrefixProfile
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142Moments Erdos142FiberBounds
open scoped BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def occupancy (t : Fin 102) : ℕ :=
  [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 9,
    10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 15, 15, 16, 16, 16,
    17, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 21, 21, 22, 22, 22,
    23, 23, 23, 23, 24, 24, 24, 25, 25, 26, 26, 26, 26, 27, 27, 27,
    27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31,
    31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31,
    31, 31, 31, 31, 31, 31].getD t.val 0

private def placements : List (Fin 16 × G × G) := [
    (0,1,0), (0,1,0), (0,1,0), (0,1,0), (0,1,59),
    (0,1,88), (0,2,0), (6,1,0), (6,36,24), (12,44,39),
    (0,23,86), (2,23,4), (2,25,94), (6,4,1), (6,4,1),
    (11,50,26), (15,49,20), (11,50,31), (11,50,32), (11,50,33),
    (2,25,94), (2,25,94), (14,2,85), (14,2,88), (14,2,88),
    (0,1,0), (0,1,0), (9,2,0), (9,2,0), (11,1,0),
    (2,38,23), (0,1,0)]

private def choiceFor (t : Fin 102) := placements.getD (occupancy t) (0,1,0)

def support (t : Fin 102) : Finset G :=
  image (representative (choiceFor t).1) (choiceFor t).2.1 (choiceFor t).2.2

theorem witnessed : ∀ t : Fin 102, (choiceFor t).2.1≠0 ∧
    ((support t).filter (fun j => j.val<t.val)).card=occupancy t := by decide +kernel

theorem split_score (D : Finset G) (q t : ℕ) :
    (∑ j∈D, r4 (slots q t j)) =
    (D.card-(D.filter (fun j => j.val<t)).card)*r4 q +
      (D.filter (fun j => j.val<t)).card*r4 (q+1) := by
  let pred := fun j : G => j.val<t
  have complement : (D.filter (fun j => ¬pred j)).card=D.card-(D.filter pred).card := by
    have := D.card_filter_add_card_filter_not pred
    omega
  rw [←sum_filter_add_sum_filter_not D pred]
  have lo : (∑ j ∈ D.filter pred, r4 (slots q t j)) = (D.filter pred).card * r4 (q+1) := by
    calc
      _ = ∑ _j ∈ D.filter pred, r4 (q+1) := by
        apply sum_congr rfl
        intro j hj
        rw [slots,if_pos (mem_filter.mp hj).2]
      _ = _ := by simp
  have hi : (∑ j ∈ D.filter (fun j => ¬pred j), r4 (slots q t j)) =
      (D.filter (fun j => ¬pred j)).card * r4 q := by
    calc
      _ = ∑ _j ∈ D.filter (fun j => ¬pred j), r4 q := by
        apply sum_congr rfl
        intro j hj
        rw [slots,if_neg (mem_filter.mp hj).2]
      _ = _ := by simp
  rw [lo,hi,complement]
  exact add_comm _ _

/-- The weighted lower bound works for every quotient q, including q=0, and every tail length 0…101. -/
theorem profile_transfer (q : ℕ) (t : Fin 102) :
    (31-occupancy t)*r4 q + occupancy t*r4 (q+1) ≤ r4 (101*q+t.val) := by
  obtain ⟨nz,occupies⟩ := witnessed t
  obtain ⟨sz,free⟩ := preserves (Erdos142Classes.free (choiceFor t).1) (choiceFor t).2 nz
  change (support t).card=_ at sz
  change Free (support t) at free
  have result := prefix_transfer free q t.val (by omega)
  rw [split_score,occupies,sz,Erdos142Classes.size] at result
  exact result

#print axioms profile_transfer
end Erdos142PrefixProfile
