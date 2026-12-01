import IntervalTriples

namespace ParallelTriples.Interval
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def points (width w : ℕ) := (range width).filter fun x => w.testBit x

theorem free_points {width w : ℕ} (check : cap ((width-1)/3) w = true) : Free (points width w) := by
  intro a d pos
  rintro ⟨h0,h1,h2,h3⟩
  have limit := mem_range.mp (mem_filter.mp h3).1
  have mem : d-1 ∈ List.range ((width-1)/3) := List.mem_range.mpr (by omega)
  have valid := (List.all_eq_true.mp check) (d-1) mem
  simp only [show d-1+1=d by omega,decide_eq_true_eq] at valid
  have atZero := congrArg (fun b : ℕ => b.testBit a) valid
  have b0 := (mem_filter.mp h0).2
  have b1 := (mem_filter.mp h1).2
  have b2 := (mem_filter.mp h2).2
  have b3 := (mem_filter.mp h3).2
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,
    show d+a=a+d by omega,show 2*d+a=a+2*d by omega,
    show d+(a+2*d)=a+3*d by omega,b0,b1,b2,b3] at atZero
  contradiction

theorem interval_eight :
    Free (points 46 51076140764061) ∧ count 46 17 (points 46 51076140764061) = 8 :=
  ⟨free_points (by decide +kernel),by decide +kernel⟩

theorem interval_nine :
    Free (points 55 32567549944143085) ∧ count 55 21 (points 55 32567549944143085) = 9 :=
  ⟨free_points (by decide +kernel),by decide +kernel⟩

theorem eight_step_seventeen {A : Finset ℕ} (safe : Free A) : count 45 17 A < 8 :=
  upper (by decide +kernel) safe

theorem nine_step_twenty_one {A : Finset ℕ} (safe : Free A) : count 54 21 A < 9 :=
  upper (by decide +kernel) safe

#print axioms interval_eight
#print axioms interval_nine
#print axioms eight_step_seventeen
#print axioms nine_step_twenty_one
end ParallelTriples.Interval
