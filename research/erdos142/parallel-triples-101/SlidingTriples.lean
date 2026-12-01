import AllIntervalBounds

/-! Local counts on a shortest forbidden interval bound the number of parallel
triples whose starts lie in any longer interval. -/
namespace ParallelTriples.Interval
open Finset
set_option maxHeartbeats 0

def number (A : Finset ℕ) (s b n : ℕ) :=
  ∑ j ∈ range n, if fits A s (b+j) then 1 else 0

theorem number_add (A : Finset ℕ) (s b n m : ℕ) :
    number A s b (n+m) = number A s b n + number A s (b+n) m := by
  unfold number
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem bounded_window {width s k : ℕ} (limit : ∀ B : Finset ℕ, Free B → (startSet width s B).card ≤ k)
    {A : Finset ℕ} (free : Free A) (b : ℕ) : number A s b (width-2*s) ≤ k := by
  let B := (range width).filter fun j => b+j ∈ A
  have sb : Free B := by
    intro x d pos
    rintro ⟨h0,h1,h2,h3⟩
    apply free (b+x) d pos
    exact ⟨(mem_filter.mp h0).2,by simpa [Nat.add_assoc] using (mem_filter.mp h1).2,
      by simpa [Nat.add_assoc] using (mem_filter.mp h2).2, by simpa [Nat.add_assoc] using (mem_filter.mp h3).2⟩
  have win : ((range (width-2*s)).filter fun j => fits A s (b+j)) = startSet width s B := by
    ext x
    simp only [startSet,mem_filter,and_congr_right_iff]
    intro hx
    have member := mem_range.mp hx
    simp [fits,B,show x<width by omega,show x+s<width by omega,show x+2*s<width by omega,Nat.add_assoc]
  have result := limit B sb
  rw [←win] at result
  simpa only [number,←sum_filter,sum_const,smul_eq_mul,mul_one] using result

private theorem multiple_blocks {s width k : ℕ}
    (limit : ∀ B : Finset ℕ, Free B → (startSet width s B).card ≤ k) {A : Finset ℕ}
    (free : Free A) (q b : ℕ) : number A s b (q*(width-2*s)) ≤ q*k := by
  induction q with
  | zero => simp [number]
  | succ q ih =>
    rw [Nat.succ_mul q (width-2*s),Nat.succ_mul q k,number_add]
    exact Nat.add_le_add ih (bounded_window limit free _)

theorem eight_window_blocks {A : Finset ℕ} (free : Free A) (s : ℕ) (pos : 0<s) (q b : ℕ) :
    number A s b (q*(45-2*s)) ≤ q*7 := by
  apply multiple_blocks (width:=45) _ free
  intro B h; exact Nat.le_of_lt_succ (bound45 s pos h)

theorem nine_window_blocks {A : Finset ℕ} (free : Free A) (s : ℕ) (pos : 0<s) (q b : ℕ) :
    number A s b (q*(54-2*s)) ≤ q*8 := by
  apply multiple_blocks (width:=54) _ free
  intro B h; exact Nat.le_of_lt_succ (bound54 s pos h)

#print axioms eight_window_blocks
#print axioms nine_window_blocks
end ParallelTriples.Interval
