import FrequentPatterns

/-! Ternary digits zero and one give progression-free difference bases. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0

structure Basis (H : ℕ) where
  points : Finset ℕ
  free : Free points
  bound : ∀ x∈points, x ≤ H
  diffs : ∀ d ≤ H, ∃ x∈points, x+d∈points

private theorem pair_ok (p : ℕ) : Free {0,p} := by
  intro a d pos hit
  simp only [mem_insert,mem_singleton] at hit
  omega

def nextBasis {H : ℕ} (C : Basis H) : Basis (3*H+1) := by
  let p := 2*H+1
  let T : Finset ℕ := {0,p}
  let B := blocks T (fun _ => C.points)
  have here : ∀ x∈C.points, x∈B := by
    intro x hx
    exact mem_blocks.mpr ⟨0,by simp [T],x,hx,by omega⟩
  have there : ∀ x∈C.points, p+x∈B := by
    intro x hx
    exact mem_blocks.mpr ⟨p,by simp [T],x,hx,rfl⟩
  refine ⟨B,?_,?_,?_⟩
  · apply free_blocks (q:=p) (r:=0) (L:=H) (by dsimp [p];omega) (pair_ok p)
    · intro t ht
      simp only [T, mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp
    · exact fun _ _ => C.free
    · exact fun _ _ => C.bound
  · intro x hx
    obtain ⟨t,ht,j,hj,rfl⟩ := mem_blocks.mp hx
    have bound := C.bound j hj
    simp only [T,mem_insert,mem_singleton] at ht
    dsimp [p] at ht
    omega
  · intro d hd
    by_cases small : d ≤ H
    · obtain ⟨x,hx,hy⟩ := C.diffs d small
      exact ⟨x,here x hx,here _ hy⟩
    by_cases left : d ≤ p
    · obtain ⟨x,hx,hy⟩ := C.diffs (p-d) (by dsimp [p];omega)
      refine ⟨x+(p-d),here _ hy,?_⟩
      convert there x hx using 1 <;> omega
    · obtain ⟨x,hx,hy⟩ := C.diffs (d-p) (by dsimp [p];omega)
      refine ⟨x,here _ hx,?_⟩
      convert there _ hy using 1 <;> omega

/-- The basis has radius between the requested range and three times that range. -/
theorem bounded_basis (Q : ℕ) : ∃ H, Q ≤ H ∧ H ≤ 3*Q ∧ Nonempty (Basis H) := by
  induction Q with
  | zero =>
    refine ⟨0,by omega,by omega,⟨{points := {0}, free := ?_,bound := ?_,diffs := ?_}⟩⟩
    · intro a d pos hit
      simp only [mem_singleton] at hit
      omega
    · intro x hx; have : x=0 := Finset.mem_singleton.mp hx; omega
    · intro d hd; exact ⟨0,by simp,by simp [show d=0 by omega]⟩
  | succ Q ih =>
    obtain ⟨H,lo,hi,⟨C⟩⟩ := ih
    by_cases enough : Q+1 ≤ H
    · exact ⟨H,enough,by omega,⟨C⟩⟩
    · exact ⟨3*H+1,by omega,by omega,⟨nextBasis C⟩⟩

#print axioms bounded_basis
end ParallelTriples.Patterns
