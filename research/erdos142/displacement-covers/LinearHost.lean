import ResidueTiles

/-! Simultaneous realizations for all displacements through Q in a single
four-progression-free set of diameter at most 243 Q + 10003. -/
namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem join_two (W : ℕ) {A B : Finset ℕ} (a : Free A) (b : Free B)
    (aw : ∀ x∈A,x≤W) (bw : ∀ x∈B,x≤W) :
    ∃ D : Finset ℕ, Free D ∧ (∀ x∈D,x≤3*W+1) ∧
      (∀ j∈A,j∈D) ∧ ∀ j∈B,2*W+1+j∈D := by
  let p:=2*W+1
  let T : Finset ℕ := {0,p}
  let pieces := fun t : ℕ => if t=0 then A else B
  have nz : p≠0 := by dsimp [p];omega
  have base : Free T := by intro x h pos hits; simp only [T,mem_insert,mem_singleton] at hits; omega
  refine ⟨blocks T pieces,?_,?_,?_,?_⟩
  · apply free_blocks (q:=p) (r:=0) (L:=W) (by dsimp [p];omega) base
    · intro t ht; simp only [T,mem_insert,mem_singleton] at ht;rcases ht with rfl|rfl <;> simp
    · intro t _;dsimp [pieces];split <;> assumption
    · intro t _ j hj;dsimp [pieces] at hj; split at hj <;> first | exact aw _ hj | exact bw _ hj
  · intro j hj
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_blocks.mp hj
    simp only [T,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · have h := aw _ (by simpa [pieces] using hv); omega
    · have h := bw _ (by simpa [pieces,nz] using hv);dsimp [p]; omega
  · intro j hj;exact mem_blocks.mpr ⟨0,by simp [T],j,by simpa [pieces] using hj,by omega⟩
  · intro j hj;exact mem_blocks.mpr ⟨p,by simp [T],j,by simpa [pieces,nz] using hj,rfl⟩

def packedWidth (W : ℕ) : ℕ → ℕ
  | 0 => W
  | k+1 => 3*packedWidth W k+1

theorem pack (W k : ℕ) (f : ℕ → Finset ℕ) (safe : ∀ i<2^k, Free (f i))
    (width : ∀ i<2^k, ∀ j∈f i,j≤W) :
    ∃ D : Finset ℕ, Free D ∧ (∀ j∈D,j≤packedWidth W k) ∧ ∀ i<2^k,containsShift D (f i) := by
  induction k generalizing f with
  | zero =>
    refine ⟨f 0,safe 0 (by decide),width 0 (by decide),?_⟩
    intro i hi;have : i=0 := by simpa using hi
    subst i; exact ⟨0,fun j hj => by simpa using hj⟩
  | succ k ih =>
    rw [pow_succ] at safe width ⊢
    obtain ⟨A,a,aw,ca⟩ := ih f (fun i h => safe i (by omega)) (fun i h => width i (by omega))
    obtain ⟨B,b,bw,cb⟩ := ih (fun i => f (2^k+i)) (fun i h => safe _ (by omega))
      (fun i h => width _ (by omega))
    obtain ⟨D,safeD,w,lo,hi⟩ := join_two _ a b aw bw
    refine ⟨D,safeD,w,?_⟩
    intro i bound
    by_cases small : i<2^k
    · obtain ⟨u,hit⟩ := ca i small;exact ⟨u,fun j hj => lo _ (hit j hj)⟩
    · obtain ⟨u,hit⟩ := cb (i-2^k) (by omega)
      rw [show 2^k+(i-2^k)=i by omega] at hit
      refine ⟨2*packedWidth W k+1+u,fun j hj => ?_⟩
      simpa [Nat.add_assoc] using hi _ (hit j hj)

private theorem move_row {A B : Finset ℕ} {a s x : ℕ} (copy : ∀ j∈A,a+j∈B)
    (rx : row A s x) : row B s (a+x) :=
  ⟨copy _ rx.1,by simpa [Nat.add_assoc] using copy _ rx.2.1,
    by simpa [Nat.add_assoc] using copy _ rx.2.2⟩

private theorem width_number {Q H x : ℕ} (hi : H ≤ 3*(Q/31+1))
    (w : x ≤ packedWidth (31*H+30) 4) : x ≤ 243*Q+10003 := by
  dsimp [packedWidth] at w
  omega

theorem linear_host (Q : ℕ) : ∃ D : Finset ℕ, Free D ∧ (∀ x∈D, x ≤ 243*Q+10003) ∧
    ∀ d≤Q, ∃ s∈({1,3,4} : Finset ℕ), ∃ x, row D s x ∧ row D s (x+d) := by
  obtain ⟨H,lo,hi,⟨C⟩⟩ := bounded_basis (Q/31+1)
  let f := fun i : ℕ => tile C.points (⟨i%16,by omega⟩ : Fin 16)
  obtain ⟨D,safe,bound,host⟩ := pack (31*H+30) 4 f (fun _ _ => tile_free C.free _)
    (fun _ _ _ hj => tile_width C _ hj)
  refine ⟨D,safe,?_,?_⟩
  · intro x hx
    exact width_number hi (bound x hx)
  · intro d hd
    obtain ⟨c,x,rx,ry⟩ := realize C d (by omega)
    obtain ⟨a,emb⟩ := host c.val (show c.val<16 from c.isLt)
    have eq : (⟨c.val%16,by omega⟩ : Fin 16)=c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    dsimp [f] at emb
    rw [eq] at emb
    exact ⟨digitStep c,(digit_data c).1,a+x,move_row emb rx,
      by simpa [Nat.add_assoc] using move_row emb ry⟩

#print axioms pack
#print axioms linear_host
end ParallelTriples.Patterns
