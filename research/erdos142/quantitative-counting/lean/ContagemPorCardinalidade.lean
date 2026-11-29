import ContagemComPesos

/-! Finite, simultaneous coefficient bounds from an actual cover of the
progression-free subsets. This includes the coefficient at the extremal size. -/
namespace Erdos142SizeProfile
open Finset Real Erdos142Seven Erdos142Counting
set_option maxHeartbeats 1800000

noncomputable def layer (k n s : ℕ) : Finset (Finset ℕ) := (family k n).filter (fun A => A.card=s)

theorem layer_lower {k n : ℕ} (hk : 1<k) (s : ℕ) :
    (r k n).choose s ≤ (layer k n s).card := by
  obtain ⟨A,ha,size⟩ := extremizer hk n
  obtain ⟨inside,free⟩ := mem_family.mp ha
  have sub : A.powersetCard s ⊆ layer k n s := by
    intro B hb
    obtain ⟨inc,size⟩ := mem_powersetCard.mp hb
    exact mem_filter.mpr ⟨mem_family.mpr ⟨inc.trans inside,
      fun t h => free t (h.trans (by exact_mod_cast inc))⟩,size⟩
  simpa only [card_powersetCard,size] using card_le_card sub

theorem layer_upper {k n R s : ℕ} {C : Finset (Finset ℕ)} (cov : Covers k n C)
    (size : ∀ B ∈ C, B.card≤R) : (layer k n s).card ≤ C.card*R.choose s := by
  classical
  have sub : layer k n s ⊆ C.biUnion (fun B => B.powersetCard s) := by
    intro A ha
    obtain ⟨mem,eq⟩ := mem_filter.mp ha
    obtain ⟨B,hB,inc⟩ := cov A mem
    exact mem_biUnion.mpr ⟨B,hB,mem_powersetCard.mpr ⟨inc,eq⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [card_powersetCard,sum_const,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s:=C) (f:=fun B => B.card.choose s) (g:=fun _ => R.choose s)
      (fun B hB => Nat.choose_le_choose s (size B hB)))

/-- Extending the ground set inflates each feasible coefficient by at most
the inflation of its top coefficient. -/
theorem choose_inflation {s r N : ℕ} (sr : s≤r) (rN : r≤N) :
    N.choose s ≤ N.choose r*r.choose s := by
  rw [Nat.choose_mul sr]
  have pos := Nat.choose_pos (Nat.sub_le_sub_right rN s)
  simpa using Nat.mul_le_mul_left (N.choose s) (show 1≤(N-s).choose (r-s) from pos)

/-- A tilted binomial bound for the small excess h in the container cap r+h. -/
theorem binomial_tilt {N h : ℕ} (hN : h≤N) {x : ℝ} (hx : 0<x) :
    log (N.choose h:ℝ) ≤ (N:ℝ)*log (1+x)-(h:ℝ)*log x := by
  let f := fun i : ℕ => x^i*1^(N-i)*(N.choose i:ℝ)
  have hterm := single_le_sum (f:=f) (s:=range (N+1)) (fun i _ => by dsimp [f]; positivity)
    (mem_range.mpr (by omega : h<N+1))
  have reduced : x^h*(N.choose h:ℝ) ≤ (1+x)^N := by
    rw [add_comm (1:ℝ),add_pow]
    simpa [f] using hterm
  have cp : 0<(N.choose h:ℝ) := by exact_mod_cast Nat.choose_pos hN
  have l := log_le_log (mul_pos (pow_pos hx _) cp) reduced
  rw [log_mul (pow_pos hx _).ne' cp.ne',log_pow,log_pow] at l
  linarith

#print axioms layer_lower
#print axioms layer_upper
#print axioms binomial_tilt
end Erdos142SizeProfile
