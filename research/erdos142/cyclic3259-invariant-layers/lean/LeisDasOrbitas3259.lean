import ParesDeOrbitas3259
import ContagemDeCamadas3259
import Mathlib.Tactic.FieldSimp

/-! Transport the normalized pair obstruction to any complete nonzero coset.
Fifteen horizontal progressions give concentration separately in each colour. -/
namespace Erdos142OrbitPairs
open ThreeColourException ThreeColourException.FieldProgression
set_option maxRecDepth 60000
set_option maxHeartbeats 1800000
private instance : Fact (Nat.Prime 3259) := ⟨by decide +kernel⟩

private def steps : Array F :=
  #[0,784,2888,1400,1702,2574,0,418,21,290,158,1221,0,3219,198,196,2594,139]
private def hstep (i : ℕ) : F := steps[i]?.getD 0
private def hits (t z : F) := z^181=1 ∨ z^181=t
private instance (t z : F) : Decidable (hits t z) := by unfold hits;infer_instance
private def horizontal (i : ℕ) := label i^3=1 ∨
  (hstep i≠0 ∧ hits (label i) (1+hstep i) ∧ hits (label i) (1+2*hstep i) ∧
    hits (label i) (1+3*hstep i))
private instance (i : ℕ) : Decidable (horizontal i) := by unfold horizontal;infer_instance
private theorem horizontal_table : (List.range 18).all (fun i=>decide (horizontal i))=true := by
  decide +kernel

theorem one_coset {S : F → C → Prop} (inv : Invariant S) (safe : LiftFree S) : OneCoset S := by
  intro c a b na nb ha hb
  by_contra distinct
  let r := b/a
  have nr : r≠0 := div_ne_zero nb na
  have scaled : a*r=b := by dsimp [r];field_simp
  obtain ⟨i,hi,ri⟩ := index_of_power nr
  have row := of_decide_eq_true (List.all_eq_true.mp horizontal_table i (List.mem_range.mpr hi))
  rcases row with cube | block
  · have equal : (b/a)^543=1 := by
      change r^(181*3)=1
      rw [pow_mul,ri,cube]
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ na)] at equal
    exact distinct equal.symm
  obtain ⟨nq,h₁,h₂,h₃⟩ := block
  let q := hstep i
  have yes {z : F} (h : hits (label i) z) : S (a*z) c := by
    rcases h with left | right
    · apply inv c a _ ha
      rw [mul_pow,left,mul_one]
    · apply inv c b _ hb
      rw [mul_pow,right,←ri,←mul_pow,scaled]
  have line := safe a (a*q) c 0 (Or.inl (mul_ne_zero na nq))
  simp only [mul_zero,add_zero] at line
  apply line
  refine ⟨ha,?_,?_,?_⟩
  · simpa only [mul_add,mul_one] using yes h₁
  · convert yes h₂ using 1
    dsimp [q]
    ring
  · convert yes h₃ using 1
    dsimp [q]
    ring

private theorem pull_safe {S : F → C → Prop} (safe : LiftFree S) {r : F} (nr : r≠0) (v : C) :
    LiftFree (fun z c=>S (r*z) (c+v)) := by
  intro a q c t live run
  obtain ⟨s₀,s₁,s₂,s₃⟩ := run
  apply safe (r*a) (r*q) (c+v) t (live.elim (fun nq=>Or.inl (mul_ne_zero nr nq)) Or.inr)
  refine ⟨s₀,?_,?_,?_⟩
  · convert s₁ using 1 <;> ring
  · convert s₂ using 1 <;> ring
  · convert s₃ using 1 <;> ring

theorem across_of_certificate (checked : certificate=true) {S : F → C → Prop}
    (inv : Invariant S) (safe : LiftFree S) : PairLaw S := by
  intro v r nr full x y nx ny hx hy
  let U := fun (z:F) (c:C)=>S (r*z) (c+v)
  have invariant : Invariant U := by
    intro c a b ha same
    apply inv (c+v) (r*a) (r*b) ha
    rw [mul_pow,mul_pow,same]
  have base : ∀ z:F,z^543=1 → U z 0 := by simpa [U,FullLayer] using full
  have ex : r*(x/r)=x := by field_simp
  have ey : r*(y/r)=y := by field_simp
  have lx : U (x/r) 1 := by simpa only [U,ex] using hx
  have ry : U (y/r) 2 := by simpa only [U,ey] using hy
  obtain ⟨left,right,distinct⟩ := pair_of_certificate checked invariant (pull_safe safe nr v) base
    (div_ne_zero nx nr) (div_ne_zero ny nr) lx ry
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nr)] at left right
  refine ⟨left,right,?_⟩
  intro eq
  apply distinct
  rw [div_pow,div_pow,eq]

theorem capacity_of_certificate (checked : certificate=true) (A : Finset (F×C))
    (inv : Invariant (fun z c=>(z,c)∈A)) (safe : LiftFree (fun z c=>(z,c)∈A)) :
    A.card≤1088 := capacity_of_pair_law A safe inv (one_coset inv safe) (across_of_certificate checked inv safe)

#print axioms one_coset
#print axioms capacity_of_certificate
end Erdos142OrbitPairs
