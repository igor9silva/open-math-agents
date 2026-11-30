import FamiliasDeMaximizadores
import CoincidenciaEmLacunasDePrimos

/-! Across a long prime gap, a positive proportion of endpoints near
p² have simultaneous, completely classified extremizers. Increasing
the progression length adds exactly two maximizers at each step. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven
set_option maxHeartbeats 2000000

/-- For t≤W+3 the maximum is independent of m, while the exact number
of optimizers is W+2m−t. The permitted leftward width W can be linear
in the preceding prime for fixed run length M. -/
theorem optimizer_grid {p M W c : ℕ} (pr : p.Prime) (run : composite_run p M) (M2 : 2 ≤ M)
    (scale : 8*M+2 ≤ (p+M).sqrt) (width : 2*((M+1)*W) ≤ p)
    (first : (p+M).sqrt < c) (crowd : W+2*M+2 ≤ c) (last_ : c ≤ p) :
    ∀ t,t ≤ W+3 → ∀ m,2 ≤ m → m ≤ M →
      let n:=c*p-W+t
      let w:=W+2*m-t
      largestFreeSets (p+m) n=(range w).image (fun b => Icc 1 n\shiftedSites p m c b) ∧
      (largestFreeSets (p+m) n).card=w ∧ r (p+m) n=n-(c-1) := by
  let d:=(p+M).sqrt
  have big : 8*M+2 ≤ d := scale
  have sq : d*d ≤ p+M := Nat.sqrt_le _
  have prod:=Nat.mul_le_mul_right d (show 8*M+1 ≤ d by omega)
  have decomp : (8*M+1)*d=8*(M*d)+d := by ring
  rw [decomp] at prod
  have mixed : 4*(M*d)+(M+1)*W ≤ p := by omega
  have total:=Nat.le_mul_of_pos_right p (show 0 < c by omega)
  rw [Nat.mul_comm] at total
  intro t tw m m2 mM
  let w:=W+2*m-t
  let n:=c*p-W+t
  have rangeW : w ≤ W+2*m := Nat.sub_le ..
  have extra : w-2*m ≤ W := by omega
  have maxW : W ≤ (M+1)*W := by simpa using Nat.mul_le_mul_right W (show 1 ≤ M+1 by omega)
  have cap:=Nat.mul_le_mul mM (show 3*d+1 ≤ 4*d by omega)
  have maxPrice:=Nat.mul_le_mul mM (show 2*d+w+1 ≤ 4*d+W by omega)
  rw [show M*(4*d)=4*(M*d) by ring] at cap
  rw [Nat.mul_add M (4*d) W,show M*(4*d)=4*(M*d) by ring] at maxPrice
  have agg : (M+1)*W=M*W+W := Nat.succ_mul ..
  apply prime_optimizer_profile (w:=w) (d:=d) pr m2 (by omega) first (by omega)
    (fun v pv high => cover_by_sqrt pr run v pv (by omega)) (by omega) (by omega) (by omega)
    (by dsimp only [w];omega) (by omega)
  change n+w=c*p+2*m
  dsimp only [n,w];omega

theorem unbounded_optimizer_grids (M W B : ℕ) (M2 : 2 ≤ M) :
    ∃ p,B ≤ p ∧ p.Prime ∧ ∀ t,t ≤ W+3 → ∀ m,2 ≤ m → m ≤ M →
      let n:=p*p-W+t
      (largestFreeSets (p+m) n).card=W+2*m-t ∧ r (p+m) n=n-(p-1) := by
  let a:=8*M+2
  let limit:=max B (max (a*a) (max (2*((M+1)*W)) (W+2*M+2)))
  obtain ⟨p,big,pr,run⟩:=preceding_prime M limit
  have bounds : a*a ≤ p ∧ 2*((M+1)*W) ≤ p ∧ W+2*M+2 ≤ p := by dsimp only [limit] at big;omega
  have dp : (p+M).sqrt < p := by
    by_contra! wrong
    have square:=(Nat.mul_le_mul wrong wrong).trans (Nat.sqrt_le (p+M))
    have prod:=Nat.mul_le_mul_right p (show 3 ≤ p by omega)
    omega
  have scale : a ≤ (p+M).sqrt := Nat.le_sqrt.mpr (bounds.1.trans (Nat.le_add_right ..))
  refine ⟨p,((le_max_left ..).trans big),pr,?_⟩
  intro t tw m m2 mM
  exact (optimizer_grid (c:=p) pr run M2 scale bounds.2.1 dp bounds.2.2 le_rfl t tw m m2 mM).2

theorem two_new_optimizers {k n : ℕ} (hk : 1 < k) (equal : r k n=r (k+1) n)
    (count : (largestFreeSets (k+1) n).card=(largestFreeSets k n).card+2) :
    (largestFreeSets (k+1) n\largestFreeSets k n).card=2 := by
  have sub:=nested_when_equal hk (Nat.le_succ k) equal
  have dich:=card_sdiff_add_card_eq_card sub
  change (largestFreeSets (k+1) n\largestFreeSets k n).card+(largestFreeSets k n).card=(largestFreeSets (k+1) n).card at dich
  omega

#print axioms optimizer_grid
#print axioms unbounded_optimizer_grids
end Erdos142OrderedSites
