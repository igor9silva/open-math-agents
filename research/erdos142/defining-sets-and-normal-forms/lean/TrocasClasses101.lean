import DadosTrocas101
import Orbitas101

/-! Exact one-point exchanges from sixteen certified affine orbits modulo 101. -/
namespace Erdos142Exchanges
open Erdos142Reduction Erdos142Classes Erdos142Moments Erdos142ClassOrbits Erdos142ExchangeData
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def exchange (A : Finset G) (x y : G) := insert y (A.erase x)

def listed (i : Fin 16) (x y : G) : Prop := (x,y) ∈ (row i).map (fun m => (m.x,m.y))
instance (i : Fin 16) (x y : G) : Decidable (listed i x y) := by unfold listed; infer_instance

private def run (a d : G) : Finset G := {a, a+d, a+2*d, a+3*d}

private theorem hit {A : Finset G} {x y a d : G} (hz : d≠0)
    (contained : run a d ⊆ insert y A) (good : Free (exchange A x y)) : x ∈ run a d := by
  by_contra absent
  have kept {t : G} (h : t∈run a d) : t ∈ exchange A x y := by
    rcases Finset.mem_insert.mp (contained h) with rfl | old
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ h),old⟩)
  exact good a d hz ⟨kept (by simp [run]),kept (by simp [run]),
    kept (by simp [run]),kept (by simp [run])⟩

private def digit (n k : ℕ) : G := ↑(n / 101^k % 101)

private def covered (i : Fin 16) (y : G) : Prop :=
  let n := certificate i y
  let a := digit n 0
  let d := digit n 1
  let b := digit n 2
  let e := digit n 3
  d≠0 ∧ e≠0 ∧ run a d ⊆ insert y (representative i) ∧
    run b e ⊆ insert y (representative i) ∧
    ∀ z∈run a d, z∈run b e → z=y ∨ listed i z y

private instance (i : Fin 16) (y : G) : Decidable (covered i y) := by
  unfold covered
  infer_instance

private def valid (i : Fin 16) : Prop := ∀ y : G, y ∉ representative i → covered i y
private instance (i : Fin 16) : Decidable (valid i) := by unfold valid; infer_instance

private theorem covers0 : valid 0 := by decide +kernel
private theorem covers1 : valid 1 := by decide +kernel
private theorem covers2 : valid 2 := by decide +kernel
private theorem covers3 : valid 3 := by decide +kernel
private theorem covers4 : valid 4 := by decide +kernel
private theorem covers5 : valid 5 := by decide +kernel
private theorem covers6 : valid 6 := by decide +kernel
private theorem covers7 : valid 7 := by decide +kernel
private theorem covers8 : valid 8 := by decide +kernel
private theorem covers9 : valid 9 := by decide +kernel
private theorem covers10 : valid 10 := by decide +kernel
private theorem covers11 : valid 11 := by decide +kernel
private theorem covers12 : valid 12 := by decide +kernel
private theorem covers13 : valid 13 := by decide +kernel
private theorem covers14 : valid 14 := by decide +kernel
private theorem covers15 : valid 15 := by decide +kernel

private theorem covers (i : Fin 16) : valid i := by
  fin_cases i
  all_goals first | exact covers0 | exact covers1 | exact covers2 | exact covers3 |
    exact covers4 | exact covers5 | exact covers6 | exact covers7 |
    exact covers8 | exact covers9 | exact covers10 | exact covers11 |
    exact covers12 | exact covers13 | exact covers14 | exact covers15

theorem move_image : ∀ (i : Fin 16), ∀ m ∈ row i, m.slope≠0 ∧
    exchange (representative i) m.x m.y = image (representative m.dest) m.slope m.shift := by
  decide +kernel

/-- The table gives every legal deletion–insertion pair for each representative. -/
theorem exchange_iff (i : Fin 16) {x y : G} (old : x ∈ representative i)
    (newPt : y ∉ representative i) : Free (exchange (representative i) x y) ↔ listed i x y := by
  constructor
  · intro good
    obtain ⟨d,e,one,two,both⟩ := covers i y newPt
    exact (both x (hit d one good) (hit e two good)).resolve_left (fun eq => newPt (eq ▸ old))
  · intro found
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp found
    obtain ⟨nonzero,matched⟩ := move_image i m hm
    have coords : (m.x,m.y)=(x,y) := eq
    have ex : m.x=x := congrArg Prod.fst coords
    have ey : m.y=y := congrArg Prod.snd coords
    rw [←ex,←ey,matched]
    exact (preserves (free m.dest) (m.slope,m.shift) nonzero).2

#print axioms exchange_iff
end Erdos142Exchanges
