import FlorestaDeBlocos101

/-! Cached field rotations for a layout with arbitrary excluded sites.
This generalizes the published rotation cache to accommodate explicitly
classified rows and shares its result specification with the coloring proof. -/
namespace Erdos142Streaming
open Erdos142Packed Erdos142Reduction Erdos142ParallelColors
set_option maxHeartbeats 2800000

private def table (f : G → ℕ) : Vector ℕ 101 := Vector.ofFn fun i => f i.val
private def atSite (v : Vector ℕ 101) (r : G) : ℕ := v[r.val]'(ZMod.val_lt r)

@[simp] private theorem table_at (f : G → ℕ) (r : G) : atSite (table f) r = f r := by
  simp [atSite,table]

private def rot (all : ℕ) (low : Vector ℕ 101) (w : ℕ) (r : G) : ℕ :=
  let mask := atSite low r
  ((w >>> r.val) &&& mask) ||| ((w <<< (101-r.val)) &&& (all ^^^ mask))

private def lowMasks (n : ℕ) : Vector ℕ 101 :=
  let u := units n
  table fun r => u * (2^(101-r.val)-1)

@[simp] private theorem rot_ok (n w : ℕ) (r : G) :
    rot (fence n 101) (lowMasks n) w r = spin n w r := by
  simp [rot,lowMasks,spin,rotate,fence]

private def singlesFrom (positive : Vector ℕ 101) : ℕ :=
  unionWords (fun t => atSite positive t.u &&& atSite positive t.v &&& atSite positive t.w) singles

private def pairsFrom (positive : Vector ℕ 101) (r : G) : ℕ :=
  unionWords (fun t => atSite positive t.u &&& atSite positive t.v) (pairs r)

private def colorsOK (all : ℕ) (turn : ℕ → G → ℕ) (blocked : Vector ℕ 101)
    (cap : ℕ) (s : Sheet) : Bool :=
  if s.possible = 0 then true else
    decide (s.possible &&& (all ^^^ unionWords (numeral all s.planes) (List.range cap))=0 ∧
      ∀ r : G, r≠0 → s.possible &&& turn s.possible r &&&
        sameColor all s.planes (s.planes.map fun v => turn v r) &&& (all ^^^ atSite blocked r)=0)

private theorem colors_ok (n p cap : ℕ) (s : Sheet) :
    colorsOK (fence n 101) (spin n) (table (pairWord n p)) cap s =
    decide (outOfRange n cap s = 0 ∧ ∀ r : G, r≠0 → collision n p s r = 0) := by
  apply Bool.eq_iff_iff.mpr
  by_cases zero : s.possible = 0 <;> simp [colorsOK,zero,outOfRange,collision]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

private def fastSheet (all z singles_ : ℕ) (turn : ℕ → G → ℕ) (blocked : Vector ℕ 101)
    (scope cap : ℕ) (s : Sheet) : Bool :=
  let absent := all &&& (all ^^^ s.possible) &&& (all ^^^ z) &&& (all ^^^ singles_)
  decide (scope &&& absent=0) && colorsOK all turn blocked cap s

private theorem sheet_ok (n p z scope cap : ℕ) (s : Sheet) :
    fastSheet (fence n 101) z (singleWord n p) (spin n) (table (pairWord n p)) scope cap s =
    decide (sheetChecks n p z scope cap s) := by
  apply Bool.eq_iff_iff.mpr
  simp [fastSheet,colors_ok,sheetChecks,missing]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

def layoutChecksFast (t : Layout) (mode : ℕ) (wide narrow : Sheet) (m k : ℕ) : Bool :=
  let all := fence t.rows 101
  let turn := rot all (lowMasks t.rows)
  let positive := table (turn t.present)
  let singles_ := singlesFrom positive
  let blocked := table (pairsFrom positive)
  let sheet := fastSheet all t.absent singles_ turn blocked
  decide (turn mode 1=mode) && sheet mode m wide &&
    sheet (squareScope t.rows mode) k narrow

theorem layoutChecksFast_eq (t : Layout) (mode : ℕ) (wide narrow : Sheet) (m k : ℕ) :
    layoutChecksFast t mode wide narrow m k = decide (spin t.rows mode 1=mode ∧
      sheetChecks t.rows t.present t.absent mode m wide ∧
      sheetChecks t.rows t.present t.absent (squareScope t.rows mode) k narrow) := by
  have turns (n : ℕ) : rot (fence n 101) (lowMasks n) = spin n := by
    funext w r
    exact rot_ok n w r
  have one (n p : ℕ) : singlesFrom (table (spin n p)) = singleWord n p := by
    simp [singlesFrom,singleWord]
  have two (n p : ℕ) : pairsFrom (table (spin n p)) = pairWord n p := by
    funext r
    simp [pairsFrom,pairWord]
  apply Bool.eq_iff_iff.mpr
  simp [layoutChecksFast,turns,one,two,sheet_ok,and_assoc]

#print axioms layoutChecksFast_eq
end Erdos142Streaming
