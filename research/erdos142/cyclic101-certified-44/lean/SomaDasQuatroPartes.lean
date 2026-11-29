import PositividadePorPaginas
import ArvoreDaMedia
namespace Erdos142Polynomial
open Erdos142BitSliced
def combinePlanes (k b page guard pad : ℕ) (rs : Runs) (a h c d : List ℕ) :=
  let col := mixedCol k b page
  let ones := allWord k
  let extra : Expr := .leaf ⟨List.ofFn (fun i : Fin (guard+1) => pad.testBit i.val),false,[],0,0,0⟩
  ((addPlanes (extra.planes ones col) (addPlanes (addPlanes a h 0) (addPlanes c d 0) 0) 0).getD guard 0 ||| badWord col rs)==ones
theorem page_four (k b page guard pad : ℕ) (rs : Runs) (a h c d : Expr) :
    pageTest k b page guard pad rs (.plus (.plus a h) (.plus c d)) =
    combinePlanes k b page guard pad rs (a.planes (allWord k) (mixedCol k b page))
      (h.planes (allWord k) (mixedCol k b page)) (c.planes (allWord k) (mixedCol k b page))
      (d.planes (allWord k) (mixedCol k b page)) := rfl
end Erdos142Polynomial
