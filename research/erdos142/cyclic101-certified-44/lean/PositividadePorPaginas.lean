import PolinomiosDePadroes
namespace Erdos142Polynomial
open Finset Erdos142BitSliced
def pageTest (k b page guard pad : ℕ) (rs : Runs) (e : Expr) : Bool :=
  let col := mixedCol k b page
  let ones := allWord k
  (((padded guard pad e).planes ones col).getD guard 0 ||| badWord col rs)==ones
theorem lowerPaged (k b guard pad : ℕ) (rs : Runs) (e : Expr)
    (fits : e.fits (k+b)=true) (bounded : ∀ s∈rs, s.1+3*s.2<k+b) (check : ∀ p : Fin (2^b), pageTest k b p guard pad rs e=true)
    (v : ℕ→Bool) (free : ∀ s∈rs, ¬(v s.1=true ∧ v (s.1+s.2)=true ∧ v (s.1+2*s.2)=true ∧ v (s.1+3*s.2)=true)) :
    (2:ℤ)^guard ≤ (padded guard pad e).value v+((padded guard pad e).offset:ℤ) := by
  obtain ⟨page,hpage,j,hj,same⟩ := realizes_mixed k b v
  let ones := allWord k
  let col := mixedCol k b page
  let p := padded guard pad e
  have live : ones.testBit j=true := by simp [ones,allWord,hj]
  have good : (badWord col rs).testBit j=false := by
    apply bad_bit
    intro s hs
    have cap := bounded s hs
    simpa only [col,same s.1 (by omega),same (s.1+s.2) (by omega),
      same (s.1+2*s.2) (by omega),same (s.1+3*s.2) cap] using free s hs
  have eq : (p.planes ones col).getD guard 0 ||| badWord col rs = ones := eq_of_beq (check ⟨page,hpage⟩)
  have hit := congrArg (fun z:ℕ => z.testBit j) eq
  simp only [Nat.testBit_or,good,Bool.or_false,live] at hit
  have lb := lower_of_bit _ _ _ hit
  have le : (2:ℤ)^guard≤(place (p.planes ones col) j:ℤ) := by exact_mod_cast lb
  have pf : p.fits (k+b)=true := by simpa [p,padded,Expr.fits] using fits
  rwa [precise p ones col j live,agrees p pf same] at le

#print axioms lowerPaged
end Erdos142Polynomial
