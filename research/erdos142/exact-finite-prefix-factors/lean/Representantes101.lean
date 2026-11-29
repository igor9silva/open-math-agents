import Momentos101
import Mathlib.Tactic.FinCases

/-! Sixteen pairwise affinely inequivalent sets of 31 residues without a four-term progression. -/
namespace Erdos142Classes
open Erdos142Reduction Erdos142Moments
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def masks : List ℕ := [
    45600453371974824420743,
    45600480393572588643719,
    48003571451185970553667,
    315321466712901527016657,
    315321467836602410603729,
    315321467838797138891985,
    530178056180120394023351,
    615863243307656581595975,
    615863531538032733274951,
    653642175029876254950215,
    653642175205797041128263,
    755678803227285964309783,
    1021090272117862775742535,
    1385453130961608346479685,
    1630430616197750168229635,
    1630430616198857967802115]

private def labels : List ℕ := [66, 42, 90, 7, 48, 54, 85, 80, 67, 97, 12, 53, 59, 77, 35, 49]

private def code (i : Fin 16) := masks.getD i.val 0
private def marked (i : Fin 16) (x : G) := (code i).testBit x.val
def representative (i : Fin 16) : Finset G := Finset.univ.filter (fun x : G => marked i x = true)

theorem size (i : Fin 16) : (representative i).card=31 := by
  revert i
  decide +kernel

private def clean (m : ℕ) : Prop :=
  ∀ a d : G, d ≠ 0 → ¬(m.testBit a.val=true ∧ m.testBit (a+d).val=true ∧
    m.testBit (a+2*d).val=true ∧ m.testBit (a+3*d).val=true)

private theorem certified0 : clean 45600453371974824420743 := by
  unfold clean
  decide +kernel

private theorem certified1 : clean 45600480393572588643719 := by
  unfold clean
  decide +kernel

private theorem certified2 : clean 48003571451185970553667 := by
  unfold clean
  decide +kernel

private theorem certified3 : clean 315321466712901527016657 := by
  unfold clean
  decide +kernel

private theorem certified4 : clean 315321467836602410603729 := by
  unfold clean
  decide +kernel

private theorem certified5 : clean 315321467838797138891985 := by
  unfold clean
  decide +kernel

private theorem certified6 : clean 530178056180120394023351 := by
  unfold clean
  decide +kernel

private theorem certified7 : clean 615863243307656581595975 := by
  unfold clean
  decide +kernel

private theorem certified8 : clean 615863531538032733274951 := by
  unfold clean
  decide +kernel

private theorem certified9 : clean 653642175029876254950215 := by
  unfold clean
  decide +kernel

private theorem certified10 : clean 653642175205797041128263 := by
  unfold clean
  decide +kernel

private theorem certified11 : clean 755678803227285964309783 := by
  unfold clean
  decide +kernel

private theorem certified12 : clean 1021090272117862775742535 := by
  unfold clean
  decide +kernel

private theorem certified13 : clean 1385453130961608346479685 := by
  unfold clean
  decide +kernel

private theorem certified14 : clean 1630430616197750168229635 := by
  unfold clean
  decide +kernel

private theorem certified15 : clean 1630430616198857967802115 := by
  unfold clean
  decide +kernel

private theorem check (i : Fin 16) : clean (code i) := by
  fin_cases i
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
  · exact certified5
  · exact certified6
  · exact certified7
  · exact certified8
  · exact certified9
  · exact certified10
  · exact certified11
  · exact certified12
  · exact certified13
  · exact certified14
  · exact certified15

theorem free (i : Fin 16) : Free (representative i) := by
  rintro a d nd ⟨h0,h1,h2,h3⟩
  have mem {x : G} (h : x ∈ representative i) : marked i x = true :=
    (Finset.mem_filter.mp h).2
  exact check i a d nd ⟨mem h0,mem h1,mem h2,mem h3⟩

private theorem label_correct (i : Fin 16) :
    signature (representative i) = (labels[i.val]! : G) := by
  revert i
  decide +kernel

private theorem label_injective : ∀ i j : Fin 16, (labels[i.val]! : G) = labels[j.val]! → i=j := by
  decide +kernel

/-- Equality of affine images of two representatives forces their indices to agree. -/
theorem independent {i j : Fin 16} {u v s t : G} (hu : u≠0) (hs : s≠0)
    (same : image (representative i) u v = image (representative j) s t) : i=j := by
  apply label_injective
  rw [←label_correct,←label_correct,←signature_image (representative i) u v hu,
      ←signature_image (representative j) s t hs,same]

#print axioms independent
#print axioms size
#print axioms free

end Erdos142Classes
