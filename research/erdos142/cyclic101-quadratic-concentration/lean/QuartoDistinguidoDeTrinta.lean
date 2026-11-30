import GeometriaDasQuartasPotencias
import QuatroInclinacoes

/-! Only H itself has overlap at least thirteen with the distinguished set. -/
namespace Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Moments Finset
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 11000000
set_option maxRecDepth 100000

private def hits (c v : K) := (quarter.filter (fun x : K =>
  (0x1a9310c897388000340b11000a:ℕ).testBit (c*x+v).val)).card
private def checkSlope (c : K) : Prop := ∀ v : K,13≤hits c v → c=1 ∧ v=0
private instance (c : K) : Decidable (checkSlope c) := by unfold checkSlope;infer_instance
private theorem s1 : checkSlope 1 := by decide +kernel
private theorem s2 : checkSlope 2 := by decide +kernel
private theorem s4 : checkSlope 4 := by decide +kernel
private theorem s8 : checkSlope 8 := by decide +kernel

private theorem translated (u v : K) :
    Erdos142Moments.image quarter u v=(dilate u quarter).image (·+v) := by
  simp [Erdos142Moments.image,dilate,image_image,Function.comp_def]

private theorem hits_card (c v : K) (nc : c≠0) :
    (moved quarter c v∩denseExample).card=hits c v := by
  rw [overlap_pull _ _ _ _ nc]
  unfold hits
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  simp only [mem_inter,mem_pull,denseExample,Erdos142SquareExamples.decoded,mem_filter,
    mem_univ,true_and]

theorem unique_dense_template (u v : K) (nz : u≠0)
    (many : 13≤(Erdos142Moments.image quarter u v∩denseExample).card) :
    Erdos142Moments.image quarter u v=quarter := by
  have useSlope (c : K) (nc : c≠0) (test : checkSlope c) (rep : dilate u quarter=dilate c quarter) :
      Erdos142Moments.image quarter u v=quarter := by
    have equal : Erdos142Moments.image quarter u v=Erdos142Moments.image quarter c v := by
      rw [translated u,translated c,rep]
    have bound : 13≤(moved quarter c v∩denseExample).card := by
      change 13≤(Erdos142Moments.image quarter c v∩denseExample).card
      rw [←equal];exact many
    rw [hits_card c v nc] at bound
    obtain ⟨hc,hv⟩:=test v bound
    exact equal.trans (by rw [hc,hv];exact moved_at_identity quarter)
  rcases quartic_cosets u nz with h|h|h|h
  · exact useSlope 1 (by decide) s1 h
  · exact useSlope 2 (by decide) s2 h
  · exact useSlope 4 (by decide) s4 h
  · exact useSlope 8 (by decide) s8 h

#print axioms unique_dense_template
end Erdos142QuarterAtlas
