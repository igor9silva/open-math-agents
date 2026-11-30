import CoberturaDosVinteEDoisQuadrados
import TresOrbitasDeQuadrados101
import PalavraComVinteEDoisW583397
import PalavraComVinteEDoisW1279737
import PalavraComVinteEDoisW1335759
import PalavraComVinteEDoisW1481521
import PalavraComVinteEDoisW2385369

/-! The certified residual forest forces the exact 150 labelled sets
which meet the fixed nonzero squares in at least 22 points. -/
namespace Erdos142SquareOrbits
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142Streaming Erdos142TwentyTwoSquares Erdos142QuarticRigidity
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 80000
set_option maxHeartbeats 0

theorem five_candidates (B : Finset G) (safe : Free B) (large : 31≤B.card)
    (many : 22≤(half∩B).card) (sel : quarterWord B∈selectedWords) : B∈candidates := by
  simp only [selectedWords,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with h|h|h|h|h
  · rw [PalavraComVinteEDoisW583397.classify B safe large many h]
    exact member.mpr ⟨2,71,by decide +kernel,by decide +kernel⟩
  · rw [PalavraComVinteEDoisW1279737.classify B safe large many h]
    exact member.mpr ⟨1,33,by decide +kernel,by decide +kernel⟩
  · rw [PalavraComVinteEDoisW1335759.classify B safe large many h]
    exact member.mpr ⟨2,49,by decide +kernel,by decide +kernel⟩
  · rw [PalavraComVinteEDoisW1481521.classify B safe large many h]
    exact member.mpr ⟨0,78,by decide +kernel,by decide +kernel⟩
  · rw [PalavraComVinteEDoisW2385369.classify B safe large many h]
    exact member.mpr ⟨0,30,by decide +kernel,by decide +kernel⟩

private theorem from_dense (acc : Ledger 30 21) (checked : covers acc otherRequired=true)
    (A : Finset G) (safe : Free A) (large : 31≤A.card)
    (many : 22≤(half∩A).card) (dense : 11≤(quarter∩A).card) : A∈candidates := by
  obtain ⟨j,least⟩:=least_physical_turn A
  let s:G:=(16:G)^j.val
  have nz : s≠0:=pow_ne_zero _ (by decide)
  have stable : ∀ r : Fin 25, (16:G)^r.val∈half ∧ dilate ((16:G)^r.val) half=half := by decide +kernel
  let B:=turned A j
  have sf : Free B:=free_pull A safe s 0 nz
  have sz : B.card=A.card:=card_map _
  have q : 22≤(half∩B).card := by
    rwa [show (half∩B).card=(half∩A).card by
      change (half∩pull A s 0 nz).card=_
      rw [overlap_dilate,(stable j).2]]
  have h : 11≤(quarter∩B).card:=(turned_overlap A j).symm ▸ dense
  have big : 31≤B.card:=sz.symm ▸ large
  have result:=five_candidates B sf big q (canonical_is_selected acc checked sf big q h least)
  have unturn : moved B s 0=A:=moved_from_pull A s 0 nz
  exact unturn ▸ closed_under_scale result (stable j).1

theorem exact_slice (acc : Ledger 30 21) (checked : covers acc otherRequired=true) (A : Finset G) :
    Free A ∧ 31≤A.card ∧ 22≤(half∩A).card ↔ A∈candidates := by
  constructor
  · rintro ⟨sf,big,many⟩
    by_cases dense : 11≤(quarter∩A).card
    · exact from_dense acc checked A sf big many dense
    · have nz : (4:G)≠0:=by decide
      let B:=pull A 4 0 nz
      have sz : B.card=A.card:=card_map _
      have q : 22≤(half∩B).card := by
        change 22≤(half∩pull A 4 0 nz).card
        rwa [overlap_dilate,template_facts.2.2.2.2]
      have split : (half∩A).card ≤ (quarter∩A).card+(dilate 4 quarter∩A).card := by
        rw [half,union_inter_distrib_right]
        exact card_union_le _ _
      have h : 11≤(quarter∩B).card := by
        change 11≤(quarter∩pull A 4 0 nz).card
        rw [overlap_dilate]
        omega
      have result:=from_dense acc checked B (free_pull A sf 4 0 nz) (sz.symm ▸ big) q h
      exact (moved_from_pull A 4 0 nz) ▸ closed_under_scale result (by decide +kernel : (4:G)∈half)
  · intro mem
    obtain ⟨safe,sz,q⟩:=candidate_facts mem
    exact ⟨safe,sz.ge,q.ge⟩

theorem square_cap (acc : Ledger 30 21) (checked : covers acc otherRequired=true)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) : (half∩A).card≤22 := by
  by_contra! h
  have member_ := (exact_slice acc checked A).mp ⟨safe,large,by omega⟩
  have := (candidate_facts member_).2.2
  omega

#print axioms five_candidates
#print axioms exact_slice
#print axioms square_cap
end Erdos142SquareOrbits
