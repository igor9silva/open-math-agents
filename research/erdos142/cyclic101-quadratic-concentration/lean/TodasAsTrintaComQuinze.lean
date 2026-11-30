import UnicaExtensaoDeTrinta
import OrbitaDosQuinze
import QuinzeQuartasPotencias

/-! The complete family of extremizers above the distinguished fourth powers. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142Reduction
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

theorem all_thirties {A : Finset K} (safe : Free A) (large : 30≤A.card)
    (heavy : 15≤(quarter∩A).card) : A∈rotationsOfThirty := by
  obtain ⟨m,hm,h,core_⟩:=physical_rotation A safe heavy
  let u : K := 16^h.val
  have nz : u≠0 := pow_ne_zero _ (by decide)
  let B := pull A u 0 nz
  have sz : B.card=A.card := card_map _
  have bf : Free B := free_pull _ safe _ _ _
  change core m⊆B at core_
  simp only [masks15,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · have upper:=CapacidadeQ1829327.upper bf core_;omega
  · have upper:=CapacidadeQ3353535.upper bf core_;omega
  · have upper:=CapacidadeQ3930521.upper bf core_;omega
  · have form : B=denseExample := UnicaExtensaoDeTrinta.unique_extension bf core_ (by omega)
    exact mem_image.mpr ⟨h.val,mem_range.mpr h.isLt,(recover_dilation nz form).symm⟩
  · have upper:=CapacidadeQ5733171.upper bf core_;omega
  · have upper:=CapacidadeQ6711159.upper bf core_;omega

theorem classified_extremizers (A : Finset K) :
    A∈rotationsOfThirty ↔ Free A ∧ 30≤A.card ∧ 15≤(quarter∩A).card := by
  constructor
  · intro mem
    obtain ⟨good,size,occ⟩:=rotated_valid mem
    exact ⟨good,size.ge,occ.ge⟩
  · rintro ⟨good,large,heavy⟩;exact all_thirties good large heavy

theorem exactly_twenty_five : ∃ F : Finset (Finset K),F.card=25 ∧
    ∀ A : Finset K,A∈F ↔ Free A ∧ 30≤A.card ∧ 15≤(quarter∩A).card :=
  ⟨rotationsOfThirty,rotation_count,classified_extremizers⟩

#print axioms exactly_twenty_five
end Erdos142QuarterAtlas
