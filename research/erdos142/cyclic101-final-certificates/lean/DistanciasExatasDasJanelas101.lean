import TresJanelasSaturadas101
import ContadorBinarioDeIntersecoes

/-! Exact affine distances from each of three narrow saturated configurations
to the union of the sixteen verified 31-point orbits. -/
namespace Erdos142ExactWindowDistances
open Finset Erdos142Reduction Erdos142Classes Erdos142Moments Erdos142ClassOrbits
open Erdos142SaturatedWindows Erdos142OverlapCounter
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def coords (j : Fin 16) : List G := ([[0, 1, 2, 7, 8, 10, 13, 14, 15, 17, 18, 24, 25, 27, 29, 32, 38, 42, 44, 45, 46, 49, 51, 53, 54, 56, 67, 69, 71, 72, 75], [0, 1, 2, 7, 8, 10, 13, 14, 15, 17, 18, 24, 25, 27, 29, 32, 38, 42, 44, 45, 46, 49, 51, 54, 55, 56, 67, 69, 71, 72, 75], [0, 1, 6, 8, 9, 13, 18, 19, 21, 22, 25, 26, 29, 35, 40, 42, 43, 45, 46, 47, 53, 54, 56, 57, 58, 62, 65, 67, 69, 73, 75], [0, 4, 6, 7, 10, 12, 21, 22, 23, 25, 26, 28, 32, 33, 34, 37, 39, 41, 51, 53, 54, 58, 59, 60, 63, 64, 66, 70, 71, 73, 78], [0, 4, 6, 7, 10, 12, 21, 22, 23, 25, 26, 28, 32, 33, 34, 37, 39, 50, 51, 53, 54, 58, 59, 60, 63, 64, 66, 70, 71, 73, 78], [0, 4, 6, 7, 10, 12, 21, 22, 23, 25, 26, 28, 33, 34, 37, 39, 41, 50, 51, 53, 54, 58, 59, 60, 63, 64, 66, 70, 71, 73, 78], [0, 1, 2, 4, 5, 7, 8, 14, 17, 18, 19, 22, 25, 29, 30, 31, 33, 34, 36, 42, 45, 46, 52, 55, 57, 64, 66, 70, 76, 77, 78], [0, 1, 2, 6, 8, 9, 14, 15, 16, 19, 21, 25, 26, 29, 30, 32, 40, 42, 46, 47, 51, 53, 54, 56, 57, 65, 67, 69, 70, 73, 79], [0, 1, 2, 6, 8, 9, 14, 16, 19, 21, 25, 26, 29, 30, 32, 40, 42, 46, 47, 51, 53, 54, 56, 57, 58, 65, 67, 69, 70, 73, 79], [0, 1, 2, 6, 8, 9, 14, 15, 16, 19, 21, 25, 26, 29, 30, 32, 40, 42, 46, 51, 53, 54, 56, 57, 65, 67, 69, 70, 73, 75, 79], [0, 1, 2, 6, 8, 9, 14, 15, 16, 21, 25, 26, 29, 32, 40, 42, 45, 46, 47, 51, 53, 54, 56, 57, 65, 67, 69, 70, 73, 75, 79], [0, 1, 2, 4, 8, 10, 14, 15, 16, 18, 23, 25, 29, 30, 31, 33, 36, 38, 40, 48, 50, 52, 57, 58, 59, 61, 62, 64, 66, 77, 79], [0, 1, 2, 6, 13, 14, 16, 20, 24, 29, 30, 31, 33, 36, 40, 41, 43, 48, 53, 57, 59, 61, 62, 64, 67, 68, 69, 75, 76, 78, 79], [0, 2, 6, 10, 11, 13, 15, 19, 22, 26, 28, 29, 34, 35, 38, 42, 44, 45, 47, 48, 52, 55, 60, 63, 64, 69, 70, 72, 74, 77, 80], [0, 1, 8, 9, 10, 12, 18, 21, 22, 23, 25, 28, 29, 30, 32, 35, 36, 37, 47, 53, 57, 60, 62, 63, 64, 70, 72, 75, 76, 78, 80], [0, 1, 8, 9, 10, 12, 18, 21, 22, 23, 29, 30, 32, 33, 35, 36, 37, 40, 47, 53, 57, 60, 62, 63, 64, 70, 72, 75, 76, 78, 80]] : List (List G)).getD j.val []
private theorem coords_ok : ∀j : Fin 16,(coords j).Nodup ∧ (coords j).toFinset=representative j ∧ (coords j).length=31 := by decide +kernel

private def row (i : Fin 3) (z : G) : ℕ :=
  (mask i >>> z.val ||| mask i <<< (101-z.val)) &&& (2^101-1)

private theorem row_reads : ∀ (i : Fin 3) (z v : G),
    (row i z).testBit v.val=(mask i).testBit (z+v).val := by decide +kernel

private def patterns (i : Fin 3) (j : Fin 16) (u : G) := (coords j).map (fun x=>row i (u*x))
private def high (i : Fin 3) := decide (i.val=2)
def maximum (i : Fin 3) : ℕ := if high i then 24 else 19

private theorem row_count (i : Fin 3) (j : Fin 16) (u v : G) (nz : u≠0) :
    value (pack (patterns i j u)) v.val=((model i) ∩ image (representative j) u v).card := by
  let f : G → G := fun x=>u*x+v
  have inj : Function.Injective f := fun x y h=>mul_left_cancel₀ nz (add_right_cancel h)
  let sel : List G := (coords j).filter (fun x=>(mask i).testBit (f x).val)
  have heq : model i ∩ image (representative j) u v=sel.toFinset.image f := by
    ext x
    simp only [model,mem_inter,mem_filter,mem_univ,true_and,Erdos142Moments.image,
      Finset.mem_image,sel,List.mem_toFinset,List.mem_filter,←(coords_ok j).2.1,f]
    constructor
    · rintro ⟨hit,y,mem,rfl⟩
      exact ⟨y,⟨mem,hit⟩,rfl⟩
    · rintro ⟨y,⟨mem,hit⟩,rfl⟩
      exact ⟨hit,y,mem,rfl⟩
  rw [heq,Finset.card_image_of_injective _ inj,List.toFinset_card_of_nodup ((coords_ok j).1.filter _)]
  rw [read_pack _ _ (by simp [patterns,(coords_ok j).2.2])]
  rw [patterns,List.countP_map]
  simp only [Function.comp_def,row_reads,List.countP_eq_length_filter,sel,f]

private def test (j : Fin 16) : Prop := ∀(i : Fin 3) (u : G), u≠0 →
    exceeds (high i) (pack (patterns i j u))=0
private instance (j : Fin 16) : Decidable (test j) := by unfold test; infer_instance

private theorem row0 : test 0 := by decide +kernel
private theorem row1 : test 1 := by decide +kernel
private theorem row2 : test 2 := by decide +kernel
private theorem row3 : test 3 := by decide +kernel
private theorem row4 : test 4 := by decide +kernel
private theorem row5 : test 5 := by decide +kernel
private theorem row6 : test 6 := by decide +kernel
private theorem row7 : test 7 := by decide +kernel
private theorem row8 : test 8 := by decide +kernel
private theorem row9 : test 9 := by decide +kernel
private theorem row10 : test 10 := by decide +kernel
private theorem row11 : test 11 := by decide +kernel
private theorem row12 : test 12 := by decide +kernel
private theorem row13 : test 13 := by decide +kernel
private theorem row14 : test 14 := by decide +kernel
private theorem row15 : test 15 := by decide +kernel
private theorem all_rows (j : Fin 16) : test j := by
  fin_cases j <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11 | exact row12 | exact row13 | exact row14 | exact row15

theorem upper (i : Fin 3) {B : Finset G} (known : B∈family univ) :
    (model i ∩ B).card ≤ maximum i := by
  obtain ⟨j,_,u,v,nz,rfl⟩:=mem_family.mp known
  rw [←row_count i j u v nz]
  exact within (all_rows j i u nz) v.val

private def best (i : Fin 3) : Fin 16 × G × G :=
  ([(13,45,49),(10,16,93),(14,97,48)] : List (Fin 16 × G × G)).getD i.val (0,1,0)

private theorem attained : ∀i : Fin 3,
    let p:=best i
    p.2.1≠0 ∧ (model i ∩ image (representative p.1) p.2.1 p.2.2).card=maximum i := by decide +kernel

theorem sharp (i : Fin 3) : ∃B∈family univ,(model i ∩ B).card=maximum i := by
  let p:=best i
  exact ⟨image (representative p.1) p.2.1 p.2.2,
    mem_family.mpr ⟨p.1,mem_univ _,p.2.1,p.2.2,(attained i).1,rfl⟩,(attained i).2⟩

private theorem family_card {B : Finset G} (known : B ∈ family univ) : B.card=31 := by
  obtain ⟨j,_,u,v,nz,rfl⟩:=mem_family.mp known
  have inj : Function.Injective (fun x : G => u*x+v) :=
    fun x y h=>mul_left_cancel₀ nz (add_right_cancel h)
  exact (Finset.card_image_of_injective _ inj).trans (Erdos142Classes.size j)

private theorem edit_counts (i : Fin 3) {B : Finset G} (known : B ∈ family univ) :
    (model i \ B).card + (model i ∩ B).card=Erdos142SaturatedWindows.size i ∧
    (B \ model i).card + (model i ∩ B).card=31 := by
  constructor
  · exact (card_sdiff_add_card_inter _ _).trans (valid i).2.1
  · rw [inter_comm,card_sdiff_add_card_inter,family_card known]

theorem exact_edits (i : Fin 3) :
    (∀B ∈ family univ, Erdos142SaturatedWindows.size i - maximum i ≤ (model i \ B).card ∧
      31 - maximum i ≤ (B \ model i).card) ∧
    ∃ B ∈ family univ, (model i \ B).card=Erdos142SaturatedWindows.size i-maximum i ∧
      (B \ model i).card=31-maximum i := by
  constructor
  · intro B known
    have facts:=edit_counts i known
    have bound:=upper i known
    omega
  · obtain ⟨B,h,eq⟩:=sharp i
    refine ⟨B,h,?_⟩
    have facts:=edit_counts i h
    omega

#print axioms upper
#print axioms sharp
#print axioms exact_edits
end Erdos142ExactWindowDistances
