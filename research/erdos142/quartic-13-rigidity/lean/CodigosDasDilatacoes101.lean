import ExemplosEmPalavras101
import ColoracoesEmParalelo

namespace Erdos142QuarticRigidity
open Finset Erdos142Reduction Erdos142SquareExamples Erdos142DenseHalves
open Erdos142ParallelColors (unionWords union_bit)

def dilatedWord (h w : ℕ) := unionWords (fun i : ℕ => 2^(((16:G)^h*(i:G)).val))
  ((List.range 101).filter (fun i => w.testBit i))

theorem decoded_dilation (h w : ℕ) : decoded (dilatedWord h w)=dilate ((16:G)^h) (decoded w) := by
  ext x
  constructor
  · intro hx
    have mark : (dilatedWord h w).testBit x.val=true := (mem_filter.mp hx).2
    obtain ⟨i,hi,digit⟩ := (union_bit _ _ _).mp mark
    obtain ⟨small,hit⟩:=List.mem_filter.mp hi
    have val : (i:G).val=i := ZMod.val_natCast_of_lt (List.mem_range.mp small)
    have eq : ((16:G)^h*(i:G)).val=x.val := by
      simpa [Nat.testBit_two_pow] using digit
    have inside : (i:G)∈decoded w := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change w.testBit (i:G).val=true
      rwa [val]
    exact mem_image.mpr ⟨(i:G),inside,ZMod.val_injective 101 eq⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,(union_bit _ _ _).mpr ⟨y.val,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt y),(mem_filter.mp hy).2⟩
    · simp

theorem decoded_injective_below {u v : ℕ} (hu : u<2^101) (hv : v<2^101)
    (same : decoded u=decoded v) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i<101
  · have val : (i:G).val=i := ZMod.val_natCast_of_lt small
    rw [Bool.eq_iff_iff]
    simpa [decoded,val] using (Finset.ext_iff.mp same (i:G))
  · have le : 2^101≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hu.trans_le le),Nat.testBit_lt_two_pow (hv.trans_le le)]

#print axioms decoded_dilation
#print axioms decoded_injective_below
end Erdos142QuarticRigidity
