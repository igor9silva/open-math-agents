import LinhasDoCertificadoDeCores

/-! A binary coloring tree may have one exceptional leaf. On that leaf
its path forces the whole prescribed example. Every other leaf is a
fully checked cardinality bound. -/
namespace Erdos142ParallelColors
open Finset Erdos142Reduction
set_option maxHeartbeats 2200000

theorem one_exception {c : Cases} {t : Batch} {root cap : ℕ} {S A : Finset G}
    (cover_bits : t.ones ||| 1=2^c.size-1)
    (rows : ∀ i : Fin 101,row c t root cap i.val)
    (contains_ : ∀ x : G,root.testBit x.val=true → x∈A) (safe : Free A)
    (exception : ∀ x∈S,(permits c root x true).testBit 0=true) :
    A.card≤cap ∨ S⊆A := by
  let j:=c.locate A
  have lt : j<c.size:=c.locate_lt A
  have preset {x : G} (h : (permits c root x true).testBit j=true) : x∈A := by
    by_cases yes : root.testBit x.val=true
    · exact contains_ x yes
    · apply of_decide_eq_true
      apply c.forces_sound A x true
      simpa only [permits,if_neg yes,j] using h
  have all_ (x : G) : pathCheck c t root 0 x ∧ quickCover t x=true ∧ colorCheck t cap x=0 ∧
      ∀ y : G,x.val<y.val → quickPair t x y=true := by
    simpa only [row,ZMod.natCast_zmod_val] using rows ⟨x.val,ZMod.val_lt x⟩
  by_cases on : t.ones.testBit j=true
  · have known : Known t j A := by
      intro x hx;exact preset (subset_bit (all_ x).1.1 hx)
    have neg : Excluded t j A := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro h
      have path:=subset_bit (j:=j) (all_ x).1.2 h
      have forced : (c.forces x false).testBit j=true := by simpa [permits] using path
      exact of_decide_eq_false (c.forces_sound A x false forced) hx
    left
    simpa only [univ_inter] using lane_bound (S:=univ) on known neg safe
      (fun x _ => covered (all_ x).2.1) (fun x _ => (all_ x).2.2.1)
      (fun x _ y _ xy => pair_checked ((all_ x).2.2.2 y xy))
  · have total : (2^c.size-1).testBit j=true := by simp [lt]
    rw [←cover_bits,Nat.testBit_or,Bool.or_eq_true] at total
    have first:=total.resolve_left on
    change ((2:ℕ)^0).testBit j=true at first
    rw [Nat.testBit_two_pow] at first
    have zero : j=0 := (of_decide_eq_true first).symm
    right;intro x hx
    exact preset (zero.symm ▸ exception x hx)

#print axioms one_exception
end Erdos142ParallelColors
