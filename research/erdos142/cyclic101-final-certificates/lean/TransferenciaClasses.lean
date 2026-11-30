import Representantes101
import PrimosPeriodicos
import Transferencia

namespace Erdos142ClassTransfer
open Erdos142Reduction Erdos142Classes Erdos142Prime Erdos142Periodic Erdos142Transfer

/-- Transfer a progression-free set in ZMod 101 through its ordinary digit representatives. -/
theorem transfer {A : Finset G} (free : Free A) {w : ℕ} (small : w < 101)
    (fits : ∀ x ∈ A, x.val ≤ w) (n : ℕ) :
    A.card * Set.IsAPOfLengthFree.maxCard 4 n ≤
      Set.IsAPOfLengthFree.maxCard 4 ((n-1)*101+(w+1)) := by
  let D := A.image ZMod.val
  have size : D.card=A.card := Finset.card_image_of_injective A (ZMod.val_injective _)
  have room : D ⊆ Finset.Icc 0 w := by
    rintro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,fits x hx⟩
  have recover {s : ℤ} (mem : s % 101 ∈ Lift (D : Set ℕ)) : (s : G) ∈ A := by
    obtain ⟨v,hv,eq⟩ := mem
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    have cast := congrArg (fun z : ℤ => (z : G)) eq
    change (((x.val : ℕ) : ℤ) : G) = ((s % (101 : ℕ) : ℤ) : G) at cast
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.intCast_mod] at cast
    exact cast ▸ hx
  have cyc : CyclicFree 4 101 (Lift (D : Set ℕ)) := by
    rintro ⟨a,d,_,_,hd,lt,run⟩
    have dnz : (d : G) ≠ 0 := fun h =>
      (not_le.mpr lt) (Int.le_of_dvd hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d 101).mp h))
    apply free (a : G) (d : G) dnz
    exact ⟨by simpa using recover (run 0 (by decide) (by decide)),
      by simpa using recover (run 1 (by decide) (by decide)),
      by simpa using recover (run 2 (by decide) (by decide)),
      by simpa using recover (run 3 (by decide) (by decide))⟩
  have tested := (copies_test (k:=4) (q:=101) (h:=2)
    (by decide) (by decide) (by decide) (by decide) (Lift (D : Set ℕ))).2 cyc
  have claim := extremal_transfer (h:=2) (by decide : 2 ≤ 4) (by decide)
    (by decide) (by decide) small D room tested n
  simpa only [size,Nat.add_assoc] using claim

/-- The first orbit representative fits in 76 consecutive positions. -/
theorem transfer_76 (n : ℕ) : 31 * Set.IsAPOfLengthFree.maxCard 4 n ≤
    Set.IsAPOfLengthFree.maxCard 4 ((n-1)*101+76) := by
  have ht := transfer (free 0) (by decide : 75 < 101)
    (by decide +kernel : ∀ x ∈ representative 0, x.val ≤ 75) n
  simpa only [Erdos142Classes.size] using ht

#print axioms transfer_76
end Erdos142ClassTransfer
