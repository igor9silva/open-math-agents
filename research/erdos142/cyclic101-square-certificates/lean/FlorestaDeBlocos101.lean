import PartesDeBlocos101
import ArvoreDeBlocos101
import UniaoDeExclusoesDosQuartos

/-! Check the different starting words and the two color budgets of an
entire forest using packed field operations. -/
namespace Erdos142Packed
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142ParallelColors (Cases splice splice_left splice_right unionWords union_bit)
open Erdos142QuarterForest (Forest Exclusion)
set_option maxHeartbeats 2400000

def wordSites (w : ℕ) (v : Bool) := unionWords (fun i : ℕ => 2^(point i).val)
  ((List.range 25).filter fun i => w.testBit i==v)

private theorem root_member {A : Finset G} {x : G} {v : Bool}
    (hit : (wordSites (quarterWord A) v).testBit x.val=true) : decide (x∈A)=v := by
  obtain ⟨i,hi,digit⟩:=(union_bit _ _ _).mp hit
  obtain ⟨inside,mark⟩:=List.mem_filter.mp hi
  have hi':=List.mem_range.mp inside
  have eq : point i=x:=ZMod.val_injective 101 (of_decide_eq_true
    (by simpa only [Nat.testBit_two_pow] using digit))
  have read : (quarterWord A).testBit i=decide (point i∈A) := by
    rw [Bool.eq_iff_iff,word_bit];simp [hi']
  exact eq ▸ (read.symm.trans (eq_of_beq mark))

def forestLayout : Forest → Layout
  | .root w c => layout c (wordSites w true) (wordSites w false)
  | .join l r => join (forestLayout l) (forestLayout r)

private theorem left_word {j n : ℕ} (row : j<n) (a b : ℕ) (x : G) :
    readAt (splice (128*n) a b) j x=readAt a j x := by
  have small:=ZMod.val_lt x
  exact splice_left (show position j x.val<128*n by unfold position;omega) a b
private theorem right_word (j n a b : ℕ) (x : G) :
    readAt (splice (128*n) a b) (n+j) x=readAt b j x := by
  change (splice (128*n) a b).testBit (position (n+j) x.val)=b.testBit (position j x.val)
  rw [show position (n+j) x.val=128*n+position j x.val by unfold position;omega,splice_right]

theorem forest_pick (f : Forest) (A : Finset G) (member : f.Has (quarterWord A)) :
    ∃ j<(forestLayout f).rows,Compatible (forestLayout f) j A := by
  induction f with
  | root w c =>
    change quarterWord A=w at member
    subst w
    apply layout_pick
    · intro x h;exact of_decide_eq_true (root_member h)
    · intro x hx
      apply Bool.eq_false_iff.mpr
      intro h
      exact of_decide_eq_false (root_member h) hx
  | join l r il ir =>
    rcases member with hl|hr
    · obtain ⟨j,hj,pos,neg⟩:=il hl
      refine ⟨j,by change j<(forestLayout l).rows+(forestLayout r).rows;omega,?_,?_⟩
      · intro x hx
        exact pos x (by simpa only [forestLayout,join,left_word hj] using hx)
      · intro x hx
        simpa only [forestLayout,join,left_word hj] using neg x hx
    · obtain ⟨j,hj,pos,neg⟩:=ir hr
      refine ⟨(forestLayout l).rows+j,by change _<(forestLayout l).rows+(forestLayout r).rows;omega,?_,?_⟩
      · intro x hx
        exact pos x (by simpa only [forestLayout,join,right_word] using hx)
      · intro x hx
        simpa only [forestLayout,join,right_word] using neg x hx

def certifiedForest (f : Forest) (t : Layout) (mode : ℕ) (g q : Sheet) (m k bits page : ℕ)
    (paths : forestLayout f=t) (flat : spin t.rows mode 1=mode)
    (wide : sheetChecks t.rows t.present t.absent mode m g)
    (narrow : sheetChecks t.rows t.present t.absent (squareScope t.rows mode) k q) :
    Exclusion m k bits page where
  mask:=f.markers bits page
  holds A safe loc hit:=by
    rw [←loc] at hit
    obtain ⟨j,hj,known,excluded⟩:=forest_pick f A (f.has_of_bit hit)
    rw [paths] at hj known excluded
    exact two_caps hj known excluded safe flat wide narrow

#print axioms certifiedForest
end Erdos142Packed
