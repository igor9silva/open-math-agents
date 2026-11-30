import RodadasDeLayout101
import CompletamentosEmBlocos101
import CatalogoDoNonoQuarto101
import ClassificacaoApenasNosMaximos101

/-! Assemble checked search trees into a coverage certificate for the
unrestricted upper bound and the completeness of all sixteen classes. -/
namespace Erdos142ClassifiedForest
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142Reduction Erdos142DenseHalves Erdos142AffineNormal
open Erdos142ParallelColors (subset_bit)
open Erdos142Streaming (layoutChecksFast layoutChecksFast_eq)
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

def accepts (t : Layout) (mode : ℕ) (wide narrow : Sheet) (ts : List Tag) (m k : ℕ) : Bool :=
  layoutChecksFast {t with absent := t.absent ||| marked ts} mode wide narrow m k &&
    decide (∀q∈ts,correctTag t q)

theorem accepts_sound {f : Forest} {mode m k : ℕ} {wide narrow : Sheet} {ts : List Tag}
    (ok : accepts (forestLayout f) mode wide narrow ts m k=true) (A : Finset G)
    (safe : Free A) (root : f.Has (quarterWord A)) : outcome m k A := by
  simp only [accepts,layoutChecksFast_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact classified rfl ok.1.1 ok.1.2.1 ok.1.2.2 ok.2 A safe root

structure Register (m k : ℕ) where
  masks : Vector ℕ 128
  holds (p : Fin 128) (A : Finset G) (safe : Free A)
    (loc : quarterWord A/2^18=p.val)
    (hit : masks[p.val].testBit (quarterWord A%2^18)=true) : outcome m k A

def blank (m k : ℕ) : Register m k where
  masks := Vector.replicate 128 0
  holds _ _ _ _ hit := by simp at hit

def register {m k : ℕ} (acc : Register m k) (p : Fin 128) (f : Forest)
    (checked : ∀ A : Finset G, Free A → f.Has (quarterWord A) → outcome m k A) :
    Register m k where
  masks := acc.masks.set p.val (acc.masks[p.val] ||| f.markers 18 p.val)
  holds j A safe loc hit := by
    by_cases e : p.val=j.val
    · obtain rfl : p=j := Fin.ext e
      rw [Vector.getElem_set_self,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with old|fresh
      · exact acc.holds p A safe loc old
      · rw [←loc] at fresh
        exact checked A safe (f.has_of_bit fresh)
    · rw [Vector.getElem_set_ne _ _ e] at hit
      exact acc.holds j A safe loc hit

def unite {m k : ℕ} (a b : Register m k) : Register m k where
  masks := Vector.ofFn fun p => a.masks[p.val] ||| b.masks[p.val]
  holds p A safe loc hit := by
    simp only [Vector.getElem_ofFn,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (a.holds p A safe loc) (b.holds p A safe loc)

def complete (acc : Register 30 17) : Bool :=
  decide (∀p : Fin 128,required9 p.val &&& acc.masks[p.val]=required9 p.val)

theorem classification_of_complete (acc : Register 30 17) (finished : complete acc=true) :
    NormalClassification := by
  intro B size safe _ many dense _ minimal
  have front := in_required9 B safe dense minimal
  have limit := word_bounded B
  let p : Fin 128 := ⟨quarterWord B/2^18,by omega⟩
  have h : ∀i : Fin 128,required9 i.val &&& acc.masks[i.val]=required9 i.val :=
    of_decide_eq_true finished
  have present : acc.masks[p.val].testBit (quarterWord B%2^18)=true :=
    subset_bit (s:=required9 p.val) (l:=acc.masks[p.val]) (h p) front
  have conclusion := acc.holds p B safe rfl present
  change B.card ≤ 30 ∨ (half ∩ B).card ≤ 17 ∨ B∈Erdos142ClassOrbits.family univ at conclusion
  rcases conclusion with small|sparse|good
  · omega
  · change 18≤(half∩B).card at many
    omega
  · exact good

theorem large_of_complete (acc : Register 30 17) (finished : complete acc=true)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) :
    A.card=31 ∧ A∈Erdos142ClassOrbits.family univ :=
  large_sets_of_normal_classification (classification_of_complete acc finished) safe large

#print axioms accepts_sound
#print axioms classification_of_complete
#print axioms large_of_complete
end Erdos142ClassifiedForest
