import ArvoresDoQuartoVazio101
import RodadasDeLayout101
import CatalogoDePalavrasMinimas

/-! A checked colour tree may record one completed anchor. A full record
for each of the three scales implies the global bound outside the quartic class. -/
namespace Erdos142EmptyLedger
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142Packed Erdos142EmptyQuartic Erdos142EmptyTrees
open Erdos142ParallelColors (Cases unionWords union_bit subset_bit)
open Erdos142Streaming (layoutChecksFast layoutChecksFast_eq)
set_option maxHeartbeats 3200000
set_option maxRecDepth 90000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def scaleAt (j : Fin 3) : K := (2:K)^j.val
theorem nonzero (j : Fin 3) : scaleAt j ≠ 0 := pow_ne_zero _ (by decide)

def literals (r : K) (w : ℕ) (v : Bool) : ℕ :=
  unionWords (fun i : ℕ => 2^(r*point i).val)
    ((List.range 25).filter fun i => w.testBit i == v)

private theorem literal_mem {r x : K} {w : ℕ} {v : Bool}
    (h : (literals r w v).testBit x.val=true) :
    ∃i : Fin 25,r*point i.val=x ∧ w.testBit i.val=v := by
  obtain ⟨i,hi,hit⟩ := (union_bit _ _ _).mp h
  obtain ⟨bound,colour⟩ := List.mem_filter.mp hi
  refine ⟨⟨i,List.mem_range.mp bound⟩,ZMod.val_injective 101 ?_,eq_of_beq colour⟩
  exact of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hit)

def holeBits := literals 8 (2^25-1) true

private theorem point_in : ∀i : Fin 25,point i.val∈quarter := by decide +kernel

theorem initial_ok (r : K) (w : ℕ) :
    rootFacts r w (literals r w true) (holeBits ||| literals r w false) := by
  intro x
  refine ⟨fun h => literal_mem h,?_⟩
  intro h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with hole|off
  · obtain ⟨i,eq,_⟩ := literal_mem hole
    exact Or.inl (eq ▸ mem_image_of_mem _ (point_in i))
  · exact Or.inr (literal_mem off)

def fast (j : Fin 3) (w : ℕ) (c : Cases) (s : Sheet) : Bool :=
  let r := scaleAt j
  let t := layout c (literals r w true) (holeBits ||| literals r w false)
  layoutChecksFast t (fence t.rows 101) s ⟨0,[]⟩ 30 0

theorem fast_sound {j : Fin 3} {w : ℕ} {c : Cases} {s : Sheet} (ok : fast j w c s=true)
    (A : Finset K) (free : Free A) (hole : missed A)
    (key : anchorWord (scaleAt j) (nonzero j) A=w) : A.card≤30 := by
  let r := scaleAt j
  let positive := literals r w true
  let negative := holeBits ||| literals r w false
  let t := layout c positive negative
  change layoutChecksFast t (fence t.rows 101) s ⟨0,[]⟩ 30 0=true at ok
  rw [layoutChecksFast_eq] at ok
  obtain ⟨_,⟨coverage,budget,separated⟩,_⟩ := of_decide_eq_true ok
  have full : fence t.rows 101 &&& missing t.rows t.present t.absent s=missing t.rows t.present t.absent s := by
    simp [missing,←Nat.and_assoc]
  have fits : accepts r w positive negative c s=true := by
    simp only [accepts,checkSheet,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨initial_ok r w,full ▸ coverage,budget,separated⟩
  exact sound r (nonzero j) w positive negative c s fits A free hole key

structure Register (j : Fin 3) where
  pages : Vector ℕ 128
  bounds (p : Fin 128) (A : Finset K) (free : Free A) (hole : missed A)
    (page : anchorWord (scaleAt j) (nonzero j) A/2^18=p.val)
    (hit : pages[p.val].testBit (anchorWord (scaleAt j) (nonzero j) A%2^18)=true) : A.card≤30

def blank (j : Fin 3) : Register j where
  pages := Vector.replicate 128 0
  bounds _ _ _ _ _ hit := by simp at hit

def record {j : Fin 3} (z : Register j) (w : ℕ) (p : Fin 128) (pw : w/2^18=p.val)
    (checked : ∀A : Finset K,Free A → missed A → anchorWord (scaleAt j) (nonzero j) A=w → A.card≤30) :
    Register j where
  pages := z.pages.set p.val (z.pages[p.val] ||| 2^(w%2^18))
  bounds k A free hole loc hit := by
    by_cases same : p.val=k.val
    · obtain rfl : p=k := Fin.ext same
      rw [Vector.getElem_set_self,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with old|fresh
      · exact z.bounds p A free hole loc old
      · apply checked A free hole
        let actual := anchorWord (scaleAt j) (nonzero j) A
        have lo : w%2^18=actual%2^18 := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using fresh)
        change actual/2^18=p.val at loc
        change actual=w
        omega
    · rw [Vector.getElem_set_ne _ _ same] at hit
      exact z.bounds k A free hole loc hit

/-- The expected masks are computed from the 25-site geometry, the weight,
and the rotation inequalities. No stored numerical catalogue is assumed. -/
def required10 (p : ℕ) := canonicalPage 18 7 p [false,true,true]

theorem in_required10 (A : Finset K) (safe : Free A) (heavy : 10≤(quarter∩A).card)
    (minimum : ∀h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (required10 (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  apply actual_row (by decide) [false,true,true] (by decide) A safe _ minimum
  change 16≤(quarter∩A).card+6
  omega

def ready {j : Fin 3} (z : Register j) : Bool :=
  decide (∀p : Fin 128,z.pages[p.val]=required10 p.val)

theorem closes_of_ready (book : (j : Fin 3) → Register j)
    (finished : ∀j : Fin 3,ready (book j)=true) : closes := by
  intro r nr B sizeScale size free hole many minimal
  have scaleIndex : ∃j : Fin 3,scaleAt j=r := by
    rcases sizeScale with eq|eq|eq
    · exact ⟨0,eq.symm⟩
    · exact ⟨1,eq.symm⟩
    · exact ⟨2,eq.symm⟩
  obtain ⟨j,rfl⟩ := scaleIndex
  let A := pull B (scaleAt j) 0 nr
  have heavy : 10≤(quarter∩A).card := by simpa only [A,overlap_dilate,level] using many
  have active := in_required10 A (free_pull B free _ _ _) heavy minimal
  have limit := word_bounded A
  let p : Fin 128 := ⟨quarterWord A/2^18,by omega⟩
  have all := of_decide_eq_true (finished j)
  have mark : (book j).pages[p.val].testBit (quarterWord A%2^18)=true :=
    by rwa [all p]
  have cap := (book j).bounds p B free hole rfl mark
  omega

theorem max_of_ready (book : (j : Fin 3) → Register j) (done : ∀j,ready (book j)=true) :
    IsGreatest {n : ℕ | ∃A : Finset K, Free A ∧ missed A ∧ A.card=n} 30 :=
  exact_of_census (closes_of_ready book done)

#print axioms fast_sound
#print axioms max_of_ready
end Erdos142EmptyLedger
