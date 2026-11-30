import AtlasDoQuarto
import IndicesDasTabelas

/-! A dense row in the quarter template can be recovered from an explicit
list of binary labels. Adding a fixed bias moves the desired threshold to 16. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142DenseHalves Erdos142ParallelSets Erdos142BitSliced Erdos142Reduction
set_option maxHeartbeats 2400000

def screened (k b p : ℕ) (bias : List Bool) : ℕ :=
  let col := mixedCol k b p
  let ones := allWord k
  let count := addPlanes (tally.planes col) (maskWeight bias ones) 0
  count.getD 4 0 &&& (ones ^^^ bad col edges)

theorem classified {k b : ℕ} (length_ : k+b=25) (bias : List Bool) (smallBias : number bias≤6)
    (words : List ℕ) (bounded : ∀ w∈words,w<2^25)
    (pages : ∀ p : Fin (2^b),screened k b p.val bias &&& listed k p.val words=screened k b p.val bias)
    (A : Finset K) (safe : Free A) (heavy : 16≤(quarter∩A).card+number bias) :
    ∃ w∈words,∀ i<25,w.testBit i=decide (point i∈A) := by
  let v (i : ℕ) := decide (point i∈A)
  obtain ⟨p,hp,j,hj,rep⟩:=realizes_mixed k b v
  rw [length_] at rep
  let col:=mixedCol k b p
  let ones:=allWord k
  have on : ones.testBit j=true := by simp [ones,allWord,hj]
  have count : (tally.sites.filter (fun i => (col i).testBit j))=tally.sites.filter v :=
    List.filter_congr (fun i hi => rep i (geometry.2.2.2.1 i hi))
  have sz : (tally.sites.filter v).length=(quarter∩A).card := (selected_count A).symm
  have upper := List.length_filter_le v tally.sites
  rw [geometry.2.2.1,sz] at upper
  let ws:=addPlanes (tally.planes col) (maskWeight bias ones) 0
  have value : place ws j=(quarter∩A).card+number bias := by
    simp only [ws,add_exact,count_exact,count,sz,mask_exact,on,Bool.toNat_true,Nat.mul_one,
      Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
  have top : (ws.getD 4 0).testBit j=true := by
    rw [←read_plane,value]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt heavy
    omega
  have noEdge : (bad col edges).testBit j=false := by
    rw [bad_exact,List.any_eq_false]
    intro e he
    rw [show e.selected (fun i => (col i).testBit j)=false from selected_edges A safe rep e he]
    decide
  have live_ : (screened k b p bias).testBit j=true := by
    change ((ws.getD 4 0) &&& (ones ^^^ bad col edges)).testBit j=true
    rw [Nat.testBit_and,Nat.testBit_xor,on,noEdge,top]
    decide
  have eq := congrArg (fun z : ℕ => z.testBit j) (pages ⟨p,hp⟩)
  change ((screened k b p bias) &&& (listed k p words)).testBit j=(screened k b p bias).testBit j at eq
  simp only [Nat.testBit_and,live_,Bool.true_and] at eq
  obtain ⟨w,hw,block,lane⟩:=locate eq
  refine ⟨w,hw,fun i hi => ?_⟩
  have digit:=packed_digit (k:=k) (b:=b) (w:=w) (i:=i)
    (by rw [length_];exact bounded w hw) (by omega)
  rw [block,lane] at digit
  exact digit.symm.trans (rep i hi)

def masks15 : List ℕ := [1829327,3353535,3930521,5603123,5733171,6711159]
def rotate25 (m h : ℕ) := (m <<< h)%2^25 ||| (m >>> (25-h))
def orbitWords (ms : List ℕ) := ms.flatMap (fun m => (List.range 25).map (rotate25 m))
def orbitInclusive (k b p : ℕ) (bias : List Bool) (ms : List ℕ) :=
  screened k b p bias &&& listed k p (orbitWords ms) = screened k b p bias
instance (k b p : ℕ) (bias : List Bool) (ms : List ℕ) : Decidable (orbitInclusive k b p bias ms) :=
  inferInstanceAs (Decidable (_ = _))

def core (m : ℕ) : Finset K := ((range 25).filter (fun i => m.testBit i)).image point

theorem rotation_facts :
    (∀ w∈orbitWords masks15,w<2^25) ∧
    (∀ h i : Fin 25,point ((i.val+h.val)%25)=(16:K)^h.val*point i.val) ∧
    (∀ m∈masks15,∀ h i : Fin 25,(rotate25 m h.val).testBit ((i.val+h.val)%25)=m.testBit i.val) := by
  decide +kernel

theorem reduce_six {k b : ℕ} (length_ : k+b=25)
    (pages : ∀ p : Fin (2^b),orbitInclusive k b p.val [true] masks15)
    (A : Finset K) (safe : Free A) (heavy : 15≤(quarter∩A).card) :
    ∃ m∈masks15,∃ B : Finset K,B.card=A.card ∧ Free B ∧ core m⊆B := by
  obtain ⟨w,hw,word⟩:=classified length_ [true] (by decide) _ rotation_facts.1 pages A safe
    (by change 16≤(quarter∩A).card+1;omega)
  obtain ⟨m,hm,holds⟩:=List.mem_flatMap.mp hw
  obtain ⟨h,hh,rfl⟩:=List.mem_map.mp holds
  have hc:=List.mem_range.mp hh
  have nz : (16:K)^h≠0 := pow_ne_zero _ (by decide)
  refine ⟨m,hm,pull A ((16:K)^h) 0 nz,card_map _,free_pull A safe _ _ _,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨ic,bit⟩:=mem_filter.mp hi
  have il:=mem_range.mp ic
  have rotated:=rotation_facts.2.2 m hm ⟨h,hc⟩ ⟨i,il⟩
  have left:=word ((i+h)%25) (Nat.mod_lt _ (by decide))
  change (rotate25 m h).testBit ((i+h)%25)=m.testBit i at rotated
  rw [rotated,bit] at left
  have mem:=of_decide_eq_true left.symm
  rw [mem_pull,add_zero,←rotation_facts.2.1 ⟨h,hc⟩ ⟨i,il⟩]
  exact mem

end Erdos142QuarterAtlas
