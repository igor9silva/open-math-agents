import ContagensSimultaneasDasOrbitas101
import Orbitas101

/-! Four forced clues and a covering of all remaining triples give a lower
bound on the size of a defining set. All alternatives are actual 31-sets. -/
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142SquareExamples Erdos142AffineNormal
open Erdos142ClassOrbits Erdos142Classes Erdos142QuarterAtlas Erdos142Packed
open Erdos142ParallelColors (unionWords union_bit)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Alternate (F : Finset (Finset G)) (R K : Finset G) := ∃ A∈F,A≠R ∧ K⊆A

def pairCover (words : List ℕ) (x y : G) := unionWords id
  (words.filter (fun w => w.testBit x.val && w.testBit y.val))

theorem triple_cover {T : Finset G} {words : List ℕ}
    (cover : ∀ x∈T,∀ y∈T,pairCover words x y &&& fullWord T=fullWord T)
    {x y z : G} (hx : x∈T) (hy : y∈T) (hz : z∈T) :
    ∃ w∈words,x∈decoded w ∧ y∈decoded w ∧ z∈decoded w := by
  have on : (fullWord T).testBit z.val=true := (full_bit _ _).mpr ⟨ZMod.val_lt _,by simpa using hz⟩
  have hit:=congrArg (fun m : ℕ => m.testBit z.val) (cover x hx y hy)
  simp only [Nat.testBit_and,on,Bool.and_true] at hit
  obtain ⟨w,hw,digit⟩:=(union_bit _ _ _).mp hit
  obtain ⟨mem,xy⟩:=List.mem_filter.mp hw
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp xy
  exact ⟨w,mem,by simpa [decoded] using a,by simpa [decoded] using b,by simpa [decoded] using digit⟩

theorem seven_leave_an_alternative {F : Finset (Finset G)} {R M : Finset G}
    (four : M.card=4) (room : 7≤R.card)
    (miss : ∀ x∈M,Alternate F R (R.erase x))
    (three : ∀ x∈R\M,∀ y∈R\M,∀ z∈R\M,∃ A∈F,A≠R ∧ M⊆A ∧ x∈A ∧ y∈A ∧ z∈A)
    {K : Finset G} (sub : K⊆R) (small : K.card≤7) : Alternate F R K := by
  classical
  by_cases has : M⊆K
  · obtain ⟨S,ks,sr,ss⟩:=exists_subsuperset_card_eq sub small room
    have ms : M⊆S := has.trans ks
    have sz : (S\M).card=3 := by rw [card_sdiff_of_subset ms,ss,four]
    obtain ⟨x,y,z,_,_,_,eq⟩:=card_eq_three.mp sz
    have included : ({x,y,z} : Finset G)⊆R\M := by
      rw [←eq]
      intro a ha
      exact mem_sdiff.mpr ⟨sr (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
    obtain ⟨A,inF,ne,mA,xA,yA,zA⟩:=three x (included (by simp)) y (included (by simp)) z (included (by simp))
    refine ⟨A,inF,ne,?_⟩
    intro t ht
    by_cases tm : t∈M
    · exact mA tm
    · have mem : t∈S\M:=mem_sdiff.mpr ⟨ks ht,tm⟩
      rw [eq,mem_insert,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> assumption
  · obtain ⟨x,xM,xK⟩:=Finset.not_subset.mp has
    obtain ⟨A,inF,ne,rest⟩:=miss x xM
    exact ⟨A,inF,ne,fun y hy => rest (mem_erase.mpr ⟨fun eq => xK (eq ▸ hy),sub hy⟩)⟩

structure Witness where
  word : ℕ
  index : Fin 16
  slope : G
  shift : G
  deriving DecidableEq

theorem witness_member {t : Witness} (nz : t.slope≠0)
    (eq : moved (representative t.index) t.slope t.shift=decoded t.word) :
    decoded t.word∈family univ := mem_family.mpr ⟨t.index,mem_univ _,t.slope,t.shift,nz,eq⟩

/-- Bit v is on precisely when pulling the source word by x ↦ u*x+v
contains every clue in the list. All 101 shifts are tested together. -/
def allMarks (w : ℕ) (u : G) : List G → ℕ
  | [] => 2^101-1
  | x::xs => spin 1 w (u*x) &&& allMarks w u xs

theorem marks_at (w : ℕ) (u v : G) (nz : u≠0) (xs : List G) :
    (allMarks w u xs).testBit v.val=true ↔ xs.toFinset⊆Erdos142DenseHalves.pull (decoded w) u v nz := by
  induction xs with
  | nil =>
    have on := (Nat.testBit_two_pow_sub_one 101 v.val).trans (decide_eq_true (ZMod.val_lt v))
    simp only [allMarks,on,List.toFinset_nil,empty_subset,iff_self]
  | cons x xs ih =>
    have sp : (spin 1 w (u*x)).testBit v.val=w.testBit (u*x+v).val := by
      simpa only [readAt,sample,position,Nat.mul_zero,Nat.zero_add,add_comm v] using
        spin_at 1 w 0 v (u*x) (by decide)
    simp [allMarks,Nat.testBit_and,sp,ih,insert_subset_iff,Erdos142DenseHalves.mem_pull,decoded]

theorem eight_distinguish_inside_family {code : Fin 16→ℕ} {index : Fin 16} {xs : List G}
    (representatives : ∀ j,decoded (code j)=representative j)
    (checks : ∀ j (u : G),u≠0 → allMarks (code j) u xs=if j=index ∧ u=1 then 1 else 0)
    {A : Finset G} (known : A∈family univ) (contains : xs.toFinset⊆A) : A=representative index := by
  obtain ⟨j,_,s,t,ns,rfl⟩:=mem_family.mp known
  change xs.toFinset⊆moved (representative j) s t at contains
  change moved (representative j) s t=representative index
  rw [←representatives j,moved_as_pull (decoded (code j)) s t ns] at contains ⊢
  have hit:=(marks_at _ s⁻¹ (-(s⁻¹*t)) (inv_ne_zero ns) xs).mpr contains
  rw [checks j _ (inv_ne_zero ns)] at hit
  split at hit
  · rename_i result
    obtain ⟨rfl,one⟩:=result
    have zeroVal : (-(s⁻¹*t)).val=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    have zero : -(s⁻¹*t)=0 := ZMod.val_injective 101 (zeroVal.trans (by simp))
    rw [zero]
    ext x
    simp [Erdos142DenseHalves.mem_pull,one,representatives]
  · simp at hit

#print axioms seven_leave_an_alternative
#print axioms eight_distinguish_inside_family
end Erdos142DefiningSets
