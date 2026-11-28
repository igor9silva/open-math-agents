import CopiasPeriodicas
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Sort

/-!
# A finite periodic test gives bounds for the extremal number in the catalogue

Digits start at zero; the extremal function in the catalogue uses [1,n].
The endpoint term L+1 in the conclusion accounts for this convention.
-/
namespace Erdos142Transfer

open Erdos142Periodic

def Lift (A : Set ℕ) : Set ℤ := (fun x : ℕ => (x:ℤ)) '' A

private def runSet (a d k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j => a+j*d)

private theorem is_ap {a d k : ℕ} (hd : 0 < d) :
    (↑(runSet a d k) : Set ℕ).IsAPOfLength k := by
  refine ⟨a,d,?_,?_⟩
  · have f : Function.Injective (fun j : ℕ => a+j*d) := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    rw [ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,runSet,
      Finset.card_image_of_injective _ f,Finset.card_range]
  · ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨i, by exact_mod_cast Finset.mem_range.mp hi, by simp⟩
    · rintro ⟨i,hi,rfl⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by exact_mod_cast hi),by simp⟩

/-- Ordinary positive-step integer runs in a lift describe the catalogue's
exact finite-length predicate on the natural numbers. -/
theorem lift_free_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    RunFree (k:ℤ) (Lift S) ↔ S.IsAPOfLengthFree k := by
  constructor
  · intro free t sub
    rintro ⟨a,d,card,form⟩
    by_cases zero : d=0
    · subst d
      have one : t={a} := by
        ext y
        rw [form]
        constructor
        · rintro ⟨_,_,rfl⟩;simp
        · rintro rfl
          exact ⟨0,by exact_mod_cast (show 0<k by omega),by simp⟩
      simpa [one] using card.ge
    · exfalso
      apply free
      refine ⟨a,d,by exact_mod_cast (show 0<d by omega),?_⟩
      intro j hj he
      have jt : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
      have jlt : j.toNat<k := by omega
      refine ⟨a+j.toNat*d,sub ?_,?_⟩
      · rw [form];exact ⟨j.toNat,by exact_mod_cast jlt,by simp⟩
      · push_cast;rw [jt]
  · intro free
    rintro ⟨a,d,hd,all⟩
    obtain ⟨b,hb,ba⟩ := all 0 (by omega) (by omega)
    simp only [zero_mul,add_zero] at ba
    have dd : (d.toNat:ℤ)=d := Int.toNat_of_nonneg hd.le
    have inc : (↑(runSet b d.toNat k) : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,eq⟩ := all i (by exact_mod_cast Nat.zero_le i)
        (by exact_mod_cast Finset.mem_range.mp hi)
      have ss : z=b+i*d.toNat := by
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rwa [dd,ba]
      rwa [← ss]
    have bad := free _ inc (is_ap (by omega : 0<d.toNat))
    have strict : (1:ℕ∞) < k := by exact_mod_cast (show 1<k by omega)
    exact (not_le_of_gt strict) bad

private def shift (c : ℤ) (A : Set ℤ) : Set ℤ := {x | x+c ∈ A}

private theorem shift_free {k c : ℤ} {A : Set ℤ} (hf : RunFree k A) :
    RunFree k (shift c A) := by
  rintro ⟨a,d,hd,run⟩
  apply hf
  refine ⟨a+c,d,hd,?_⟩
  intro j hj he
  rw [show (a+c)+j*d=a+j*d+c by ring]
  exact run j hj he

def digitsProduct (q : ℕ) (A D : Finset ℕ) : Finset ℕ :=
  (A.product D).image (fun p => 1+(p.1-1)*q+p.2)

private theorem code_cast {i d q : ℕ} (hi : 1 ≤ i) :
    ((1+(i-1)*q+d:ℕ):ℤ)+(-1) = (d:ℤ)+(q:ℤ)*((i:ℤ)-1) := by
  push_cast;rw [Nat.cast_sub hi];push_cast;ring

theorem product_witness {k n L h q : ℕ} (hk : 2 ≤ k) (hh : 0 < h)
    (proper : h < k) (enough : k ≤ 2*h) (room : L < q)
    {D A : Finset ℕ} (digits : D ⊆ Finset.Icc 0 L)
    (test : RunFree (k:ℤ) (Copies (q:ℤ) (h:ℤ) (Lift (D : Set ℕ))))
    (bounded : A ⊆ Finset.Icc 1 n) (free : (A : Set ℕ).IsAPOfLengthFree k) :
    digitsProduct q A D ⊆ Finset.Icc 1 ((n-1)*q+L+1) ∧
    (↑(digitsProduct q A D) : Set ℕ).IsAPOfLengthFree k ∧
    (digitsProduct q A D).card = D.card*A.card := by
  have qp : (0:ℤ)<q := by omega
  have slot {d : ℕ} (hd : d∈D) : (d:ℤ)<q := by
    have := (Finset.mem_Icc.mp (digits hd)).2;omega
  constructor
  · intro y hy
    obtain ⟨⟨i,d⟩,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi,hd⟩ := Finset.mem_product.mp hp
    have cap := (Finset.mem_Icc.mp (bounded hi)).2
    have u := (Finset.mem_Icc.mp (digits hd)).2
    have power := Nat.mul_le_mul_right q (show i-1 ≤ n-1 by omega)
    apply Finset.mem_Icc.mpr
    dsimp;omega
  constructor
  · let rows := shift 1 (Lift (A : Set ℕ))
    have rowfree : RunFree (k:ℤ) rows := shift_free ((lift_free_iff hk _).2 free)
    have allfree := (test_iff_all_rows qp (by exact_mod_cast hh) (by exact_mod_cast proper)
      (by exact_mod_cast enough) (Lift (D : Set ℕ))).1 test rows rowfree
    have moved := shift_free (c := -1) allfree
    apply (lift_free_iff hk _).1
    intro obstruction
    apply moved
    obtain ⟨a,d,hd,run⟩ := obstruction
    refine ⟨a,d,hd,?_⟩
    intro j hj he
    obtain ⟨v,hv,e⟩ := run j hj he
    obtain ⟨⟨i,b⟩,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hb⟩ := Finset.mem_product.mp hp
    have il := (Finset.mem_Icc.mp (bounded hi)).1
    change (↑(1+(i-1)*q+b):ℤ)=a+j*d at e
    rw [← e]
    change (((1+(i-1)*q+b:ℕ):ℤ)+(-1))/(q:ℤ) ∈ rows ∧
      (((1+(i-1)*q+b:ℕ):ℤ)+(-1))%(q:ℤ) ∈ Lift (D : Set ℕ)
    rw [code_cast il,Int.add_mul_ediv_left _ _ qp.ne',Int.add_mul_emod_self_left,
      Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le b) (slot hb),
      Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le b) (slot hb),zero_add]
    exact ⟨⟨i,hi,by simp⟩,⟨b,hb,rfl⟩⟩
  · have inj : Set.InjOn (fun p : ℕ×ℕ => 1+(p.1-1)*q+p.2) ↑(A.product D) := by
      rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
      obtain ⟨him,ham⟩ := Finset.mem_product.mp hi
      obtain ⟨hjm,hbm⟩ := Finset.mem_product.mp hj
      have il := (Finset.mem_Icc.mp (bounded him)).1
      have jl := (Finset.mem_Icc.mp (bounded hjm)).1
      have codes : (a:ℤ)+q*((i:ℤ)-1)=(b:ℤ)+q*((j:ℤ)-1) := by
        calc
          _ = ((1+(i-1)*q+a:ℕ):ℤ)+(-1) := (code_cast (q:=q) (d:=a) il).symm
          _ = ((1+(j-1)*q+b:ℕ):ℤ)+(-1) := congrArg (fun v : ℕ => (v:ℤ)+(-1)) eq
          _ = _ := code_cast jl
      have mods := congrArg (fun z : ℤ => z%(q:ℤ)) codes
      change ((a:ℤ)+q*((i:ℤ)-1))%q = ((b:ℤ)+q*((j:ℤ)-1))%q at mods
      rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le a) (slot ham),
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le b) (slot hbm)] at mods
      have rows := congrArg (fun z : ℤ => z/(q:ℤ)) codes
      change ((a:ℤ)+q*((i:ℤ)-1))/q = ((b:ℤ)+q*((j:ℤ)-1))/q at rows
      rw [Int.add_mul_ediv_left _ _ qp.ne',Int.add_mul_ediv_left _ _ qp.ne',
        Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le a) (slot ham),
        Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le b) (slot hbm)] at rows
      apply Prod.ext <;> dsimp <;> omega
    rw [digitsProduct,Finset.card_image_of_injOn inj,Finset.product_eq_sprod,Finset.card_product,
      Nat.mul_comm]

/-- A test with h consecutive copies suffices for every n. Taking
h=ceil(k/2) gives the smallest uniform test. -/
theorem extremal_transfer {k L h q : ℕ} (hk : 2 ≤ k) (hh : 0 < h)
    (proper : h < k) (enough : k ≤ 2*h) (room : L < q) (D : Finset ℕ)
    (digits : D ⊆ Finset.Icc 0 L)
    (test : RunFree (k:ℤ) (Copies (q:ℤ) (h:ℤ) (Lift (D : Set ℕ)))) (n : ℕ) :
    D.card * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k ((n-1)*q+L+1) := by
  let sizes (m : ℕ) : Set ℕ := {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 m)
    (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have bounded (m : ℕ) : BddAbove (sizes m) := by
    refine ⟨(Finset.Icc 1 m).card, ?_⟩
    rintro t ⟨B,hB,_,rfl⟩
    exact Finset.card_le_card hB
  have nonempty : (sizes n).Nonempty := by
    refine ⟨0,∅,by simp,?_,rfl⟩
    apply (lift_free_iff hk _).1
    rintro ⟨a,d,hd,row⟩
    obtain ⟨b,hb,_⟩ := row 0 (by omega) (by omega)
    simp at hb
  obtain ⟨A,ha,hfree,he⟩ := Nat.sSup_mem nonempty (bounded n)
  obtain ⟨inc,ap,card⟩ := product_witness hk hh proper enough room digits test ha hfree
  change D.card*sSup (sizes n) ≤ sSup (sizes ((n-1)*q+L+1))
  apply le_csSup (bounded _)
  exact ⟨digitsProduct q A D,inc,ap,card.trans (congrArg (D.card*·) he)⟩

#print axioms lift_free_iff
#print axioms product_witness
#print axioms extremal_transfer
end Erdos142Transfer
