import NormalizaQuadradosDasIncidencias
import Mathlib.Algebra.Field.ZMod
import Reducao101

/-! Arithmetic used in the degree-four cyclic certificate. Powers of two
store tables without any assumptions about the external table generator. -/
namespace Erdos142Gram101
open Finset Erdos142Gram Erdos142AffinePatterns Erdos142AffineMoments Erdos142Reduction
abbrev K := ZMod 101
abbrev Shape := Fin 437
instance primeFact : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2000000

def digit (width i data : ℕ) := (data >>> (width*i)) &&& (2^width-1)

def decodeInt (v : ℕ) : ℤ := if v%2=0 then (v/2:ℕ) else -((v/2:ℕ):ℤ)-1

def signed (width i data : ℕ) : ℤ := decodeInt (digit width i data)

def sumN : ℕ → (ℕ→ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => sumN n f + f n

def allN : ℕ → (ℕ→Bool) → Bool
  | 0, _ => true
  | n+1, f => allN n f && f n

theorem sumN_eq (n : ℕ) (f : ℕ→ℤ) : sumN n f = ∑ i∈range n,f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

theorem sumFin (n : ℕ) (f : ℕ→ℤ) : (∑ i : Fin n,f i.val)=sumN n f := by
  rw [sumN_eq,Fin.sum_univ_eq_sum_range]

theorem sumK (f : ℕ→ℤ) : (∑ i : K,f i.val)=sumN 101 f := sumFin 101 f

theorem allN_true {n : ℕ} {f : ℕ→Bool} (yes : allN n f=true) {i : ℕ} (hi : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨prev,last⟩ := Bool.and_eq_true_iff.mp yes
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact ih prev h
    · exact last

def bitsShape (code : ℕ) : Finset K :=
  ((List.range 4).filterMap (fun j =>
    let point := digit 7 j code
    if point=0 then none else some ((point-1:ℕ):K))).toFinset

def tag (w : ℕ) : Shape := ⟨(digit 9 0 w)%437,Nat.mod_lt _ (by decide)⟩
def scale (w : ℕ) : K := (((w >>> 9) &&& 127 : ℕ):K)
def shift (w : ℕ) : K := (((w >>> 16) &&& 127 : ℕ):K)

def witness (rep : Shape→Finset K) (S : Finset K) (w : ℕ) : Bool :=
  decide (scale w≠0 ∧ transform S (scale w) (shift w)=rep (tag w))

theorem count_of_witness (rep : Shape→Finset K) (A S : Finset K) (w : ℕ)
    (ok : witness rep S w=true) : count A (rep (tag w))=count A S := by
  obtain ⟨nz,eq⟩ := of_decide_eq_true ok
  simpa only [←eq] using same_count A S (scale w) (shift w) nz

theorem extension_all (A S : Finset K) :
    (∑ x : K,count A (insert x S)) = (A.card:ℤ)*count A S := by
  have part : (∑ x∈S,count A (insert x S))=(S.card:ℤ)*count A S := by
    calc
      _ = ∑ _x∈S,count A S := sum_congr rfl (fun x hx => by rw [insert_eq_of_mem hx])
      _ = _ := by simp
  rw [←sum_sdiff (subset_univ S),extension,part]
  ring

theorem count_range (A S : Finset K) : 0 ≤ count A S ∧ count A S ≤ 10100 := by
  have ub : count A S ≤ total (K:=K) (fun _ => (1:ℤ)) := by
    apply Finset.sum_le_sum;intro u _
    apply Finset.sum_le_sum;intro v _
    unfold incidence
    split <;> norm_num
  constructor
  · apply Finset.sum_nonneg;intro u _
    apply Finset.sum_nonneg;intro v _
    unfold incidence
    split <;> norm_num
  · simpa [total_const,ZMod.card] using ub

theorem count_empty (A : Finset K) : count A ∅ = 10100 := by
  have eq (p : K×K) : incidence A ∅ p=1 := by simp [incidence,transform]
  simp only [count,funext eq,total_const,ZMod.card]
  norm_num

theorem count_ap (A : Finset K) (safe : Free A) : count A {0,1,2,3}=0 := by
  apply Finset.sum_eq_zero;intro u hu
  have nz : u≠0 := (mem_erase.mp hu).1
  apply Finset.sum_eq_zero;intro v _
  apply if_neg
  intro sub
  have hit (a : K) (h : a∈({0,1,2,3}:Finset K)) : u*a+v∈A :=
    sub (mem_image_of_mem _ h)
  apply safe v u nz
  refine ⟨by simpa using hit 0 (by simp),by simpa [add_comm] using hit 1 (by simp),?_,?_⟩
  · simpa [mul_comm,add_comm] using hit 2 (by simp)
  · simpa [mul_comm,add_comm] using hit 3 (by simp)

#print axioms extension_all
#print axioms count_ap
end Erdos142Gram101
