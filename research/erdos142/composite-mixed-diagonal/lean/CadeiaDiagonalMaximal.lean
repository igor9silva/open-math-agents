import ComprimentoDaJanelaDiagonal
import JanelasCheiasDeResiduos

/-! Extend a diagonal run to a maximal chain of holes. All bounds are
in the finite interval, including for a chain reaching an endpoint. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2400000

def Chain (H : Finset ℕ) (a b B : ℕ) := ∀ i,i < B → a+i*b∈H

theorem chain_length {N a b B : ℕ} {H : Finset ℕ} (fit : H⊆Icc 1 N)
    (bp : 0 < b) (one : 0 < B) (all_ : Chain H a b B) : B ≤ N := by
  have aa := mem_Icc.mp (fit (by simpa using all_ 0 one))
  have loc := mem_Icc.mp (fit (all_ (B-1) (by omega)))
  have low := Nat.le_mul_of_pos_right (B-1) bp
  omega

theorem extend_chain {N z b k : ℕ} {H : Finset ℕ} (fit : H⊆Icc 1 N) (bp : 0 < b)
    (kp : 0 < k) (initial : Chain H z b k) :
    ∃ a B m,z=a+m*b ∧ m+k ≤ B ∧ 0 < a ∧ Chain H a b B ∧ a-b∉H ∧ a+B*b∉H := by
  classical
  let admiss (w : ℕ×ℕ) := Chain H w.1 b w.2 ∧ ∃ m,z=w.1+m*b ∧ m+k ≤ w.2
  let F := (Icc 1 N ×ˢ Icc 1 N).filter admiss
  have nonempty : (z,k)∈F := mem_filter.mpr ⟨mem_product.mpr
    ⟨by simpa using fit (initial 0 kp),mem_Icc.mpr ⟨kp,chain_length fit bp kp initial⟩⟩,
    initial,0,by simp,by simp⟩
  obtain ⟨⟨a,B⟩,mem,max_⟩ := exists_max_image F Prod.snd ⟨_,nonempty⟩
  obtain ⟨box,chain,m,start,space⟩ := mem_filter.mp mem
  have limits := mem_product.mp box
  have aa := mem_Icc.mp limits.1
  have bb := mem_Icc.mp limits.2
  have Bp : 0 < B := bb.1
  have bigger {c m' : ℕ} (good : Chain H c b (B+1)) (offset : z=c+m'*b) (span : m'+k ≤ B+1) : False := by
    have cc : c∈Icc 1 N := by simpa using fit (good 0 (by omega))
    have foil : (c,B+1)∈F := mem_filter.mpr ⟨mem_product.mpr ⟨cc,mem_Icc.mpr
      ⟨by omega,chain_length fit bp (by omega) good⟩⟩,good,m',offset,span⟩
    have no : B+1 ≤ B := max_ _ foil;omega
  refine ⟨a,B,m,start,space,aa.1,chain,?_,?_⟩
  · intro left_;have left1 := (mem_Icc.mp (fit left_)).1
    have offset : z=a-b+(m+1)*b := by change z=a+m*b at start;rw [Nat.succ_mul];omega
    apply bigger (m':=m+1) _ offset (by change m+k ≤ B at space;omega)
    intro i hi;cases i with
    | zero => simpa using left_
    | succ i =>
      rw [Nat.succ_mul,show a-b+(i*b+b)=a+i*b by omega]
      exact chain i (by omega)
  · intro right_
    apply bigger (m':=m) _ start (by change m+k ≤ B at space;omega)
    intro i hi;by_cases last_ : i=B
    · simpa [last_] using right_
    · exact chain i (by omega)

theorem chain_residue_budget {p b B a N : ℕ} {H : Finset ℕ}
    (pp : 0 < p) (bp : 0 < b) (one : 0 < B) (room : p*b ≤ N)
    (hit : hits p N H) (chain : Chain H a b B) : b+(B-1) ≤ H.card := by
  classical
  let S := (Ico 1 B).image (fun i => a+i*b)
  have inside : S⊆H := by
    intro y hy;obtain ⟨i,hi,rfl⟩ := mem_image.mp hy;exact chain i (mem_Ico.mp hi).2
  have count : S.card=B-1 := by
    dsimp [S];rw [card_image_of_injOn,Nat.card_Ico]
    intro i _ k _ eq;exact Nat.eq_of_mul_eq_mul_right bp (Nat.add_left_cancel eq)
  have aH : a∈H := by simpa using chain 0 one
  have aS : a∉S := by
    intro h;obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have pos := Nat.mul_pos (mem_Ico.mp hi).1 bp;omega
  have complete := full_residues (start:=0) pp bp (by simpa using room) hit
  have sub : range b ⊆ (H \ S).image (·%b) := by
    intro r hr
    rw [←complete] at hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    by_cases used : y∈S
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp used
      exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨aH,aS⟩,by simp [Nat.add_mod]⟩
    · exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,used⟩)
  have low := (card_le_card sub).trans card_image_le
  have total := card_sdiff_add_card_eq_card inside
  rw [count] at total;rw [card_range] at low;omega

#print axioms extend_chain
#print axioms chain_residue_budget
end Erdos142Diagonal
