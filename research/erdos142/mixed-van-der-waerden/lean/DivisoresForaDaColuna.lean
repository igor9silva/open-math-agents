import CoberturaPorAusencias
import RetanguloDeColunas

/-! A missing hole in an otherwise dominant column needs many off-column
holes: each one pays only for divisors of its distance from that site. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2000000

def gap (x y : ℕ) : ℕ := if x ≤ y then y-x else x-y
def away (p x : ℕ) (H : Finset ℕ) := H.filter (fun y => y%p≠x%p)
def divisorBound (N : ℕ) := (Icc 1 N).sup (fun v => v.divisors.card)

theorem through {p N x d : ℕ} (p1 : 1 ≤ p) (d1 : 0 < d) (space : p*d ≤ N)
    (x1 : 1 ≤ x) (xN : x ≤ N) :
    ∃ a i,1 ≤ a ∧ i < p ∧ a+(p-1)*d ≤ N ∧ a+i*d=x := by
  let r := (x-1)%d+1
  let q := (x-1)/d
  have rem := Nat.mod_lt (x-1) d1
  have dec := Nat.mod_add_div (x-1) d
  rw [mul_comm d] at dec
  have eq : r+q*d=x := by dsimp [r,q]; omega
  have pos : 1 ≤ r := by dsimp [r]; omega
  have pd := congrArg (·*d) (show p-1+1=p by omega)
  simp only [Nat.add_mul,one_mul] at pd
  by_cases small : q < p
  · exact ⟨r,q,pos,small,by dsimp [r]; omega,eq⟩
  · have lo := Nat.mul_le_mul_right d (show p-1 ≤ q by omega)
    exact ⟨x-(p-1)*d,p-1,by omega,by omega,by omega,by omega⟩

theorem off_column_witness {p N x d : ℕ} (prime : p.Prime) (d1 : 0 < d) (dp : d < p)
    (space : p*d ≤ N) (x1 : 1 ≤ x) (xN : x ≤ N) {H : Finset ℕ}
    (hit : hits p N H) (kept : x∉H) : ∃ y∈away p x H,d ∣ gap x y := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,i,al,ip,last,center⟩ := through prime.one_lt.le d1 space x1 xN
  obtain ⟨t,tp,ht⟩ := hit (a,d) ⟨al,d1,last⟩
  let y := a+t*d
  change y∈H at ht
  have diff : y≠x := fun e => kept (e ▸ ht)
  have distinct : y%p≠x%p := by
    intro same
    have natEq : y ≡ x [MOD p] := same
    have fieldEq := (ZMod.natCast_eq_natCast_iff y x p).mpr natEq
    rw [←center] at fieldEq
    change ((a+t*d:ℕ):ZMod p)=((a+i*d:ℕ):ZMod p) at fieldEq
    push_cast at fieldEq
    have mt := add_left_cancel fieldEq
    have de := Erdos142ColumnMatching.nonzero d1 dp
    have it := Erdos142ColumnMatching.natural_injective tp ip (mul_right_cancel₀ de mt)
    exact diff (by simpa [y,it] using center)
  have residue : x ≡ y [MOD d] := by
    rw [←center]
    simp [Nat.ModEq,y,Nat.add_mod]
  refine ⟨y,mem_filter.mpr ⟨ht,distinct⟩,?_⟩
  by_cases le : x ≤ y
  · simpa only [gap,if_pos le] using residue.dvd'
  · simpa only [gap,if_neg le] using residue.symm.dvd'

theorem off_column_cost {p N x : ℕ} (prime : p.Prime) (space : p*(p-1) ≤ N)
    (x1 : 1 ≤ x) (xN : x ≤ N) {H : Finset ℕ} (fit : H ⊆ Icc 1 N)
    (hit : hits p N H) (kept : x∉H) : p-1 ≤ (away p x H).card*divisorBound N := by
  classical
  let A := away p x H
  let D (y : ℕ) := (gap x y).divisors
  have loc (y : ℕ) (hy : y∈A) : gap x y∈Icc 1 N := by
    have ys := mem_Icc.mp (fit (mem_filter.mp hy).1)
    have neq : y ≠ x := fun e => kept (e ▸ (mem_filter.mp hy).1)
    unfold gap; split <;> apply mem_Icc.mpr <;> omega
  have cover : Icc 1 (p-1) ⊆ A.biUnion D := by
    intro d hd
    obtain ⟨dl,du⟩ := mem_Icc.mp hd
    obtain ⟨y,hy,div⟩ := off_column_witness prime dl (by omega)
      ((Nat.mul_le_mul_left p du).trans space) x1 xN hit kept
    exact mem_biUnion.mpr ⟨y,hy,Nat.mem_divisors.mpr ⟨div,by have := (mem_Icc.mp (loc y hy)).1; omega⟩⟩
  have total := (card_le_card cover).trans card_biUnion_le
  have cost : ∀ y∈A,(D y).card ≤ divisorBound N := fun y hy => Finset.le_sup (f:=fun v : ℕ => v.divisors.card) (loc y hy)
  simpa [A] using total.trans (sum_le_sum cost)

#print axioms off_column_cost
end Erdos142PrimeRigidity
