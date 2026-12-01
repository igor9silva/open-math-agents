import ConcentracaoEmUmaColuna
import Mathlib.NumberTheory.Chebyshev

/-! Charge all divisors simultaneously by their least common multiple.
A bounded integer can pay at most its bit length towards the logarithm of
an lcm. The binomial theorem supplies the lower bound for the lcm of [1,m]. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2000000

def bits (p : ℕ) := p.log2+1
def logFee (p : ℕ) := 8*(2*bits p+2)

theorem lcm_charge {p m : ℕ} (pos : 0 < p) (mp : m < p) {S : Finset ℕ}
    (bounded : ∀ n∈S,n∈Icc 1 (2*p^2)) (pays : ∀ d∈Icc 1 m,∃ n∈S,d ∣ n) :
    m ≤ bits p+(2*bits p+1)*S.card := by
  classical
  let a := bits p
  let D := 2*a+1
  have pmax : p < 2^a := (Nat.log2_lt pos.ne').mp (by dsimp [a,bits];omega)
  have maximum : 2*p^2 ≤ 2^D := by
    have sq := Nat.pow_le_pow_left pmax.le 2
    have eq : 2^D=(2^a)^2*2 := by change 2^(2*a+1)=(2^a)^2*2;rw [pow_succ,Nat.mul_comm 2 a,pow_mul]
    rw [eq];omega
  let P := ∏ n∈S,n
  have Ppos : 0 < P := Finset.prod_pos (fun n hn => (mem_Icc.mp (bounded n hn)).1)
  have div : Nat.lcmUpto m ∣ P := by
    apply Finset.lcm_dvd
    intro d hd;obtain ⟨n,hn,div⟩ := pays d hd
    exact div.trans (dvd_prod_of_mem id hn)
  have cost : P ≤ (2^D)^S.card := by
    calc P ≤ ∏ _n∈S,2^D := Finset.prod_le_prod' (fun n hn => ((mem_Icc.mp (bounded n hn)).2).trans maximum)
         _ = _ := by simp
  have power := Chebyshev.two_pow_le_mul_lcmUpto m
  have limit : 2^m ≤ 2^(a+D*S.card) := by
    calc
      _ ≤ (m+1)*Nat.lcmUpto m := power
      _ ≤ 2^a*((2^D)^S.card) := Nat.mul_le_mul (by omega) ((Nat.le_of_dvd Ppos div).trans cost)
      _ = _ := by rw [pow_add 2 a (D*S.card),pow_mul 2 D S.card]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp limit

theorem lcm_off_column {p N x : ℕ} (prime : p.Prime) (space : p*(p-1) ≤ N) (upper : N ≤ 2*p^2)
    (x1 : 1 ≤ x) (xN : x ≤ N) {H : Finset ℕ} (fit : H ⊆ Icc 1 N) (hit : hits p N H) (kept : x∉H) :
    p-1 ≤ (3*bits p+1)*(away p x H).card := by
  classical
  let A := away p x H
  let S := A.image (gap x)
  have pp := prime.two_le
  have cover (d : ℕ) (hd : d∈Icc 1 (p-1)) : ∃ n∈S,d ∣ n := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    obtain ⟨y,hy,div⟩ := off_column_witness prime lo (by omega) ((Nat.mul_le_mul_left p hi).trans space) x1 xN hit kept
    exact ⟨_,mem_image_of_mem _ hy,div⟩
  have bounded (n : ℕ) (hn : n∈S) : n∈Icc 1 (2*p^2) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    obtain ⟨y1,yN⟩ := mem_Icc.mp (fit (mem_filter.mp hy).1)
    have neq : y ≠ x := fun h => kept (h ▸ (mem_filter.mp hy).1)
    unfold gap;split <;> apply mem_Icc.mpr <;> omega
  have lower := lcm_charge prime.pos (show p-1<p by omega) bounded cover
  have size : S.card ≤ A.card := card_image_le
  obtain ⟨n,hn,_⟩ := cover 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have a1 : 1 ≤ A.card := (show 0 < S.card from card_pos.mpr ⟨_,hn⟩).trans_le size
  have boost := Nat.mul_le_mul_left (bits p) a1
  have fee := Nat.mul_le_mul_left (2*bits p+1) size
  change p-1 ≤ (3*bits p+1)*A.card
  nlinarith only [lower,fee,boost]

theorem lcm_band_fee {p N R : ℕ} (prime : p.Prime) (Rp : R < p) (fits : R*p ≤ N) :
    BandFee p N R (logFee p) := by
  classical
  intro u A B e J b g H last hit budget bl bp gl gp distinct left right
  let s := e+J
  let low := 4*(s+3)
  let m := min A B
  have mp : m < p := by dsimp only [m];omega
  by_cases empty : m < low
  · dsimp only [low,s,m] at empty;omega
  have sp : s ≤ p := by dsimp only [low] at empty;omega
  let F (b g : ℕ) := (range (s+1)).image (fun z => gap (z*p+b) g)
  let S := Icc 1 (low-1) ∪ F b g ∪ F g b
  have valid {b g : ℕ} (b1 : 1 ≤ b) (bp : b ≤ p) (g1 : 1 ≤ g) (gp : g ≤ p) (ne : b ≠ g)
      (n : ℕ) (hn : n∈F b g) : n∈Icc 1 (2*p^2) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact gap_location b1 bp g1 gp ne sp (by have := mem_range.mp hz;omega)
  have bounded (n : ℕ) (hn : n∈S) : n∈Icc 1 (2*p^2) := by
    rcases mem_union.mp hn with h|h
    · rcases mem_union.mp h with i|f
      · obtain ⟨lo,hi⟩ := mem_Icc.mp i
        have p2 := Nat.le_mul_self p
        exact mem_Icc.mpr ⟨lo,by nlinarith only [hi,show low-1 ≤ p by omega,p2]⟩
      · exact valid bl bp gl gp distinct n f
    · exact valid gl gp bl bp distinct.symm n h
  have pair {b g d : ℕ} (h : d∈collisionSteps p s b g) : ∃ n∈F b g,d ∣ n := by
    obtain ⟨z,hz,div⟩ := mem_biUnion.mp h;exact ⟨_,mem_image_of_mem _ hz,(Nat.mem_divisors.mp div).1⟩
  have exact_ := two_band_cover prime Rp fits last hit budget bl bp gl gp distinct left right
  have pays (d : ℕ) (hd : d∈Icc 1 m) : ∃ n∈S,d ∣ n := by
    obtain ⟨d1,dm⟩ := mem_Icc.mp hd
    by_cases early : d < low
    · exact ⟨d,mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨d1,by omega⟩)),dvd_rfl⟩
    · rcases mem_union.mp (exact_ (mem_Icc.mpr ⟨by change low ≤ d;omega,dm⟩)) with h|h
      · obtain ⟨n,hn,div⟩ := pair h;exact ⟨n,mem_union_left _ (mem_union_right _ hn),div⟩
      · obtain ⟨n,hn,div⟩ := pair h;exact ⟨n,mem_union_right _ hn,div⟩
  have size (b g : ℕ) : (F b g).card ≤ s+1 := by simpa only [card_range] using (card_image_le (s:=range (s+1)) (f:=fun z => gap (z*p+b) g))
  have cap : S.card ≤ low+2*(s+1) := by
    have a := card_union_le (Icc 1 (low-1)) (F b g)
    have b' := card_union_le (Icc 1 (low-1) ∪ F b g) (F g b)
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at a
    dsimp only [S];have := size b g;have := size g b;omega
  have lower := lcm_charge prime.pos mp bounded pays
  have bound := Nat.mul_le_mul_left (2*bits p+1) cap
  change m ≤ 4*(s+3)+2*(s+1)*logFee p
  dsimp only [logFee,low] at *;nlinarith only [lower,bound,Nat.zero_le (s*(bits p)),Nat.zero_le s,Nat.zero_le (bits p)]

#print axioms lcm_charge
#print axioms lcm_off_column
#print axioms lcm_band_fee
end Erdos142PrimeRigidity
