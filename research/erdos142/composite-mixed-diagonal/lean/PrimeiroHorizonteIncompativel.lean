import NenhumComprimentoAtingeTudo
import PrefixosExatosAteOPrimeiroDivisor

/-! The first prefix horizon with no common maximizer is asymptotic to k times
the least prime divisor of the odd member of k−1,k. -/
namespace Erdos142FirstHorizon
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142DivisorLoss Erdos142FirstDivisor
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

def Bad (k H : ℕ) : Prop :=
  ∀ A : Set ℕ,A.IsAPOfLengthFree k → ∃ n ≤ H,count A n < r k n

theorem exists_bad {k : ℕ} (hk : 3 ≤ k) : ∃ H,Bad k H :=
  ⟨k^2,fun _ safe => Erdos142UniversalDefect.square_horizon hk safe⟩

noncomputable def firstFailure (k : ℕ) : ℕ := by
  classical
  exact if hk : 3 ≤ k then Nat.find (exists_bad hk) else 0

def index (k : ℕ) := (oddSide k).minFac

theorem first_is_bad {k : ℕ} (hk : 3 ≤ k) : Bad k (firstFailure k) := by
  classical
  rw [firstFailure,dif_pos hk]
  exact Nat.find_spec (exists_bad hk)

theorem first_le {k H : ℕ} (hk : 3 ≤ k) (h : Bad k H) : firstFailure k ≤ H := by
  classical
  rw [firstFailure,dif_pos hk]
  exact Nat.find_min' (exists_bad hk) h

theorem common_exact {k : ℕ} (hk : 3 ≤ k) : ∃ S : Finset ℕ,
    (S:Set ℕ).IsAPOfLengthFree k ∧ ∀ n ≤ index k*(k-1),count (S:Set ℕ) n=r k n := by
  let m := oddSide k
  let q := m.minFac
  have mode : k=m ∨ k=m+1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have odd : m%2=1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have hm : 1 < m := by rcases mode with h|h <;> omega
  have hq : 1 < q := (Nat.minFac_prime (by omega : m≠1)).one_lt
  have units (d : ℕ) (hd : 0 < d) (dq : d < q) : d.Coprime m := by
    by_contra no
    obtain ⟨p,pp,pd,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have low : q ≤ p := Nat.minFac_le_of_dvd pp.two_le pm
    have high := Nat.le_of_dvd hd pd
    omega
  change ∃ S : Finset ℕ,(S:Set ℕ).IsAPOfLengthFree k ∧ ∀ n ≤ q*(k-1),count (S:Set ℕ) n=r k n
  rcases mode with same|succ
  · obtain ⟨S,safe,all⟩ := odd_exact hm hq units
    rw [same]
    exact ⟨S,safe,fun n hn => (all n hn).1⟩
  · rw [succ,Nat.add_sub_cancel]
    exact ⟨_,Erdos142EvenGrid.initial_free hm hq units,fun n hn => (even_exact hm hq units n hn).1⟩

theorem lower {k : ℕ} (hk : 3 ≤ k) : index k*(k-1) < firstFailure k := by
  obtain ⟨S,safe,all⟩ := common_exact hk
  obtain ⟨n,hn,miss⟩ := first_is_bad hk S safe
  by_contra! small
  exact (all n (hn.trans small)).not_lt miss

theorem upper {k : ℕ} (hk : 3 ≤ k) (exceptFour : k≠4) : firstFailure k ≤ index k*k := by
  apply first_le hk
  intro A free
  let m := oddSide k
  have mode : k=m ∨ k=m+1 := by dsimp [m,oddSide]; split_ifs <;> omega
  have odd : m%2=1 := by dsimp [m,oddSide]; split_ifs <;> omega
  by_cases prime : m.Prime
  · change ∃ n ≤ m.minFac*k,count A n < r k n
    rw [prime.minFac_eq]
    rcases mode with same|succ
    · have pk : k.Prime := same.symm ▸ prime
      obtain ⟨n,hn,miss⟩ := (Erdos142PrimeSquare.square_obstruction pk hk).1 A free
      exact ⟨n,by simpa only [same,pow_two] using hn,miss⟩
    · have safe : A.IsAPOfLengthFree (m+1:ℕ) := succ ▸ free
      obtain ⟨n,hn,miss⟩ := Erdos142PrimeSuccessor.finite_defect prime (by omega) safe
      rw [succ,Nat.mul_succ]
      exact ⟨n,hn.trans (by unfold Erdos142PrimeSuccessor.horizon; omega),miss⟩
  · exact Erdos142CompositeLength.composite_defect hk prime free

private theorem four_twelve : r 4 12 ≤ 8 := by
  have test : ∀ T∈(Icc 1 12:Finset ℕ).powersetCard 9,Erdos142PrefixFrontier.containsRun 4 12 T := by decide +kernel
  obtain ⟨S,fit,safe,card⟩ := ProgressionProduct.extremizer (k:=4) (by decide) 12
  change S.card=r 4 12 at card
  by_contra! large
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s:=S) (show 9 ≤ S.card by omega)
  obtain ⟨a,_,d,hd,run⟩ := test T (mem_powersetCard.mpr ⟨sub.trans fit,size⟩)
  exact (free_iff (by decide : 1 < 4) _).mp safe a d (mem_Icc.mp hd).1 (fun i hi => sub (run i (mem_range.mpr hi)))

theorem four : firstFailure 4=13 := by
  have bound : firstFailure 4 ≤ 13 := by
    apply first_le (by decide)
    intro A good
    rcases Erdos142FourTermPrefixObstruction.two_prefixes good with h|h
    · have cap : 4 ≤ r 4 5 := Erdos142PrefixFrontier.certified_lower (by decide) {1,2,3,5}
        (by decide) (by decide +kernel) (by decide)
      exact ⟨5,by decide,by omega⟩
    · have cap : 9 ≤ r 4 13 := Erdos142PrefixFrontier.certified_lower (by decide) {1,2,3,6,7,8,10,11,13}
        (by decide) (by decide +kernel) (by decide)
      exact ⟨13,by decide,by omega⟩
  obtain ⟨A,safe,all⟩ := Erdos142FourTermPrefixObstruction.thirteen_attained
  obtain ⟨n,hn,miss⟩ := first_is_bad (by decide : 3 ≤ 4) A safe
  by_contra ne
  have small : n ≤ 12 := by omega
  have rent := all n (by omega)
  have mono : r 4 n ≤ r 4 12 := ProgressionProduct.maxCard_monotone 4 small
  have cap := four_twelve
  omega

#print axioms common_exact
#print axioms lower
#print axioms upper
#print axioms four
end Erdos142FirstHorizon
