import PropagacaoDeUmPar
import AusenciasPorLinha

/-! On consecutive singleton rows the column drops are even, and a drop
of two can occur only three times under the two-extra-color budget. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2600000

theorem adjacent_even {p N u A i : ℕ} {H : Finset ℕ} {col : ℕ → ℕ} (odd : Odd p) (pp : 0 < p)
    (fits : (u+A)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u A H col) (hi : i+1<A) :
    col i%2=col (i+1)%2 := by
  let v := (u+i)*p
  let a := if (v+1)%2=(v+col i)%2 then v+2 else v+1
  have start : v < a ∧ a ≤ v+2 ∧ a%2≠(v+col i)%2 := by dsimp only [a];split <;> omega
  have room := (Nat.mul_le_mul_right p (show u+i+2 ≤ u+A by omega)).trans fits
  rw [show u+i+2=(u+i)+1+1 by omega,Nat.succ_mul,Nat.succ_mul] at room
  change v+p+p ≤ N at room
  have ok : valid p N (a,2) := by
    change 1 ≤ a ∧ 0 < 2 ∧ a+(p-1)*2 ≤ N;omega
  obtain ⟨t,tp,mem⟩ := hit _ ok
  let y := a+t*2
  change y∈H at mem
  have yl : v < y ∧ y ≤ v+p+p := by dsimp only [y];omega
  have par : y%2=a%2 := by simp [y,Nat.add_mod]
  by_cases left_ : y ≤ v+p
  · have m : y∈rowHoles p (u+i) H := mem_inter.mpr ⟨mem,mem_Icc.mpr ⟨by omega,by rw [Nat.succ_mul];exact left_⟩⟩
    rw [run.unique i (by omega)] at m
    have eq : y=v+col i := mem_singleton.mp m
    omega
  · have ar : (u+(i+1))*p=v+p := by rw [show u+(i+1)=u+i+1 by omega,Nat.succ_mul]
    have m : y∈rowHoles p (u+(i+1)) H := mem_inter.mpr ⟨mem,mem_Icc.mpr ⟨by rw [ar];omega,by rw [Nat.succ_mul,ar];omega⟩⟩
    rw [run.unique (i+1) hi] at m
    have eq := mem_singleton.mp m
    rw [ar] at eq
    obtain ⟨z,zp⟩ := odd;omega

def dropsTwo (A : ℕ) (col : ℕ → ℕ) := (range (A-1)).filter (fun i => col i-col (i+1)=2)

theorem at_most_three_twos {p N u A : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 3 ≤ p) (space : p*(p-1) ≤ N) (fit : (u+A)*p ≤ N) (hit : hits p N H)
    (budget : H.card ≤ p+1) (run : SingletonRun p u A H col) : (dropsTwo A col).card ≤ 3 := by
  classical
  let d := p-2
  let site (i : ℕ) := (u+i)*p+col i
  let T := dropsTwo A col
  let S := T.image (fun i => site (i+1))
  have tr := run_trace (by omega) fit hit run
  have bound {i : ℕ} (m : i∈T) : i+1 < A := by
    have z := mem_range.mp (mem_filter.mp m).1;omega
  have big {i : ℕ} (mi : i∈T) : site (i+1)=site i+d := by
    have drop := (mem_filter.mp mi).2
    have down := tr.decreasing i (i+1) (by omega) (bound mi)
    dsimp only [site,d];rw [show u+(i+1)=u+i+1 by omega,Nat.succ_mul];omega
  have inc : S ⊆ H := by intro y hy;obtain ⟨i,mi,rfl⟩ := mem_image.mp hy;exact run_site run (bound mi)
  have size : S.card=T.card := by
    apply card_image_of_injOn
    intro i mi k mk eq
    have v := congrArg (row p) eq
    change row p ((u+(i+1))*p+col (i+1))=row p ((u+(k+1))*p+col (k+1)) at v
    rw [run_row (by omega) run (bound mi),run_row (by omega) run (bound mk)] at v;omega
  have dp : 0 < d := by dsimp [d];omega
  have dfit := (Nat.mul_le_mul_left p (show d ≤ p-1 by dsimp [d];omega)).trans space
  have base := full_residues (by omega : 1 ≤ p) dp (start:=0) (by simpa using dfit) hit
  have covers : range d ⊆ (H \ S).image (·%d) := by
    intro r hr
    have yes : r∈H.image (·%d) := (image_subset_image inter_subset_left) (base ▸ hr)
    obtain ⟨x,hx,rx⟩ := mem_image.mp yes
    let E := H.filter (fun x => x%d=r)
    have present : E.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rx⟩⟩
    let b := E.min' present
    have bm : b∈E := E.min'_mem present
    obtain ⟨inH,rem_⟩ := mem_filter.mp bm
    refine mem_image.mpr ⟨b,mem_sdiff.mpr ⟨inH,?_⟩,rem_⟩
    intro bs;obtain ⟨i,mi,eq⟩ := mem_image.mp bs
    have adj := big mi
    have same : site i%d=b%d := by rw [←eq,adj,Nat.add_mod_right]
    have small := E.min'_le (site i) (mem_filter.mpr ⟨run_site run (by have := bound mi;omega),same.trans rem_⟩)
    change b ≤ site i at small;omega
  have c := (card_le_card covers).trans card_image_le
  rw [card_range] at c
  have eq := card_sdiff_add_card_eq_card inc
  change (H \ S).card+S.card=H.card at eq
  rw [size] at eq;change T.card ≤ 3;dsimp only [d] at c;omega

theorem equal_pair {p N u A : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (prime : p.Prime) (pp : 3 ≤ p) (space : p*(p-1) ≤ N) (fits : (u+A)*p ≤ N)
    (hit : hits p N H) (budget : H.card ≤ p+1) (run : SingletonRun p u A H col)
    (long : p+6 ≤ 4*(A-1)) : ∃ i,i+1<A ∧ col i=col (i+1) := by
  classical
  by_contra! no
  let T := dropsTwo A col
  let s := A-1
  have cap := at_most_three_twos pp space fits hit budget run
  have tr := run_trace prime.pos fits hit run
  have cost (k : ℕ) (ks : k ≤ s) :
      4*k+col k ≤ col 0+2*((range k).filter (·∈T)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have kA : k+1 < A := by dsimp [s] at ks;omega
      have old := ih (by omega)
      have down := tr.decreasing k (k+1) (by omega) kA
      have par := adjacent_even (prime.odd_of_ne_two (by omega)) prime.pos fits hit run kA
      have neq := no k kA
      rw [range_add_one,filter_insert]
      by_cases twos : k∈T
      · have d := (mem_filter.mp twos).2
        rw [if_pos twos,card_insert_of_notMem (by simp)];omega
      · rw [if_neg twos]
        have diff : col k-col (k+1) ≠ 2 := fun eq => twos (mem_filter.mpr ⟨mem_range.mpr (by omega),eq⟩)
        omega
  have bound := cost s le_rfl
  have subset_ : (range s).filter (·∈T) ⊆ T := fun i hi => (mem_filter.mp hi).2
  have three := (card_le_card subset_).trans cap
  have c0 := (run.columns 0 (by omega)).2
  have cs := (run.columns s (by dsimp [s];omega)).1
  change p+6 ≤ 4*s at long;omega

#print axioms equal_pair
end Erdos142PrimeRigidity
