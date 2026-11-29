import DigitosGulososPrimos
import MelhorFatorDePrefixos
import CrescimentoDasPotencias

namespace Erdos142PrimeDigits
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixCompactness
set_option maxHeartbeats 2000000

private def shifted (p j : ℕ) := (cube p j).image (fun n => n+1)

private theorem shifted_free {p : ℕ} (prime : p.Prime) (j : ℕ) :
    ((shifted p j:Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  apply (free_iff prime.one_lt _).mpr
  intro a d hd run
  have zero := run 0 (by have := prime.one_lt; omega)
  simp only [zero_mul,add_zero,mem_coe] at zero
  obtain ⟨b,_,start⟩ := mem_image.mp zero
  apply (free_iff prime.one_lt _).mp (cube_free prime j) b d hd
  intro i hi
  obtain ⟨y,mem,eq⟩ := mem_image.mp (run i hi)
  change b+1=a at start
  change y+1=a+i*d at eq
  exact (show y=b+i*d by omega) ▸ mem

private theorem agrees {p : ℕ} (prime : p.Prime) {A : Set ℕ} (free : A.IsAPOfLengthFree p)
    (j : ℕ) (exactAt : ∀ n≤p^j,r p n=count A n) (x : ℕ) : x<p^j → (x+1∈A ↔ x∈cube p j) := by
  classical
  induction x using Nat.strong_induction_on with
  | h x earlier =>
    intro size
    by_cases listed : x∈cube p j
    · suffices present : x+1∈A by simp [present,listed]
      by_contra absent
      let B := insert (x+1) (prefixSet A x)
      have fits : B⊆Icc 1 (x+1) := by
        intro y mem
        rcases mem_insert.mp mem with eq|old
        · exact eq ▸ mem_Icc.mpr ⟨by omega,le_rfl⟩
        · have loc := (in_prefix.mp old).1
          exact mem_Icc.mpr ⟨loc.1,by omega⟩
      have sub : (B:Set ℕ)⊆shifted p j := by
        intro y mem
        rcases mem_insert.mp mem with rfl|old
        · exact mem_image_of_mem _ listed
        · obtain ⟨⟨lo,hi⟩,there⟩ := in_prefix.mp old
          have h : y-1<x := by omega
          have cy := (earlier (y-1) h (h.trans size)).mp (by simpa only [Nat.sub_add_cancel lo] using there)
          exact mem_image.mpr ⟨y-1,cy,Nat.sub_add_cancel lo⟩
      have safeB : (B:Set ℕ).IsAPOfLengthFree p := fun t incl hp => shifted_free prime j t (incl.trans sub) hp
      have cap := ProgressionProduct.card_le_maxCard fits safeB
      change B.card≤r p (x+1) at cap
      have outside : x+1∉prefixSet A x := fun h => by have := (in_prefix.mp h).1.2; omega
      have frozen : prefixSet A (x+1)=prefixSet A x := by rw [prefix_step,if_neg absent]
      rw [exactAt (x+1) (by omega)] at cap
      change (insert (x+1) (prefixSet A x)).card ≤ (prefixSet A (x+1)).card at cap
      rw [card_insert_of_notMem outside,frozen] at cap
      omega
    · suffices absent : x+1∉A by simp [absent,listed]
      intro ax
      obtain ⟨a,d,hd,last,prior⟩ := covers prime.one_lt j x size listed
      apply (free_iff prime.one_lt _).mp free (a+1) d hd
      intro i hi
      by_cases eq : i=p-1
      · simpa only [eq,show a+1+(p-1)*d=x+1 by omega] using ax
      · have prev : i<p-1 := by omega
        have less := Nat.mul_lt_mul_of_pos_right prev hd
        have idx : a+i*d<x := by omega
        have h := (earlier (a+i*d) idx (idx.trans size)).mpr (prior i prev)
        simpa only [show a+1+i*d=a+i*d+1 by omega] using h

theorem power_bound_of_exact {p : ℕ} (prime : p.Prime) {A : Set ℕ} (free : A.IsAPOfLengthFree p)
    (j : ℕ) (exactAt : ∀ n≤p^j,r p n=count A n) : r p (p^j)≤(p-1)^j := by
  have sub : prefixSet A (p^j)⊆shifted p j := by
    intro y mem
    obtain ⟨⟨lo,hi⟩,there⟩ := in_prefix.mp mem
    have cy := (agrees prime free j exactAt (y-1) (by omega)).mp (by simpa only [Nat.sub_add_cancel lo] using there)
    exact mem_image.mpr ⟨y-1,cy,Nat.sub_add_cancel lo⟩
  rw [exactAt _ le_rfl]
  calc
    count A (p^j) ≤ (shifted p j).card := card_le_card sub
    _ = (cube p j).card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    _ = (p-1)^j := cube_card prime.one_lt j

theorem prefix_shortfall {p j : ℕ} (prime : p.Prime) (excess : (p-1)^j<r p (p^j))
    {A : Set ℕ} (free : A.IsAPOfLengthFree p) : ∃ n≤p^j,count A n<r p n := by
  by_contra! perfect
  exact (not_le_of_gt excess) (power_bound_of_exact prime free j
    (fun n hn => le_antisymm (perfect n hn) (free_count_le free n)))

theorem one_unattainable {p : ℕ} (prime : p.Prime) (hp : 3≤p) : (1:ℝ)∉attainable p := by
  rintro ⟨A,_,free,bound⟩
  have exactAt (n : ℕ) : r p n=count A n := by
    have low := bound n
    simp only [one_mul] at low
    exact le_antisymm (by exact_mod_cast low) (free_count_le free n)
  have finiteBound (j : ℕ) : r p (p^j)≤(p-1)^j :=
    power_bound_of_exact prime free j (fun n _ => exactAt n)
  apply Erdos142ScaleGrowth.no_smaller_base (a:=p) (k:=p) (by omega) hp
    (b:=((p-1:ℕ):ℝ)) (C:=1) (by exact_mod_cast (show 0<p-1 by omega))
    (by exact_mod_cast (show p-1<p by omega)) (by norm_num) 0
  intro j _
  simpa only [one_mul,Nat.cast_pow] using (show (r p (p^j):ℝ)≤((p-1)^j:ℕ) by exact_mod_cast finiteBound j)

theorem prime_strict {p : ℕ} (prime : p.Prime) (hp : 3≤p) : 1 < bestFactor p := by
  apply lt_of_le_of_ne (best_range hp).1
  intro eq
  exact one_unattainable prime hp (eq.symm ▸ (best_is_attained hp).1)

#print axioms one_unattainable
#print axioms prime_strict
end Erdos142PrimeDigits
