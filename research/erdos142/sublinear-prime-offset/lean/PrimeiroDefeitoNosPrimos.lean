import RigidezDeUmPrefixoGuloso
import PrefixosExatosAntesDoQuadrado

namespace Erdos142PrimeSquare
open Finset Erdos142Seven Erdos142PrimeDigits Erdos142GreedyPrefix Erdos142TernaryAssembly Erdos142PrefixCompactness
set_option maxHeartbeats 1600000

private def positiveCube (p j : ℕ) := (cube p j).image (fun x => x+1)

private theorem positive_free {p : ℕ} (prime : p.Prime) (j : ℕ) :
    ((positiveCube p j:Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  apply (free_iff prime.one_lt _).mpr
  intro a d hd run
  obtain ⟨x,_,start⟩ := mem_image.mp (run 0 (by have := prime.two_le; omega))
  change x+1=a+0*d at start
  apply (free_iff prime.one_lt _).mp (cube_free prime j) x d hd
  intro i hi
  obtain ⟨y,ey,eq⟩ := mem_image.mp (run i hi)
  change y+1=a+i*d at eq
  exact (show y=x+i*d by omega) ▸ ey

private theorem positive_covers {p : ℕ} (hp : 1<p) (j : ℕ) : Saturated p (p^j) (positiveCube p j) := by
  intro x lo hi out
  have absent : x-1∉cube p j := fun h => out (mem_image.mpr ⟨x-1,h,Nat.sub_add_cancel lo⟩)
  obtain ⟨a,d,hd,last,prior⟩ := Erdos142PrimeDigits.covers hp j (x-1) (by omega) absent
  refine ⟨a+1,d,by omega,hd,by omega,?_⟩
  intro i small
  exact mem_image.mpr ⟨a+i*d,prior i small,by omega⟩

theorem improved_factor {p : ℕ} (prime : p.Prime) (hp : 3≤p) :
    1+1/(((p-1:ℕ):ℝ)^2)≤bestFactor p := by
  have size : (positiveCube p 2).card=(p-1)^2 := by
    rw [positiveCube,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),cube_card prime.one_lt]
  have result := loss hp (positive_free prime 2) (positive_covers prime.one_lt 2)
    (by rw [size]; exact beats_cube prime hp) (by rw [size]; exact pow_pos (by omega) _)
  simpa only [size,Nat.cast_pow] using result

/-- The first horizon at which simultaneous exact attainment fails lies in (p(p−1),p²]. -/
theorem first_bad_window {p : ℕ} (prime : p.Prime) (hp : 3≤p) :
    (∃ S : Finset ℕ,(S:Set ℕ).IsAPOfLengthFree p ∧ ∀ n≤(p-1)*p,count (S:Set ℕ) n=r p n) ∧
      (∀ A : Set ℕ,A.IsAPOfLengthFree p → ∃ n≤p^2,count A n<r p n) :=
  ⟨⟨_,before_square_free prime,fun n hn => (exact_until_square prime n hn).1⟩,(square_obstruction prime hp).1⟩

#print axioms improved_factor
#print axioms first_bad_window
end Erdos142PrimeSquare
