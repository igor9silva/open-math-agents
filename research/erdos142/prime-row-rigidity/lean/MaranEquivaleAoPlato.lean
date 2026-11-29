import LimiarDeMaranNoPlato

namespace Erdos142PrimeRigidity
open Erdos142Seven Erdos142FirstHorizon Erdos142PrimePlateau Erdos142MixedPlateau
set_option maxHeartbeats 1600000

theorem fixed_offset {p : ℕ} (prime : p.Prime) (hp : 3 ≤ p) (a : ℕ) :
    w₂ p (p+a)=p*(p-1)+a+1 ↔ r p (p*(p-1)+a+1)=(p-1)^2 := by
  let n := p*(p-1)+a+1
  have before : start p ≤ n := by dsimp [n,start]; rw [mul_comm (p-1) p]; omega
  have mon := ProgressionProduct.maxCard_monotone p before
  change r p (start p) ≤ r p n at mon
  rw [start_value prime] at mon
  have switch := plateau_anywhere prime hp before
  obtain ⟨_,sharp⟩ := sharp_range prime hp (Nat.le_add_right p a)
  have eq := congrArg ((p-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at eq
  have extent : (p-1)^2+(p+a)=n := by dsimp [n]; rw [mul_comm p (p-1)]; omega
  rw [extent] at sharp
  change (w₂ p (p+a)=n ↔ r p n=(p-1)^2)
  omega

#print axioms fixed_offset
end Erdos142PrimeRigidity
