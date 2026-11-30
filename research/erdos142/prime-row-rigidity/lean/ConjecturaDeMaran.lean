import HorizontesTresCincoSete
import MaranOnze
import MaranTreze
import MaranDezessete
import MaranDezenove
import MaranVinteTres
import MaranDesdeVinteNove

/-! Conjecture 4.2 of Maran, Reddy, Sharma and Tripathi (2018).
The small certificates use kernel reduction of explicit arithmetic
progressions and the large-prime proof uses row and divisor arguments. -/
namespace Erdos142DomainProof
open Erdos142PrimeTable Erdos142MixedPlateau
set_option maxHeartbeats 2000000

theorem maran_all_primes {p : ℕ} (prime : p.Prime) (hp : 3<p) :
    w₂ p (p+2)=p*(p-1)+3 := by
  by_cases large : 29≤p
  · exact maran_from_29 prime large
  have low : 4≤p := by omega
  have high : p≤28 := by omega
  interval_cases p <;> first
    | exact maranFive
    | exact maranSeven
    | exact maran_11
    | exact maran_13
    | exact maran_17
    | exact maran_19
    | exact maran_23
    | norm_num1 at prime

#print axioms maran_all_primes
end Erdos142DomainProof
