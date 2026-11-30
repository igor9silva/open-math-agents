import DensidadeDasIncidenciasNasBordas

/-! An integer comparison of the mean multiplicity on marked and ambient
pairs. The constants are uniform and do not require primality. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 1600000

theorem selected_mean {p j S : ℕ} (off : 0<j) (half_ : 2*j≤S) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*(p-1)+j) H)
    (band : ∀ i<S-j,HitsStep p (p-(j+1+i)) (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (outerPairs p j S H).card≤18*∑ z∈outerPairs p j S H,multiplicity p j S z := by
  have limit_:=number_of_outer_pairs off (by omega) sp H unit budget
  have mass:=collective_on_band off sp room H unit band budget
  have scale : S+j-2≤3*(S-j) := by omega
  have sq:=Nat.mul_self_le_mul_self scale
  nlinarith only [limit_,sq,mass,Nat.zero_le (S-j)]

theorem ambient_mean {p j S : ℕ} (sTwo : 2≤S) (half_ : 2*S≤p) :
    let t:=(S-1)*p+j
    let w:=p*(p-S)
    p*(∑ z∈ambientPairs w t,multiplicity p j S z)≤3*S*(ambientPairs w t).card := by
  dsimp only
  let t:=(S-1)*p+j
  let w:=p*(p-S)
  have sp : S<p := by omega
  have ht : p≤t := by
    have h:=Nat.mul_le_mul_right p (show 1≤S-1 by omega)
    rw [Nat.one_mul] at h
    dsimp [t];omega
  have lower:=Nat.div_mul_le_self t (p-S)
  have ratio : p*(t/(p-S))≤2*t := calc
    _ ≤ (2*(p-S))*(t/(p-S)) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((t/(p-S))*(p-S)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 lower
  have scalar : p*(t/(p-S)+1)≤3*t := by rw [Nat.mul_add,Nat.mul_one];omega
  have linear:=Nat.mul_le_mul_left p (ambient_incidence p j S w t sp)
  have ambient_size : (ambientPairs w t).card=t*t := by simp [ambientPairs]
  change p*_≤3*S*(ambientPairs w t).card
  rw [ambient_size]
  calc
    _ ≤ p*((S-j)*(t*(t/(p-S)+1))) := linear
    _ = (S-j)*t*(p*(t/(p-S)+1)) := by ring
    _ ≤ S*t*(3*t) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) scalar
    _ = _ := by ring

#print axioms selected_mean
#print axioms ambient_mean
end Erdos142StepFringes
