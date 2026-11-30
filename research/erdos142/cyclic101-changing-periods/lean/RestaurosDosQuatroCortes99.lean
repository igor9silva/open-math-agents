import UmaAdicaoEmNoventaENove

/-! Six deletions attain cardinality 30 at every exceptional cut. A specific
seven-deletion configuration has an affine image of interval width 67. -/
namespace Erdos142FourRepairs
open Finset Erdos142CyclicWords Erdos142SharedDigits Erdos142SharedRepairs
open Erdos142Transfer Erdos142Periodic

def restoredWord (i : Fin 4) : ℕ := (#[
  316912668958572821584394891915,274665127019616375971844,
  1237940173399211827446182804,158557403893917813544920809472] : Array ℕ)[i.val]!

private theorem computed : ∀ i : Fin 4,
    let s:=digits 99 (restoredWord i)
    s.card=30 ∧ ((ordinary i) \ s).card=6 ∧ (s \ ordinary i).card=8 ∧
      window 99 (restoredWord i) 7 0=true := by decide +kernel

theorem six_at_every_cut (i : Fin 4) :
    let s:=digits 99 (restoredWord i)
    s.card=30 ∧ ((ordinary i) \ s).card=6 ∧ (s \ ordinary i).card=8 ∧
      CyclicFree 4 99 (Lift (s:Set ℕ)) := by
  have h:=computed i
  exact ⟨h.1,h.2.1,h.2.2.1,cyclic_of_window (level:=7) (by decide) h.2.2.2⟩

def sevenWord : ℕ := 326833397869153041228247498763
def seven := digits 99 sevenWord

theorem seven_in_sixty_seven :
    seven.card=30 ∧ (ordinary 0 \ seven).card=7 ∧ (seven \ ordinary 0).card=9 ∧
    seven.image (fun x=>(41*x+6)%99)=digits 67 word30 ∧
    Nat.Coprime 41 99 ∧ CyclicFree 4 99 (Lift (seven:Set ℕ)) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide,
   cyclic_of_window (level:=7) (by decide) (by decide +kernel)⟩

#print axioms six_at_every_cut
#print axioms seven_in_sixty_seven
end Erdos142FourRepairs
