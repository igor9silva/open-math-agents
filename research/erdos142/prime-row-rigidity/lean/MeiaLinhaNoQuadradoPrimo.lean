import PlatoNoQuadradoPrimo

/-! A half-row boundary exchange beats the greedy square earlier for every prime p ≥ 5. -/
namespace Erdos142PrimeHalfRow
open Finset Erdos142Seven Erdos142EvenGrid Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 2300000

def oldHoles (p : ℕ) := (Icc 1 (p-2)).image (fun j : ℕ => j*p)
def site (p t b : ℕ) := if b=t+1 then start p+b else (p-2)*p+b
def marks (p t : ℕ) := (Icc 1 (t+2)).image (site p t)
def kept (p t : ℕ) := Icc 1 (start p+t+2) \ (oldHoles p ∪ marks p t)

private theorem multiple_in_upper_half {t d : ℕ} (hd : 0 < d) (fit : d ≤ 2*t) :
    ∃ l : ℕ,t < l*d ∧ l*d ≤ 2*t := by
  by_cases above : t < d
  · exact ⟨1,by simpa using above,by simpa using fit⟩
  have rem := Nat.mod_lt t hd
  have parts := Nat.mod_add_div t d
  have small := Nat.div_mul_le_self t d
  rw [Nat.mul_comm d (t/d)] at parts
  exact ⟨t/d+1,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩

theorem free {p t : ℕ} (prime : p.Prime) (ht : 2 ≤ t) (half : p=2*t+1) :
    ((kept p t:Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  have hp := prime.one_lt
  let w := start p
  let v := (p-2)*p
  have vw : v+p=w := by
    have s := congrArg (·*p) (show p-2+1=p-1 by omega)
    simpa only [v,w,start,Nat.add_mul,Nat.one_mul] using s
  have wp : w+p=p*p := by
    have s := congrArg (·*p) (show p-1+1=p by omega)
    simpa only [w,start,Nat.add_mul,Nat.one_mul] using s
  apply (free_iff hp _).mpr
  intro a d hd run
  have beginA : 1 ≤ a := by simpa using (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  have finish := (mem_Icc.mp (mem_sdiff.mp (run (p-1) (by omega))).1).2
  change a+(p-1)*d ≤ w+t+2 at finish
  have avoids (i : ℕ) (ip : i < p) : a+i*d∉oldHoles p∪marks p t := (mem_sdiff.mp (run i ip)).2
  have marked (b : ℕ) (b1 : 1 ≤ b) (b2 : b ≤ t+2) : site p t b∈oldHoles p∪marks p t :=
    mem_union_right _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨b1,b2⟩,rfl⟩)
  have dmax : d ≤ p := by
    by_contra! large
    have z := Nat.mul_le_mul_left (p-1) (show p+1 ≤ d by omega)
    rw [Nat.mul_succ] at z
    change w+(p-1) ≤ (p-1)*d at z
    omega
  by_cases dp : d=p
  · subst d
    change a+w ≤ w+t+2 at finish
    have hit := marked a beginA (by omega)
    by_cases middle : a=t+1
    · apply avoids (p-1) (by omega)
      simpa only [site,if_pos middle,start,Nat.add_comm a] using hit
    · apply avoids (p-2) (by omega)
      simpa only [site,if_neg middle,Nat.add_comm a] using hit
  have unit := (Nat.coprime_of_lt_prime (by omega) (show d < p by omega) prime).symm
  obtain ⟨i,ip,c,eq⟩ := cross_one (by omega : 0 < p) (show 1 ≤ a+1 by omega) unit
  have cross : a+i*d=c*p := by omega
  have reach := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
  have c1 : 1 ≤ c := by
    by_contra! z
    have zero : c=0 := by omega
    rw [zero,Nat.zero_mul] at cross
    omega
  have cp : c < p := by
    by_contra! large
    have far := Nat.mul_le_mul_right p large
    omega
  by_cases low : c ≤ p-2
  · exact avoids i ip (mem_union_left _ (mem_image.mpr ⟨c,mem_Icc.mpr ⟨c1,low⟩,cross.symm⟩))
  have center : a+i*d=w := by simpa only [show c=p-1 by omega,w,start] using cross
  by_cases one : d=1
  · subst d
    simp only [Nat.mul_one] at center finish reach
    have left : v+(t+2)∈oldHoles p∪marks p t := by
      simpa only [site,if_neg (show t+2≠t+1 by omega),v] using marked (t+2) (by omega) le_rfl
    have right : w+(t+1)∈oldHoles p∪marks p t := by
      simpa [site,w] using marked (t+1) (by omega) (by omega)
    by_cases outside : a ≤ v+(t+2)
    · apply avoids (v+(t+2)-a) (by omega)
      simpa only [Nat.mul_one,Nat.add_sub_of_le outside] using left
    · apply avoids (w+(t+1)-a) (by omega)
      simpa only [Nat.mul_one,Nat.add_sub_of_le (show a ≤ w+(t+1) by omega)] using right
  have long := Nat.mul_le_mul_left (p-1) (show 2 ≤ d by omega)
  have back : 2*t ≤ i*d := by omega
  obtain ⟨l,l1,l2⟩ := multiple_in_upper_half hd (by omega : d ≤ 2*t)
  have li : l ≤ i := by
    by_contra! bad
    have z := Nat.mul_lt_mul_of_pos_right bad hd
    omega
  let b := p-l*d
  have b1 : 1 ≤ b := by dsimp [b]; omega
  have bt : b ≤ t := by dsimp [b]; omega
  have hit : v+b∈oldHoles p∪marks p t := by
    simpa only [site,if_neg (show b≠t+1 by omega),v] using marked b b1 (by omega)
  have split := congrArg (·*d) (Nat.sub_add_cancel li)
  simp only [Nat.add_mul] at split
  apply avoids (i-l) (by omega)
  rw [show a+(i-l)*d=v+b by dsimp [b]; omega]
  exact hit

theorem beats {p t : ℕ} (prime : p.Prime) (ht : 2 ≤ t) (half : p=2*t+1) :
    (p-1)^2 < r p (start p+t+2) := by
  have avail := ProgressionProduct.card_le_maxCard (S:=kept p t) sdiff_subset (free prime ht half)
  change (kept p t).card ≤ r p (start p+t+2) at avail
  have small : (oldHoles p).card ≤ p-2 := by simpa [oldHoles] using (card_image_le (s:=Icc 1 (p-2)) (f:=fun j : ℕ => j*p))
  have extra : (marks p t).card ≤ t+2 := by simpa [marks] using (card_image_le (s:=Icc 1 (t+2)) (f:=site p t))
  have holes := card_union_le (oldHoles p) (marks p t)
  have keptCard := le_card_sdiff (oldHoles p∪marks p t) (Icc 1 (start p+t+2))
  change (Icc 1 (start p+t+2):Finset ℕ).card-_ ≤ (kept p t).card at keptCard
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at keptCard
  have eq := congrArg ((p-1)*·) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at eq
  change (p-1)^2+(p-1)=start p at eq
  omega

theorem half_row_horizon {p : ℕ} (prime : p.Prime) (large : 5 ≤ p) :
    firstFailure p ≤ (p-1)*p+p/2+2 := by
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  have half : p=2*(p/2)+1 := by omega
  have cap := beats prime (by omega) half
  have wp := congrArg (·*p) (show p-1+1=p by omega)
  simp only [Nat.add_mul,Nat.one_mul,←pow_two] at wp
  change start p+p=p^2 at wp
  exact (criterion prime (by omega) (h:=start p+p/2+2) (by omega) (by omega)).mpr cap

#print axioms free
#print axioms beats
#print axioms half_row_horizon
end Erdos142PrimeHalfRow
