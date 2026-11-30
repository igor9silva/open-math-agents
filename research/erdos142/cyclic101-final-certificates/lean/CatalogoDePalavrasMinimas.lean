import PalavraCanonicaDoQuarto

/-! Certify the complete list of dense, rotation-minimal intersections
with the quartic subgroup. Each natural number is a parallel truth table. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142BitSliced Erdos142ParallelSets
set_option maxHeartbeats 2600000

def planeLE (ones : ℕ) (a b : ℕ→ℕ) : ℕ→ℕ
  | 0 => ones
  | n+1 => ((ones ^^^ a n) &&& b n) |||
      ((ones ^^^ (a n ^^^ b n)) &&& planeLE ones a b n)

private theorem mod_step (w n : ℕ) :
    w%2^(n+1)=w%2^n+2^n*(w.testBit n).toNat := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  have h:=Nat.mod_lt (w/2^n) (by decide : 0<2)
  rcases Nat.mod_two_eq_zero_or_one (w/2^n) with h|h <;> simp [h]

theorem planeLE_bit {ones x y j : ℕ} (on : ones.testBit j=true) (a b : ℕ→ℕ) (n : ℕ)
    (ax : ∀ i<n,(a i).testBit j=x.testBit i) (by_ : ∀ i<n,(b i).testBit j=y.testBit i) :
    (planeLE ones a b n).testBit j=true ↔ x%2^n≤y%2^n := by
  induction n with
  | zero => simp [planeLE,on,Nat.mod_one]
  | succ n ih =>
    have rec_:=ih (fun i hi => ax i (by omega)) (fun i hi => by_ i (by omega))
    have lx:=Nat.mod_lt x (Nat.two_pow_pos n)
    have ly:=Nat.mod_lt y (Nat.two_pow_pos n)
    rw [mod_step x,mod_step y]
    simp only [planeLE,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,on,
      ax n (by omega),by_ n (by omega)]
    cases hx : x.testBit n <;> cases hy : y.testBit n <;>
      simp_all [Bool.toNat] <;> omega

def minChecks (ones : ℕ) (col : ℕ→ℕ) : List ℕ → ℕ
  | [] => ones
  | h::hs => planeLE ones col (fun i => col ((i+25-h)%25)) 25 &&& minChecks ones col hs

theorem minChecks_bit {ones w j : ℕ} (on : ones.testBit j=true) (small : w<2^25)
    (col : ℕ→ℕ) (rep : ∀ i<25,(col i).testBit j=w.testBit i) (hs : List ℕ)
    (bounds : ∀ h∈hs,h<25) (minimum : ∀ h∈hs,w≤rotate25 w h) :
    (minChecks ones col hs).testBit j=true := by
  induction hs with
  | nil => exact on
  | cons h hs ih =>
    have hh:=bounds h (by simp)
    have rot (i : ℕ) (hi : i<25) : (col ((i+25-h)%25)).testBit j=(rotate25 w h).testBit i := by
      rw [rotated_bit small hh hi,rep _ (Nat.mod_lt _ (by decide))]
    have one := (planeLE_bit on col _ 25 rep rot).mpr
      (by simpa only [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (rotation_bounded small h)]
          using minimum h (by simp))
    simp only [minChecks,Nat.testBit_and,one,Bool.true_and]
    exact ih (fun i hi => bounds i (by simp [hi])) (fun i hi => minimum i (by simp [hi]))

def canonicalPage (k b p : ℕ) (bias : List Bool) : ℕ :=
  screened k b p bias &&& minChecks (allWord k) (mixedCol k b p) (List.range 25)

theorem actual_row {k b : ℕ} (kb : k+b=25) (bias : List Bool) (smallBias : number bias≤6)
    (A : Finset K) (safe : Free A) (heavy : 16≤(quarter∩A).card+number bias)
    (minimum : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (canonicalPage k b (quarterWord A/2^k) bias).testBit (quarterWord A%2^k)=true := by
  let w:=quarterWord A
  let p:=w/2^k
  let j:=w%2^k
  let col:=mixedCol k b p
  have hj : j<2^k:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have on : (allWord k).testBit j=true := by simp [allWord,hj]
  have sm : w<2^(k+b) := by rw [kb];exact word_bounded _
  have digit (i : ℕ) (hi : i<25) : (col i).testBit j=w.testBit i :=
    packed_digit sm (by omega)
  have rep (i : ℕ) (hi : i<25) : (col i).testBit j=decide (point i∈A) := by
    rw [digit i hi,Bool.eq_iff_iff,word_bit];simp [hi]
  have clean : (bad col edges).testBit j=false := by
    rw [bad_exact,List.any_eq_false]
    intro e he
    rw [selected_edges A safe rep e he];decide
  have count : tally.sites.filter (fun i => (col i).testBit j)=
      tally.sites.filter (fun i => decide (point i∈A)) :=
    List.filter_congr (fun i hi => rep i (geometry.2.2.2.1 i hi))
  let ws:=addPlanes (tally.planes col) (maskWeight bias (allWord k)) 0
  have total : place ws j=(quarter∩A).card+number bias := by
    simp only [ws,add_exact,count_exact,count,←selected_count,mask_exact,on,
      Bool.toNat_true,Nat.mul_one,Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
  have max_ := card_le_card (inter_subset_left (s₁:=quarter) (s₂:=A))
  have shape : quarter.card=25 := by decide
  have top : (ws.getD 4 0).testBit j=true := by
    rw [←read_plane,total]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt heavy
    omega
  have selected : (screened k b p bias).testBit j=true := by
    change ((ws.getD 4 0) &&& (allWord k ^^^ bad col edges)).testBit j=true
    rw [Nat.testBit_and,Nat.testBit_xor,top,on,clean];decide
  have minimal:=minChecks_bit on (word_bounded A) col digit (List.range 25)
    (fun _ h => List.mem_range.mp h) (fun h hh => minimum ⟨h,List.mem_range.mp hh⟩)
  change ((screened k b p bias) &&& minChecks (allWord k) col (List.range 25)).testBit j=true
  simp only [Nat.testBit_and,selected,minimal,Bool.true_and]

theorem listed_root {k b : ℕ} (kb : k+b=25) (bias : List Bool) (smallBias : number bias≤6)
    (groups : ℕ→List ℕ) (complete : ∀ p : Fin (2^b),
      canonicalPage k b p.val bias &&& listed k p.val (groups p.val)=canonicalPage k b p.val bias)
    (A : Finset K) (safe : Free A) (heavy : 16≤(quarter∩A).card+number bias)
    (minimum : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    quarterWord A∈groups (quarterWord A/2^k) := by
  let w:=quarterWord A
  have bounded : w<2^k*2^b := by rw [←pow_add,kb];exact word_bounded _
  have hp : w/2^k<2^b := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by simpa [mul_comm] using bounded)
  have eq:=congrArg (fun x : ℕ => x.testBit (w%2^k)) (complete ⟨w/2^k,hp⟩)
  have hit:=actual_row kb bias smallBias A safe heavy minimum
  change (canonicalPage k b (w/2^k) bias).testBit (w%2^k)=true at hit
  simp only [Nat.testBit_and,hit,Bool.true_and] at eq
  obtain ⟨v,hv,hdiv,hmod⟩:=locate eq
  have same : v=w := by
    have a:=Nat.mod_add_div v (2^k)
    have b:=Nat.mod_add_div w (2^k)
    rw [hdiv,hmod] at a
    omega
  simpa only [same] using hv

#print axioms listed_root
end Erdos142QuarterAtlas
