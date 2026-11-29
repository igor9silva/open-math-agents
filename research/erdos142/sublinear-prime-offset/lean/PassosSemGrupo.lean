import AgrupamentoDosPassos

namespace Erdos142UnmatchedSteps
open Finset Erdos142GroupedSteps
set_option maxHeartbeats 1100000

def missed (p Q : ℕ) (S : Finset ℕ) := (Icc 2 (p-1)).filter (fun d => rep d Q∉S)

theorem missed_count {p Q : ℕ} (hQ : 0 < Q) (S : Finset ℕ) :
    (missed p Q S).card ≤ (groups p Q \ S).card*Q := by
  let code (d : ℕ) := (rep d Q,common d Q)
  have inject : Function.Injective code := by
    intro d e eq
    have coord := congrArg (fun t : ℕ×ℕ => t.1*t.2) eq
    change rep d Q*common d Q=rep e Q*common e Q at coord
    simpa only [recovery] using coord
  have size := card_image_of_injective (missed p Q S) inject
  have sub : (missed p Q S).image code ⊆ (groups p Q \ S) ×ˢ Icc 1 Q := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨bounds,absent⟩ := mem_filter.mp hd
    have fit := mem_Icc.mp bounds
    apply mem_product.mpr
    exact ⟨mem_sdiff.mpr ⟨mem_image.mpr ⟨d,mem_Icc.mpr ⟨by omega,fit.2⟩,rfl⟩,absent⟩,
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right d hQ,Nat.le_of_dvd hQ (common_dvd d Q)⟩⟩
  have total := card_le_card sub
  simpa only [size,card_product,Nat.card_Icc,Nat.add_sub_cancel] using total

theorem shared_offset {p j Q h u a d : ℕ} (d1 : 2 ≤ d) (_dp : d < p) (pj : j+2 ≤ p)
    (belongs : rep d Q=u) (bound : a ≤ 2*h) (room : 2*h*Q ≤ p/2) :
    ∃ l,l ≤ p-1-j/d ∧ a*Q*u=l*d := by
  have exact_ : Q/common d Q*common d Q=Q := Nat.div_mul_cancel (common_dvd d Q)
  have decomp := @recovery d Q
  have small := Nat.div_le_self Q (common d Q)
  have size := (Nat.mul_le_mul bound small).trans room
  have jd := Nat.div_le_div_left (a:=j) d1 (by decide)
  refine ⟨a*(Q/common d Q),by omega,?_⟩
  calc
    a*Q*u = a*((Q/common d Q)*common d Q)*(rep d Q) := by rw [exact_,belongs]
    _ = a*(Q/common d Q)*(rep d Q*common d Q) := by ring
    _ = _ := by rw [decomp]

#print axioms missed_count
#print axioms shared_offset
end Erdos142UnmatchedSteps
