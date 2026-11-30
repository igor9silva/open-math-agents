import Transferencia

/-! A finite cyclic four-term test using one arbitrary-precision integer.
The bit at position x is membership of x. All nonzero steps are tested,
including steps of nonmaximal order when the modulus is composite. -/
namespace Erdos142CyclicWords
open Finset Erdos142Periodic Erdos142Transfer

def turn (n d W : ℕ) :=
  ((W >>> d) &&& (2^(n-d)-1)) ||| (W <<< (n-d))

theorem bit_turn {n d x : ℕ} (W : ℕ) (site : x<n) (jump : d<n) :
    (turn n d W).testBit x = W.testBit ((x+d)%n) := by
  simp only [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases small : x<n-d
  · have eq : (x+d)%n = x+d := Nat.mod_eq_of_lt (by omega)
    rw [eq]
    simp [small,show ¬n-d≤x by omega,Nat.add_comm]
  · have big : n-d≤x := by omega
    have eq : (x+d)%n = x-(n-d) := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    simp [small,big,eq]

def starts (n W d : ℕ) :=
  W &&& turn n (d%n) W &&& turn n ((2*d)%n) W &&& turn n ((3*d)%n) W

theorem no_run {n W d a : ℕ} (site : a<n) (clear : starts n W d=0)
    (run : ∀ i : ℕ, i<4 → W.testBit ((a+i*d)%n)=true) : False := by
  have hp : 0<n := by omega
  have bit := congrArg (fun m : ℕ => m.testBit a) clear
  simp only [starts,Nat.testBit_and,bit_turn W site (Nat.mod_lt _ hp),Nat.add_mod_mod] at bit
  have h0 := run 0 (by decide)
  have h1 := run 1 (by decide)
  have h2 := run 2 (by decide)
  have h3 := run 3 (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt site] at h0
  simp only [Nat.one_mul] at h1
  simp [h0,h1,h2,h3] at bit

def window (n W : ℕ) : ℕ → ℕ → Bool
  | 0, first => first == 0 || decide (n≤first) || starts n W first == 0
  | level+1, first => window n W level first && window n W level (first+2^level)

private theorem within {n W : ℕ} (level first off : ℕ) (h : window n W level first=true)
    (inside : off<2^level) (positive : 0<first+off) (below : first+off<n) :
    starts n W (first+off)=0 := by
  induction level generalizing first off with
  | zero =>
    have z : off=0 := by simpa using inside
    subst off
    simpa [window,show first≠0 by omega,show ¬n≤first by omega] using h
  | succ level ih =>
    have parts := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at inside
    by_cases lo : off<2^level
    · exact ih first off parts.1 lo positive below
    · have eq : first+off=first+2^level+(off-2^level) := by omega
      rw [eq]
      exact ih _ _ parts.2 (by omega) (by omega) (by omega)

def digits (width W : ℕ) := (range width).filter fun x => W.testBit x

theorem cyclic_of_window {n W level width : ℕ} (room : n≤2^level)
    (checked : window n W level 0=true) :
    CyclicFree 4 n (Lift (digits width W : Set ℕ)) := by
  rintro ⟨a,d,h0,hq,hd,hdq,run⟩
  lift a to ℕ using h0
  lift d to ℕ using (le_of_lt hd)
  have clear : starts n W d=0 := by
    simpa using within level 0 d checked (by omega) (by omega) (by omega)
  apply no_run (a:=a) (by omega) clear
  intro i hi
  obtain ⟨v,hv,eq⟩ := run (i:ℤ) (by positivity) (by exact_mod_cast hi)
  change (v:ℤ)=((a:ℤ)+(i:ℤ)*(d:ℤ))%(n:ℤ) at eq
  have e : v=(a+i*d)%n := by exact_mod_cast eq
  rw [←e]
  exact (mem_filter.mp hv).2

theorem transfer {n W level L : ℕ} (room : n≤2^level) (fit : L<n)
    (checked : window n W level 0=true) (t : ℕ) :
    (digits (L+1) W).card * Set.IsAPOfLengthFree.maxCard 4 t ≤
      Set.IsAPOfLengthFree.maxCard 4 ((t-1)*n+(L+1)) := by
  have cyc := cyclic_of_window (width:=L+1) room checked
  have hp : 0<(n:ℤ) := by omega
  have tested := (copies_test (k:=4) (h:=2) hp (by decide) (by decide) (by decide) _).2 cyc
  have bounds : digits (L+1) W ⊆ Icc 0 L := by
    intro j hj
    have v := mem_range.mp (mem_filter.mp hj).1
    exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
  simpa only [Nat.add_assoc] using
    extremal_transfer (k:=4) (h:=2) (by decide) (by decide) (by decide) (by decide)
      fit _ bounds tested t

#print axioms cyclic_of_window
#print axioms transfer
end Erdos142CyclicWords
