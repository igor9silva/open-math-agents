import GradeComVariosCentros

namespace Erdos142ManyCenters
set_option maxHeartbeats 1500000

/-- A pair of columns in a fixed band blocks all small divisors at once. -/
theorem guards {D p s : ℕ} (left : ℕ) (wide : D.factorial ≤ s) :
    ∃ b g,left < b ∧ b < g ∧ g ≤ left+3*s ∧
      ∀ d,0 < d → d ≤ D → d ∣ b ∧ d ∣ p-g := by
  let T := D.factorial
  let b := (left/T+1)*T
  let g := b+T+p%T
  have tp : 0 < T := Nat.factorial_pos _
  have rem := Nat.mod_lt left tp
  have part := Nat.mod_add_div left T
  rw [mul_comm T] at part
  have remp := Nat.mod_lt p tp
  have band : left < b ∧ b ≤ left+T := by dsimp only [b]; rw [Nat.add_mul,one_mul]; omega
  have loc : b < g ∧ g ≤ left+3*s := by dsimp [g]; change T ≤ s at wide; omega
  have tb : T ∣ b := dvd_mul_left T _
  have gm : g % T = p % T := by
    dsimp only [g,b]
    simp [Nat.add_mod]
  refine ⟨b,g,band.1,loc.1,loc.2,?_⟩
  intro d d1 small
  have div := Nat.dvd_factorial d1 small
  exact ⟨div.trans tb,div.trans (Nat.ModEq.dvd' gm)⟩

theorem after_col {p b : ℕ} (q : ℕ) (bp : b < p) : (q*p+b)%p=b := by
  simp [Nat.add_mod,Nat.mod_eq_of_lt bp]

theorem before_col {p b x c : ℕ} (bp : b < p) (xc : x ≤ c*p)
    (res : (b:ZMod p) = -(x:ZMod p)) : (c*p-x)%p=b := by
  have v : ((c*p-x:ℕ):ZMod p)=(b:ZMod p) := by rw [Nat.cast_sub xc,res]; simp
  have eq := congrArg ZMod.val v
  simpa only [ZMod.val_natCast,ZMod.val_natCast_of_lt bp,Nat.mod_eq_of_lt bp] using eq

end Erdos142ManyCenters
