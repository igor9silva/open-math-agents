import PalavrasQuadraticas

/-! An exhaustive truth table can be divided into prefix cases. Within one
case the remaining coordinates are carried by the bit positions of one word. -/
namespace Erdos142BitSliced

def allWord (k : ℕ) := 2^(2^k)-1

def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i =>
    (if i=k then allWord k <<< 2^k else
      let c := column k i
      c ||| (c <<< 2^k)) % 2^(2^(k+1))

private theorem bounded (k i : ℕ) : column k i<2^(2^k) := by
  cases k with
  | zero => simp [column]
  | succ k => exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem realizes (k : ℕ) (v : ℕ → Bool) :
    ∃ j<2^k, ∀ i<k, (column k i).testBit j=v i := by
  induction k with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ k ih =>
    obtain ⟨j,hj,bits⟩ := ih
    have twice : 2^(k+1)=2^k+2^k := by rw [pow_succ]; omega
    by_cases h : v k=true
    · refine ⟨j+2^k,by omega,?_⟩
      intro i hi
      have low : j+2^k<2^(k+1) := by omega
      have high : 2^k≤j+2^k := by omega
      by_cases eq : i=k
      · subst i
        simp [column,h,allWord,low,high,hj]
      · have earlier := bits i (by omega)
        have zero : (column k i).testBit (j+2^k)=false := Nat.testBit_lt_two_pow
          ((bounded k i).trans_le (Nat.pow_le_pow_right (by decide : 0<2) high))
        simp [column,eq,low,high,zero,earlier]
    · refine ⟨j,by omega,?_⟩
      intro i hi
      have low : j<2^(k+1) := by omega
      by_cases eq : i=k
      · subst i
        simp [column,low,show ¬j≥2^k by omega,Bool.eq_false_iff.mpr h]
      · simp [column,eq,low,show ¬j≥2^k by omega,bits i (by omega)]

def mixedCol (k b p i : ℕ) : ℕ :=
  if i<k then column k i
  else if (column b (i-k)).testBit p then allWord k else 0

theorem realizes_mixed (k b : ℕ) (v : ℕ → Bool) :
    ∃ p<2^b, ∃ j<2^k, ∀ i<k+b, (mixedCol k b p i).testBit j=v i := by
  obtain ⟨j,hj,first⟩ := realizes k v
  obtain ⟨p,hp,last⟩ := realizes b (fun i => v (k+i))
  refine ⟨p,hp,j,hj,?_⟩
  intro i hi
  by_cases lo : i<k
  · simpa [mixedCol,lo] using first i lo
  · have eq := last (i-k) (by omega)
    rw [show k+(i-k)=i by omega] at eq
    cases h : v i <;> simp [mixedCol,lo,eq,h,allWord,hj]

def Atom.fits (n : ℕ) : Atom → Bool
  | .all => true
  | .one i => decide (i<n)
  | .two i j => decide (i<n ∧ j<n)

def SumTree.fits (n : ℕ) : SumTree → Bool
  | .leaf t => t.atom.fits n
  | .plus l r => l.fits n && r.fits n

theorem value_congr {n : ℕ} (e : SumTree) (good : e.fits n=true)
    {a b : ℕ → Bool} (same : ∀ i<n, a i=b i) : e.value a=e.value b := by
  induction e with
  | leaf t =>
    obtain ⟨digits,atom,neg⟩ := t
    cases atom with
    | all => rfl
    | one i =>
      have hi : i<n := of_decide_eq_true good
      simp [SumTree.value,Term.truth,Atom.truth,same i hi]
    | two i j =>
      have h : i<n ∧ j<n := of_decide_eq_true good
      simp [SumTree.value,Term.truth,Atom.truth,same i h.1,same j h.2]
  | plus l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp good
    simp [SumTree.value,hl a,hr b]

abbrev Runs := List (ℕ × ℕ)

def badWord (col : ℕ → ℕ) : Runs → ℕ
  | [] => 0
  | (a,d)::xs => (col a &&& col (a+d) &&& col (a+2*d) &&& col (a+3*d)) ||| badWord col xs

private theorem no_bad (col : ℕ → ℕ) (rs : Runs) (j : ℕ)
    (ok : ∀ s∈rs, ¬((col s.1).testBit j=true ∧ (col (s.1+s.2)).testBit j=true ∧
      (col (s.1+2*s.2)).testBit j=true ∧ (col (s.1+3*s.2)).testBit j=true)) :
    (badWord col rs).testBit j=false := by
  induction rs with
  | nil => simp [badWord]
  | cons s xs ih =>
    obtain ⟨a,d⟩ := s
    have first := ok (a,d) (by simp)
    have rest := ih (fun s h => ok s (List.mem_cons_of_mem _ h))
    simp only [badWord,Nat.testBit_or,Nat.testBit_and,rest,Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨h012,h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h01,h2⟩ := Bool.and_eq_true_iff.mp h012
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h01
    exact first ⟨h0,h1,h2,h3⟩

def checkSlice (k b p guard : ℕ) (rs : Runs) (e : SumTree) : Bool :=
  let col := mixedCol k b p
  let bad := badWord col rs
  let ones := allWord k
  bad==ones || (((e.planes ones col).getD guard 0 ||| bad)==ones)

theorem local_lower (k b guard : ℕ) (rs : Runs) (e : SumTree)
    (fit : e.fits (k+b)=true)
    (bounded : ∀ s∈rs, s.1+3*s.2<k+b)
    (checked : ∀ p : Fin (2^b), checkSlice k b p guard rs e=true)
    (v : ℕ → Bool) (free : ∀ s∈rs, ¬(v s.1=true ∧ v (s.1+s.2)=true ∧
      v (s.1+2*s.2)=true ∧ v (s.1+3*s.2)=true)) :
    2^guard≤e.value v := by
  obtain ⟨p,hp,j,hj,same⟩ := realizes_mixed k b v
  let col := mixedCol k b p
  have live : (allWord k).testBit j=true := by simp [allWord,hj]
  have good : (badWord col rs).testBit j=false := by
    apply no_bad
    intro s hs
    have cap := bounded s hs
    change ¬((mixedCol k b p s.1).testBit j=true ∧ _)
    simpa only [col,same s.1 (by omega),same (s.1+s.2) (by omega),
      same (s.1+2*s.2) (by omega),same (s.1+3*s.2) cap] using free s hs
  have bit : ((e.planes (allWord k) col).getD guard 0).testBit j=true := by
    rcases Bool.or_eq_true_iff.mp (checked ⟨p,hp⟩) with first|second
    · have eq : badWord col rs=allWord k := eq_of_beq first
      rw [eq,live] at good
      contradiction
    · have eq : ((e.planes (allWord k) col).getD guard 0 ||| badWord col rs)=allWord k :=
        eq_of_beq second
      have out := congrArg (fun z : ℕ => z.testBit j) eq
      simpa only [Nat.testBit_or,good,Bool.or_false,live] using out
  rw [←value_congr e fit same,←tree_exact e (allWord k) col j live]
  exact lower_of_bit _ _ _ bit

#print axioms local_lower
end Erdos142BitSliced
