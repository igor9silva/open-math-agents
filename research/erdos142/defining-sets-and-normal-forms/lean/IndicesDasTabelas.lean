import TabelaQuadratica

/-! Relate truth-table positions to ordinary binary labels of subsets. -/
namespace Erdos142BitSliced
set_option maxHeartbeats 1700000

private theorem column_bounded (k i : ℕ) : column k i<2^(2^k) := by
  cases k with
  | zero => simp [column]
  | succ k => exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem column_digit {k i j : ℕ} (index : i<k) (lane : j<2^k) :
    (column k i).testBit j=j.testBit i := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    have twice : 2^(k+1)=2^k+2^k := by rw [pow_succ];omega
    by_cases top : i=k
    · subst i
      by_cases high : 2^k≤j
      · have diff : j-2^k<2^k := by omega
        have digit:=Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt high lane
        simp [column,allWord,lane,high,diff,digit]
      · have digit:=Nat.testBit_lt_two_pow (show j<2^k by omega)
        simp [column,allWord,lane,high,digit]
    · have ik : i<k := by omega
      by_cases high : 2^k≤j
      · have diff : j-2^k<2^k := by omega
        have zero : (column k i).testBit j=false := Nat.testBit_lt_two_pow
          ((column_bounded k i).trans_le (Nat.pow_le_pow_right (by decide : 0<2) high))
        have old : j.testBit i=(j-2^k).testBit i := by
          conv_lhs => rw [show j=2^k+(j-2^k) by omega]
          exact Nat.testBit_two_pow_add_gt ik _
        simp [column,top,lane,high,zero,ih ik diff,old]
      · simp [column,top,lane,high,ih ik (show j<2^k by omega)]

theorem packed_digit {k b w i : ℕ} (word : w<2^(k+b)) (index : i<k+b) :
    (mixedCol k b (w/2^k) i).testBit (w%2^k)=w.testBit i := by
  have low := Nat.mod_lt w (Nat.two_pow_pos k)
  by_cases lt : i<k
  · simp [mixedCol,lt,column_digit lt low,Nat.testBit_mod_two_pow]
  · have div : w/2^k<2^b := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (by simpa only [pow_add,Nat.mul_comm (2^k)] using word)
    have di : i-k<b := by omega
    have eq : (column b (i-k)).testBit (w/2^k)=w.testBit i := by
      rw [column_digit di div,Nat.testBit_div_two_pow,show i-k+k=i by omega]
    cases h : w.testBit i <;> simp [mixedCol,lt,eq,h,allWord,low]

def listed (k p : ℕ) : List ℕ → ℕ
  | [] => 0
  | w::ws => (if w/2^k=p then 2^(w%2^k) else 0) ||| listed k p ws

theorem locate {k p j : ℕ} {ws : List ℕ} (hit : (listed k p ws).testBit j=true) :
    ∃ w∈ws,w/2^k=p ∧ w%2^k=j := by
  induction ws with
  | nil => simp [listed] at hit
  | cons a as ih =>
    simp only [listed,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first|next
    · by_cases same : a/2^k=p
      · simp [same,Nat.testBit_two_pow] at first
        exact ⟨a,by simp,same,first⟩
      · simp [same] at first
    · obtain ⟨w,hw,h⟩:=ih next
      exact ⟨w,List.mem_cons_of_mem _ hw,h⟩

#print axioms packed_digit
end Erdos142BitSliced
