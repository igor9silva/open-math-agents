import FronteirasDePrefixos

namespace Erdos142Frontier4
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixFrontier
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000

private def lower (n : ℕ) := ([0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16] : List ℕ)[n]?.getD 0
private def quota (n : ℕ) := ([0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 13, 14] : List ℕ)[n]?.getD 0
private def witness (n : ℕ) := maskSet n (([0, 2, 6, 14, 22, 46, 110, 206, 366, 878, 1902, 3694, 7278, 11726, 29038, 54198, 100206, 231278, 362350, 755566, 1509230, 3606382, 6752110, 14905710, 23922542, 59470190, 121177966, 193687918] : List ℕ)[n]?.getD 0)

private theorem examples : ∀ i : Fin 28, witness i.val ⊆ Icc 1 i.val ∧
    ¬containsRun 4 i.val (witness i.val) ∧ (witness i.val).card=lower i.val := by intro i; fin_cases i <;> decide +kernel
#print axioms examples
private theorem thresholds : ∀ i : Fin 28, 0 < i.val →
    0 < lower i.val ∧ 7*(quota i.val-1) ≤ 6*lower i.val := by decide +kernel
private theorem step0 : frontier 4 quota 0 = {∅} := rfl
private theorem step1 : frontier 4 quota 1 = {{1}} := by
  change (((frontier 4 quota 0).biUnion fun S => {S,insert 1 S}).filter fun S => quota 1 ≤ S.card ∧ ¬finishingRun 4 1 S) = _
  rw [step0]
  decide +kernel
private theorem step2 : frontier 4 quota 2 = {{1,2}} := by
  change (((frontier 4 quota 1).biUnion fun S => {S,insert 2 S}).filter fun S => quota 2 ≤ S.card ∧ ¬finishingRun 4 2 S) = _
  rw [step1]
  decide +kernel
private theorem step3 : frontier 4 quota 3 = {{1,2,3}} := by
  change (((frontier 4 quota 2).biUnion fun S => {S,insert 3 S}).filter fun S => quota 3 ≤ S.card ∧ ¬finishingRun 4 3 S) = _
  rw [step2]
  decide +kernel
private theorem step4 : frontier 4 quota 4 = {{1,2,3}} := by
  change (((frontier 4 quota 3).biUnion fun S => {S,insert 4 S}).filter fun S => quota 4 ≤ S.card ∧ ¬finishingRun 4 4 S) = _
  rw [step3]
  decide +kernel
private theorem step5 : frontier 4 quota 5 = {{1,2,3,5}} := by
  change (((frontier 4 quota 4).biUnion fun S => {S,insert 5 S}).filter fun S => quota 5 ≤ S.card ∧ ¬finishingRun 4 5 S) = _
  rw [step4]
  decide +kernel
private theorem step6 : frontier 4 quota 6 = {{1,2,3,5,6}} := by
  change (((frontier 4 quota 5).biUnion fun S => {S,insert 6 S}).filter fun S => quota 6 ≤ S.card ∧ ¬finishingRun 4 6 S) = _
  rw [step5]
  decide +kernel
private theorem step7 : frontier 4 quota 7 = {{1,2,3,5,6}} := by
  change (((frontier 4 quota 6).biUnion fun S => {S,insert 7 S}).filter fun S => quota 7 ≤ S.card ∧ ¬finishingRun 4 7 S) = _
  rw [step6]
  decide +kernel
private theorem step8 : frontier 4 quota 8 = {{1,2,3,5,6,8}} := by
  change (((frontier 4 quota 7).biUnion fun S => {S,insert 8 S}).filter fun S => quota 8 ≤ S.card ∧ ¬finishingRun 4 8 S) = _
  rw [step7]
  decide +kernel
private theorem step9 : frontier 4 quota 9 = {{1,2,3,5,6,8,9}} := by
  change (((frontier 4 quota 8).biUnion fun S => {S,insert 9 S}).filter fun S => quota 9 ≤ S.card ∧ ¬finishingRun 4 9 S) = _
  rw [step8]
  decide +kernel
private theorem step10 : frontier 4 quota 10 = {{1,2,3,5,6,8,9},{1,2,3,5,6,8,9,10}} := by
  change (((frontier 4 quota 9).biUnion fun S => {S,insert 10 S}).filter fun S => quota 10 ≤ S.card ∧ ¬finishingRun 4 10 S) = _
  rw [step9]
  decide +kernel
private theorem step11 : frontier 4 quota 11 = {{1,2,3,5,6,8,9},{1,2,3,5,6,8,9,10}} := by
  change (((frontier 4 quota 10).biUnion fun S => {S,insert 11 S}).filter fun S => quota 11 ≤ S.card ∧ ¬finishingRun 4 11 S) = _
  rw [step10]
  decide +kernel
private theorem step12 : frontier 4 quota 12 = {{1,2,3,5,6,8,9},{1,2,3,5,6,8,9,10}} := by
  change (((frontier 4 quota 11).biUnion fun S => {S,insert 12 S}).filter fun S => quota 12 ≤ S.card ∧ ¬finishingRun 4 12 S) = _
  rw [step11]
  decide +kernel
private theorem step13 : frontier 4 quota 13 = {{1,2,3,5,6,8,9,10}} := by
  change (((frontier 4 quota 12).biUnion fun S => {S,insert 13 S}).filter fun S => quota 13 ≤ S.card ∧ ¬finishingRun 4 13 S) = _
  rw [step12]
  decide +kernel
private theorem step14 : frontier 4 quota 14 = {{1,2,3,5,6,8,9,10}} := by
  change (((frontier 4 quota 13).biUnion fun S => {S,insert 14 S}).filter fun S => quota 14 ≤ S.card ∧ ¬finishingRun 4 14 S) = _
  rw [step13]
  decide +kernel
private theorem step15 : frontier 4 quota 15 = {{1,2,3,5,6,8,9,10,15}} := by
  change (((frontier 4 quota 14).biUnion fun S => {S,insert 15 S}).filter fun S => quota 15 ≤ S.card ∧ ¬finishingRun 4 15 S) = _
  rw [step14]
  decide +kernel
private theorem step16 : frontier 4 quota 16 = {{1,2,3,5,6,8,9,10,15},{1,2,3,5,6,8,9,10,15,16}} := by
  change (((frontier 4 quota 15).biUnion fun S => {S,insert 16 S}).filter fun S => quota 16 ≤ S.card ∧ ¬finishingRun 4 16 S) = _
  rw [step15]
  decide +kernel
private theorem step17 : frontier 4 quota 17 = {{1,2,3,5,6,8,9,10,15,17},{1,2,3,5,6,8,9,10,15,16},{1,2,3,5,6,8,9,10,15,16,17}} := by
  change (((frontier 4 quota 16).biUnion fun S => {S,insert 17 S}).filter fun S => quota 17 ≤ S.card ∧ ¬finishingRun 4 17 S) = _
  rw [step16]
  decide +kernel
private theorem step18 : frontier 4 quota 18 = {{1,2,3,5,6,8,9,10,15,17},{1,2,3,5,6,8,9,10,15,17,18},{1,2,3,5,6,8,9,10,15,16},{1,2,3,5,6,8,9,10,15,16,18},{1,2,3,5,6,8,9,10,15,16,17}} := by
  change (((frontier 4 quota 17).biUnion fun S => {S,insert 18 S}).filter fun S => quota 18 ≤ S.card ∧ ¬finishingRun 4 18 S) = _
  rw [step17]
  decide +kernel
private theorem step19 : frontier 4 quota 19 = {{1,2,3,5,6,8,9,10,15,17,19},{1,2,3,5,6,8,9,10,15,17,18},{1,2,3,5,6,8,9,10,15,17,18,19},{1,2,3,5,6,8,9,10,15,16,19},{1,2,3,5,6,8,9,10,15,16,18},{1,2,3,5,6,8,9,10,15,16,18,19},{1,2,3,5,6,8,9,10,15,16,17},{1,2,3,5,6,8,9,10,15,16,17,19}} := by
  change (((frontier 4 quota 18).biUnion fun S => {S,insert 19 S}).filter fun S => quota 19 ≤ S.card ∧ ¬finishingRun 4 19 S) = _
  rw [step18]
  decide +kernel
private theorem step20 : frontier 4 quota 20 = {{1,2,3,5,6,8,9,10,15,17,19},{1,2,3,5,6,8,9,10,15,17,18},{1,2,3,5,6,8,9,10,15,17,18,19},{1,2,3,5,6,8,9,10,15,16,19},{1,2,3,5,6,8,9,10,15,16,18},{1,2,3,5,6,8,9,10,15,16,18,19},{1,2,3,5,6,8,9,10,15,16,17},{1,2,3,5,6,8,9,10,15,16,17,19}} := by
  change (((frontier 4 quota 19).biUnion fun S => {S,insert 20 S}).filter fun S => quota 20 ≤ S.card ∧ ¬finishingRun 4 20 S) = _
  rw [step19]
  decide +kernel
private theorem step21 : frontier 4 quota 21 = {{1,2,3,5,6,8,9,10,15,17,18,19},{1,2,3,5,6,8,9,10,15,16,18,19},{1,2,3,5,6,8,9,10,15,16,17,19}} := by
  change (((frontier 4 quota 20).biUnion fun S => {S,insert 21 S}).filter fun S => quota 21 ≤ S.card ∧ ¬finishingRun 4 21 S) = _
  rw [step20]
  decide +kernel
private theorem step22 : frontier 4 quota 22 = {{1,2,3,5,6,8,9,10,15,17,18,19},{1,2,3,5,6,8,9,10,15,16,18,19},{1,2,3,5,6,8,9,10,15,16,17,19}} := by
  change (((frontier 4 quota 21).biUnion fun S => {S,insert 22 S}).filter fun S => quota 22 ≤ S.card ∧ ¬finishingRun 4 22 S) = _
  rw [step21]
  decide +kernel
private theorem step23 : frontier 4 quota 23 = {{1,2,3,5,6,8,9,10,15,17,18,19,23}} := by
  change (((frontier 4 quota 22).biUnion fun S => {S,insert 23 S}).filter fun S => quota 23 ≤ S.card ∧ ¬finishingRun 4 23 S) = _
  rw [step22]
  decide +kernel
private theorem step24 : frontier 4 quota 24 = {{1,2,3,5,6,8,9,10,15,17,18,19,23}} := by
  change (((frontier 4 quota 23).biUnion fun S => {S,insert 24 S}).filter fun S => quota 24 ≤ S.card ∧ ¬finishingRun 4 24 S) = _
  rw [step23]
  decide +kernel
private theorem step25 : frontier 4 quota 25 = {{1,2,3,5,6,8,9,10,15,17,18,19,23}} := by
  change (((frontier 4 quota 24).biUnion fun S => {S,insert 25 S}).filter fun S => quota 25 ≤ S.card ∧ ¬finishingRun 4 25 S) = _
  rw [step24]
  decide +kernel
private theorem step26 : frontier 4 quota 26 = {{1,2,3,5,6,8,9,10,15,17,18,19,23}} := by
  change (((frontier 4 quota 25).biUnion fun S => {S,insert 26 S}).filter fun S => quota 26 ≤ S.card ∧ ¬finishingRun 4 26 S) = _
  rw [step25]
  decide +kernel
private theorem step27 : frontier 4 quota 27 = ∅ := by
  change (((frontier 4 quota 26).biUnion fun S => {S,insert 27 S}).filter fun S => quota 27 ≤ S.card ∧ ¬finishingRun 4 27 S) = _
  rw [step26]
  decide +kernel

/-- A lower bound on every simultaneous approximation factor, already forced on a finite prefix. -/
theorem factor_lower {A : Set ℕ} (safe : A.IsAPOfLengthFree 4) {c : ℝ}
    (bound : ∀ n ≤ 27,(r 4 n:ℝ) ≤ c*count A n) : (7:ℝ)/6 ≤ c := by
  by_contra! small
  have feasible := reachable (by decide) safe quota 27 (fun n hn => by
    by_cases z : n=0
    · subst n; exact Nat.zero_le _
    let i : Fin 28 := ⟨n,by omega⟩
    obtain ⟨fit,free,size⟩ := examples i
    have site := certified_lower (by decide) (witness i.val) fit free size
    obtain ⟨pos,step⟩ := thresholds i (by change 0<n; omega)
    exact quota_necessary (a:=7) (b:=6) (by decide) pos site (bound n hn) small _ step)
  simpa [step27] using feasible

#print axioms factor_lower
end Erdos142Frontier4
