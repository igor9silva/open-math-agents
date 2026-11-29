import EmpacotaDistancia101

/-! A word implementation of the bounded-deletion checker. Its correctness is
proved against the finite-set version for every certificate and every mask. -/
namespace Erdos142PackingWords
open Finset Erdos142Reduction Erdos142LocalPacking
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

def support (m : ℕ) : Finset G := univ.filter (fun x : G => m.testBit x.val=true)

@[simp] theorem membership {x : G} {m : ℕ} : x∈support m ↔ m.testBit x.val=true := by simp [support]

def encode : List G → ℕ
| [] => 0
| x::xs => 2^x.val ||| encode xs

private theorem encoded (xs : List G) (x : G) : (encode xs).testBit x.val=true ↔ x∈xs := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    simp only [encode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr (Iff.intro (fun e => (ZMod.val_injective 101 e).symm)
      (fun e => congrArg ZMod.val e.symm)) Iff.rfl

def runWord (a d : G) := encode [a,a+d,a+2*d,a+3*d]

private theorem run_support (a d : G) : support (runWord a d)=run a d := by
  ext x
  simp [runWord,encoded,run]

private def clear (m e : ℕ) := m ^^^ (m &&& e)

private theorem cleared (m e : ℕ) : support (clear m e)=support m \ support e := by
  ext x
  simp only [membership,mem_sdiff,clear,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit x.val <;> cases e.testBit x.val <;> decide

private theorem adjoin (m : ℕ) (z : G) : support (m ||| 2^z.val)=insert z (support m) := by
  ext x
  simp only [membership,mem_insert,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  exact or_comm.trans (or_congr (Iff.intro (fun e => (ZMod.val_injective 101 e).symm)
    (fun e => congrArg ZMod.val e.symm)) Iff.rfl)

private theorem includes {e d y : ℕ} (eq : e &&& (d ||| y)=e) : support e⊆support d∪support y := by
  intro x hx
  have atx := congrArg (fun m : ℕ => m.testBit x.val) eq
  have present := membership.mp hx
  simp [present] at atx
  simpa using atx

def coversFast (y : ℕ) : List (G × G) → ℕ → Bool
| [], _ => true
| (a,d)::rs, base =>
  let e := runWord a d
  decide (d≠0) && decide (e &&& (base ||| y)=e) && coversFast y rs (clear base e)

private theorem covers_reflect (y : ℕ) (rs : List (G × G)) (d : ℕ)
    (ok : coversFast y rs d=true) : covers (support y) rs (support d)=true := by
  induction rs generalizing d with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nz,subset⟩ := Bool.and_eq_true_iff.mp both
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨of_decide_eq_true nz,?_⟩,?_⟩
    · rw [←run_support]
      exact includes (of_decide_eq_true subset)
    · simpa only [cleared,run_support] using ih _ rest

def checkFast (h base : ℕ) : Tree → ℕ → ℕ → List G → Bool
| .room, j, _, left => decide (j+left.length≤h)
| .veto rs, _, y, _ => decide (h<rs.length) && coversFast y rs base
| .split yes no, j, y, x::xs =>
  checkFast h base yes (j+1) (y ||| 2^x.val) xs && checkFast h base no j y xs
| .split _ _, _, _, [] => false

private theorem reflect_tree (h base : ℕ) (tree : Tree) (j y : ℕ) (left : List G)
    (bound : (support y).card≤j) (ok : checkFast h base tree j y left=true) :
    check h (support base) tree (support y) left=true := by
  induction tree generalizing j y left with
  | room => exact decide_eq_true ((Nat.add_le_add_right bound _).trans (of_decide_eq_true ok))
  | veto rs =>
    obtain ⟨n,pass⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨n,covers_reflect _ _ _ pass⟩
  | split yes no iy ino =>
    cases left with
    | nil => simp [checkFast] at ok
    | cons x xs =>
      obtain ⟨accept,reject⟩ := Bool.and_eq_true_iff.mp ok
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,ino _ _ _ bound reject⟩
      rw [←adjoin]
      exact iy _ _ _ (by rw [adjoin]; exact (card_insert_le _ _).trans (Nat.add_le_add_right bound 1)) accept

theorem start_word {D A : Finset G} {h base : ℕ} (free : Free A) (budget : (D \ A).card≤h)
    (exactBase : support base=D) {left : List G} (outsiders : ∀ x : G, x∉D → x∈left)
    {tree : Tree} (ok : checkFast h base tree 0 0 left=true) : (A \ D).card≤h := by
  have empty : support 0=∅ := by ext x; simp
  have proof := reflect_tree h base tree 0 0 left (by simp [empty]) ok
  rw [empty,exactBase] at proof
  exact start free budget outsiders proof

#print axioms start_word
end Erdos142PackingWords
