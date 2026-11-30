import ExcecoesPorBlocos101

/-! Classify free supersets from positive and negative membership data. In
particular a root with no negative data leaves every outside point available. -/
namespace Erdos142CoreExtensions
open Finset Erdos142Reduction Erdos142Packed Erdos142SquareExamples
open Erdos142ParallelColors (Cases union_bit)

def CompletionList (p z cap : ℕ) (solutions : List ℕ) : Prop :=
  ∀ A : Finset G, Free A →
    (∀ x : G,p.testBit x.val=true → x∈A) →
    (∀ x∈A,z.testBit (x:G).val=false) →
    cap<A.card → ∃ w∈solutions,A=decoded w

private theorem tagged {tags : List (ℕ × ℕ)} {n j mode : ℕ} (row : j<n)
    (off : readAt mode j 0=false)
    (allRows : (mode ||| tagsMask tags) &&& fence n 1=fence n 1) :
    ∃ w,(j,w)∈tags := by
  have one : (fence n 1).testBit (position j 0)=true :=
    (fence_at n 1 j 0 (by decide) row (by decide)).trans (by decide)
  change mode.testBit (position j 0)=false at off
  have bit := congrArg (fun w : ℕ => w.testBit (position j 0)) allRows
  simp only [Nat.testBit_and,Nat.testBit_or,one,off,Bool.false_or,Bool.and_true] at bit
  obtain ⟨⟨i,w⟩,mem,digit⟩ := (union_bit _ _ _).mp bit
  change (2^position i 0 : ℕ).testBit (position j 0)=true at digit
  have eq : position i 0=position j 0 := by simpa [Nat.testBit_two_pow] using digit
  have ij : i=j := by unfold position at eq;omega
  exact ⟨w,ij ▸ mem⟩

theorem tree_completions {c : Cases} {p z mode cap : ℕ} {t : Layout} {s : Sheet}
    {tags : List (ℕ × ℕ)} {solutions : List ℕ} (paths : layout c p z=t)
    (flat : spin t.rows mode 1=mode) (colors : sheetChecks t.rows t.present t.absent mode cap s)
    (allRows : (mode ||| tagsMask tags) &&& fence t.rows 1=fence t.rows 1)
    (forced : ∀ q∈tags,∀ x : G,x∈decoded q.2 → readAt t.present q.1 x=true)
    (closed : ∀ q∈tags,saturatedWord q.2) (listed : ∀ q∈tags,q.2∈solutions) :
    CompletionList p z cap solutions := by
  intro A safe fixed denied large
  obtain ⟨j,row,ok⟩:=layout_pick c p z A fixed denied
  rw [paths] at row ok
  cases side : readAt mode j 0 with
  | true =>
    have active (x : G) (_ : x∈(univ:Finset G)) : readAt mode j x=true :=
      (constant_block row flat x).trans side
    have bound : A.card≤cap := by
      simpa using scoped_bound row ok.1 ok.2 safe active colors.1 colors.2.1 colors.2.2
    omega
  | false =>
    obtain ⟨w,hw⟩:=tagged row side allRows
    exact ⟨w,listed (j,w) hw,
      forcedMaximal safe (fun x hx => ok.1 x (forced (j,w) hw x hx)) (closed _ hw)⟩

theorem split_completions (p z cap : ℕ) (solutions : List ℕ) (x : G)
    (yes : CompletionList (p ||| 2^x.val) z cap solutions)
    (no : CompletionList p (z ||| 2^x.val) cap solutions) :
    CompletionList p z cap solutions := by
  intro A safe fixed denied large
  by_cases hx : x∈A
  · apply yes A safe _ denied large
    intro y hit
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with hit|eq
    · exact fixed y hit
    · exact (ZMod.val_injective 101 eq) ▸ hx
  · apply no A safe fixed _ large
    intro y hy
    have ne : x.val≠y.val:=fun h => hx ((ZMod.val_injective 101 h).symm ▸ hy)
    simp [Nat.testBit_or,ne,denied y hy]

theorem positive_completions {p cap : ℕ} {solutions : List ℕ}
    (cert : CompletionList p 0 cap solutions) {A : Finset G}
    (safe : Free A) (contains : decoded p ⊆ A) (large : cap<A.card) :
    ∃ w∈solutions,A=decoded w :=
  cert A safe (fun x hx => contains (by simpa [decoded] using hx)) (by simp) large

#print axioms tree_completions
#print axioms split_completions
#print axioms positive_completions
end Erdos142CoreExtensions
