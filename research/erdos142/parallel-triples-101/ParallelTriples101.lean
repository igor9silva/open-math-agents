import Mathlib

/-! Fixed-difference triples, their disjointness, five boundary witnesses,
and saturation of the nine-triple example. The full census is supplied separately. -/
namespace ParallelTriples101
open Finset
abbrev G := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Free (A : Finset G) : Prop :=
  ∀ a d : G, d ≠ 0 → ¬(a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A ∧ a+3*d ∈ A)

def starts (A : Finset G) (s : G) : Finset G :=
  A.filter fun x => x+s ∈ A ∧ x+2*s ∈ A

theorem separated {A : Finset G} (safe : Free A) {s : G} (nz : s ≠ 0)
    {x : G} (xt : x ∈ starts A s) : x+s ∉ starts A s ∧ x+2*s ∉ starts A s := by
  obtain ⟨hx, h1, h2⟩ := mem_filter.mp xt
  constructor
  · intro ht
    have last := (mem_filter.mp ht).2.2
    exact safe x s nz ⟨hx,h1,h2,(by convert last using 1; ring)⟩
  · intro ht
    have last := (mem_filter.mp ht).2.1
    exact safe x s nz ⟨hx,h1,h2,(by convert last using 1; ring)⟩

theorem three_times_starts_le (A : Finset G) (safe : Free A) (s : G) (nz : s ≠ 0) :
    3 * (starts A s).card ≤ A.card := by
  let t := starts A s
  let f : G × Fin 3 → G := fun p => p.1 + (p.2.val : G)*s
  have maps : Set.MapsTo f (↑(t ×ˢ (univ : Finset (Fin 3))) : Set _) (↑A) := by
    rintro ⟨x,i⟩ hi
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp (mem_product.mp hi).1
    fin_cases i <;> simp [f] <;> assumption
  have inj : (↑(t ×ˢ (univ : Finset (Fin 3))) : Set _).InjOn f := by
    rintro ⟨x,i⟩ hi ⟨y,j⟩ hj e
    have hx : x ∈ starts A s := (mem_product.mp hi).1
    have hy : y ∈ starts A s := (mem_product.mp hj).1
    have xy1 (h : y=x+s) : False := (separated safe nz hx).1 (h ▸ hy)
    have xy2 (h : y=x+2*s) : False := (separated safe nz hx).2 (h ▸ hy)
    have yx1 (h : x=y+s) : False := (separated safe nz hy).1 (h ▸ hx)
    have yx2 (h : x=y+2*s) : False := (separated safe nz hy).2 (h ▸ hx)
    change x + (i.val : G)*s = y + (j.val : G)*s at e
    fin_cases i <;> fin_cases j <;> norm_num at e
    all_goals first
      | exact Prod.ext e rfl
      | (exfalso; apply xy1; linear_combination -e)
      | (exfalso; apply xy2; linear_combination -e)
      | (exfalso; apply yx1; linear_combination e)
      | (exfalso; apply yx2; linear_combination e)
  simpa [t,Nat.mul_comm] using card_le_card_of_injOn f maps inj

def decode (w : ℕ) : Finset G := univ.filter fun x : G => w.testBit x.val
private def maskFree (w : ℕ) : Prop := ∀ a d : G, d ≠ 0 →
  ¬(w.testBit a.val = true ∧ w.testBit (a+d).val = true ∧
    w.testBit (a+2*d).val = true ∧ w.testBit (a+3*d).val = true)
private instance (w : ℕ) : Decidable (maskFree w) := by unfold maskFree; infer_instance
private theorem from_mask {w : ℕ} (h : maskFree w) : Free (decode w) := by
  simpa [Free,decode,maskFree] using h

def nineMask : ℕ := 2130662117901836754151
def nine := decode nineMask
def nineStarts := decode 304380302557405250593
theorem nine_free : Free nine := from_mask (by decide +kernel)
theorem nine_statistics : nine.card = 27 ∧ starts nine 1 = nineStarts ∧ nineStarts.card = 9 := by
  decide +kernel

def reflectedMask : ℕ := 2132618523475227934951
theorem reflected_pattern :
    decode reflectedMask = nine.image (fun x : G => 70-x) ∧
    starts (decode reflectedMask) 1 = decode 304659789067889704993 := by decide +kernel

theorem extremal_directions : ∀ s : G, (starts nine s).card = 9 ↔ s=1 ∨ s= -1 := by decide +kernel

private def obstruction (x : G) : G × G :=
  let n := ([0,0,0,1,405,0,0,0,506,910,0,0,0,1011,206,5,106,207,6,1920,0,0,0,2021,
    2439,1125,1226,2741,1028,211,1221,111,3239,11,3444,3545,3645,3746,3839,0,0,0,
    3940,4344,0,0,0,4445,2063,4145,4045,2064,5253,0,0,0,5354,1257,5358,5459,
    5560,4553,6263,0,0,0,6364,6768,0,0,0,6869,4554,4655,4454,4555,1244,4153,
    1245,8001,6503,8201,4054,4155,3954,4055,5470,3963,4064,9006,9101,9201,9302,
    9403,9503,9601,9701,9802,9903,10003,10101] : List ℕ).getD x.val 0
  ((n/101 : ℕ), (n%101 : ℕ))

private theorem blocks : ∀ x : G, x ∈ nine ∨
    let a := (obstruction x).1
    let d := (obstruction x).2
    d ≠ 0 ∧ a ∈ insert x nine ∧ a+d ∈ insert x nine ∧
    a+2*d ∈ insert x nine ∧ a+3*d ∈ insert x nine := by decide +kernel

theorem saturated {B : Finset G} (safe : Free B) (inc : nine ⊆ B) : B = nine := by
  apply Subset.antisymm _ inc
  intro x hx
  rcases blocks x with done | blocked
  · exact done
  · let a := (obstruction x).1
    let d := (obstruction x).2
    have fits : insert x nine ⊆ B := insert_subset hx inc
    exact False.elim (safe a d blocked.1 ⟨fits blocked.2.1,fits blocked.2.2.1,
      fits blocked.2.2.2.1,fits blocked.2.2.2.2⟩)

private theorem covered : ∀ x ∈ nine, ∃ t ∈ nineStarts, x=t ∨ x=t+1 ∨ x=t+2 := by decide +kernel

theorem nine_prescribed_force_the_set {B : Finset G} (safe : Free B) (inc : nineStarts ⊆ starts B 1) :
    B = nine := by
  apply saturated safe
  intro x hx
  obtain ⟨t, ht, eq⟩ := covered x hx
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp (inc ht)
  rcases eq with rfl | rfl | rfl
  · exact h0
  · exact h1
  · simpa using h2

private def boundary (w n k : ℕ) : Prop :=
  maskFree w ∧ (decode w).card = n ∧ (starts (decode w) 1).card = k
private instance (w n k : ℕ) : Decidable (boundary w n k) := by unfold boundary; infer_instance

theorem boundary_witnesses : ∀ (n k w : ℕ),
    (n,k,w) ∈ ([(28,8,94555946169132318937579527),(29,8,94555946169132318937580039),
    (30,7,1861141571676678893330006951),(31,7,1861141571676678893330006967)] : List (ℕ × ℕ × ℕ)) →
    Free (decode w) ∧ (decode w).card = n ∧ (starts (decode w) 1).card = k := by
  intro n k w h
  have all : ∀ t ∈ ([(28,8,94555946169132318937579527),(29,8,94555946169132318937580039),
      (30,7,1861141571676678893330006951),(31,7,1861141571676678893330006967)] : List (ℕ × ℕ × ℕ)),
      boundary t.2.2 t.1 t.2.1 := by decide +kernel
  have result := all (n,k,w) h
  exact ⟨from_mask result.1,result.2⟩

#print axioms three_times_starts_le
#print axioms nine_free
#print axioms nine_statistics
#print axioms reflected_pattern
#print axioms extremal_directions
#print axioms nine_prescribed_force_the_set
#print axioms boundary_witnesses
end ParallelTriples101
