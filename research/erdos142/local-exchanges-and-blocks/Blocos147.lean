import Trocas147
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When can a four-term progression cross digit blocks?

The quotient is called a row and the remainder a digit. Arithmetic is over the
integers so the criterion covers progressions in both directions. The theorem
`projection_iff` is an exact test for every choice of row indices.
-/

namespace Erdos142Blocks

def Quad (a b c d : ℤ) : Prop := a + c = 2 * b ∧ b + d = 2 * c

def Rectifies (q : ℤ) (C : Set ℤ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    q ∣ a+c-2*b → q ∣ b+d-2*c → Quad a b c d

def Projects (q : ℤ) (C : Set ℤ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, ∀ i j k l : ℤ,
    Quad (q*i+a) (q*j+b) (q*k+c) (q*l+d) → Quad i j k l

private theorem digit_relations {q a b c d i j k l : ℤ}
    (h : Quad (q*i+a) (q*j+b) (q*k+c) (q*l+d)) :
    q ∣ a+c-2*b ∧ q ∣ b+d-2*c := by
  constructor
  · refine ⟨2*j-i-k, ?_⟩
    linear_combination h.1
  · refine ⟨2*k-j-l, ?_⟩
    linear_combination h.2

/-- Projecting every ordinary four-term progression to its row indices
preserves arithmetic progressions exactly when every modular progression of
digits already satisfies the ordinary integer progression equations. -/
theorem projection_iff {q : ℤ} (hq : q ≠ 0) (C : Set ℤ) :
    Projects q C ↔ Rectifies q C := by
  constructor
  · intro project a ha b hb c hc d hd hu hv
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    have hl : Quad (q*0+a) (q*0+b) (q*(-u)+c) (q*(-2*u-v)+d) := by
      constructor
      · linear_combination hu
      · linear_combination hv
    obtain ⟨h₁,h₂⟩ := project a ha b hb c hc d hd 0 0 (-u) (-2*u-v) hl
    have zu : u = 0 := by omega
    have zv : v = 0 := by omega
    subst u; subst v
    constructor <;> simp_all <;> omega
  · intro rect a ha b hb c hc d hd i j k l hl
    obtain ⟨u,v⟩ := digit_relations hl
    obtain ⟨u',v'⟩ := rect a ha b hb c hc d hd u v
    have h₁ : q*(i+k-2*j) = 0 := by linear_combination hl.1 - u'
    have h₂ : q*(j+l-2*k) = 0 := by linear_combination hl.2 - v'
    have h₁' := (mul_eq_zero.mp h₁).resolve_left hq
    have h₂' := (mul_eq_zero.mp h₂).resolve_left hq
    constructor <;> omega

def Free (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, Quad a b c d → a = b

def Stack (q : ℤ) (A : Set ℤ) (F : ℤ → Set ℤ) : Set ℤ :=
  {x | ∃ i ∈ A, ∃ a ∈ F i, x = q*i+a}

/-- Each row may use a different set of digits. This theorem applies to
arbitrarily many rows, including infinite row sets. -/
theorem independent_rows {q : ℤ} (hq : q ≠ 0) {C A : Set ℤ}
    (hr : Rectifies q C) (ha : Free A) (F : ℤ → Set ℤ)
    (hC : ∀ i ∈ A, F i ⊆ C) (hf : ∀ i ∈ A, Free (F i)) :
    Free (Stack q A F) := by
  rintro _ ⟨i,hi,a,ha',rfl⟩ _ ⟨j,hj,b,hb,rfl⟩ _ ⟨k,hk,c,hc,rfl⟩ _ ⟨l,hl,d,hd,rfl⟩ H
  have hi' := (projection_iff hq C).2 hr a (hC i hi ha') b (hC j hj hb)
    c (hC k hk hc) d (hC l hl hd) i j k l H
  have hij := ha i hi j hj k hk l hl hi'
  obtain ⟨hik,hil⟩ := hi'
  have hki : k = i := by omega
  have hli : l = i := by omega
  subst j; subst k; subst l
  obtain ⟨d₁,d₂⟩ := digit_relations H
  have hdg := hr a (hC i hi ha') b (hC i hi hb) c (hC i hi hc) d (hC i hi hd) d₁ d₂
  rw [hf i hi a ha' b hb c hc d hd hdg]

-- Numerical certificates and the bridge to the catalogue are appended below.

private def nextDigit (q a b : ℤ) : ℤ := (2*b-a) % q

private theorem next_eq {q a b c : ℤ} (hc₀ : 0 ≤ c) (hc₁ : c < q)
    (h : q ∣ a+c-2*b) : nextDigit q a b = c := by
  obtain ⟨v,hv⟩ := h
  have eq : 2*b-a = c + q*(-v) := by linear_combination -hv
  simp [nextDigit, eq, Int.emod_eq_of_lt hc₀ hc₁]

private def goodPair (q : ℤ) (D : List ℤ) (a b : ℤ) : Bool :=
  let c := nextDigit q a b
  let d := nextDigit q b c
  if D.contains c && D.contains d then decide (a+c=2*b ∧ b+d=2*c) else true

private theorem of_pairs {q : ℤ} {D : List ℤ}
    (bounds : ∀ z ∈ D, 0 ≤ z ∧ z < q)
    (check : D.all (fun a => D.all (goodPair q D a)) = true) :
    Rectifies q {z | z ∈ D} := by
  intro a ha b hb c hc d hd h₁ h₂
  have nc := next_eq (bounds c hc).1 (bounds c hc).2 h₁
  have nd := next_eq (bounds d hd).1 (bounds d hd).2 h₂
  have test := List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb
  change a ∈ D at ha
  change c ∈ D at hc
  change d ∈ D at hd
  simpa [goodPair,nc,nd,hc,hd,Quad] using test

private theorem small_multiple {q z : ℤ} (hlo : -q < z) (hhi : z < q) (div : q ∣ z) :
    z = 0 := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have dn : q ∣ -z := by
      obtain ⟨t,ht⟩ := div
      exact ⟨-t,by rw [ht,mul_neg]⟩
    have h := Int.le_of_dvd (by omega : 0 < -z) dn
    omega
  · exact hz
  · have h := Int.le_of_dvd hz div
    omega

/-- Twice the diameter, plus one, suffices for every subset of an interval. -/
theorem interval_rectifies {a b q : ℤ} {C : Set ℤ}
    (hC : C ⊆ Set.Icc a b) (hw : 2*(b-a) < q) : Rectifies q C := by
  intro x hx y hy z hz t ht h₁ h₂
  obtain ⟨xl,xh⟩ := hC hx
  obtain ⟨yl,yh⟩ := hC hy
  obtain ⟨zl,zh⟩ := hC hz
  obtain ⟨tl,th⟩ := hC ht
  have e₁ := small_multiple (q := q) (z := x+z-2*y) (by omega) (by omega) h₁
  have e₂ := small_multiple (q := q) (z := y+t-2*z) (by omega) (by omega) h₂
  constructor <;> omega

private theorem rectifies_subset {q : ℤ} {B C : Set ℤ}
    (h : Rectifies q C) (sub : B ⊆ C) : Rectifies q B :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

structure Obstruction where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Repr

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def seedDigits : List ℤ := [1,2,3,6,7,8,10,11,17,21,22,23,25,26,28,32,33,34,36,37,42,48,56,60,61,64,66,67,69,73,75,76,78,81,82,83,85,93,101,107,108,111,112,113,115,116,118,126,127,128,130,131,136,137,139,140,142,143,144,147]

def palette : List ℤ := [1,2,3,6,7,8,10,11,17,21,22,23,25,26,28,32,33,34,36,37,42,48,56,60,61,64,66,67,69,73,75,76,78,81,82,83,85,93,99,101,107,108,111,112,113,115,116,117,118,125,126,127,128,130,131,136,137,139,140,142,143,144,145,147]

def Seed : Set ℤ := {x | x ∈ seedDigits}
def Palette : Set ℤ := {x | x ∈ palette}

private theorem palette_bounds (x : ℤ) (hx : x ∈ palette) : 1 ≤ x ∧ x ≤ 147 := by
  have h : palette.all (fun a => decide (1 ≤ a ∧ a ≤ 147)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h x hx

private theorem rows_cons {f : ℤ → Bool} {x : ℤ} {xs : List ℤ}
    (hx : f x = true) (hs : xs.all f = true) : (x::xs).all f = true := by simp [hx,hs]

private theorem ok289_147 : palette.all (goodPair 289 palette 147) = true := by decide +kernel
private theorem ok289_145 : palette.all (goodPair 289 palette 145) = true := by decide +kernel
private theorem ok289_144 : palette.all (goodPair 289 palette 144) = true := by decide +kernel
private theorem ok289_143 : palette.all (goodPair 289 palette 143) = true := by decide +kernel
private theorem ok289_142 : palette.all (goodPair 289 palette 142) = true := by decide +kernel
private theorem ok289_140 : palette.all (goodPair 289 palette 140) = true := by decide +kernel
private theorem ok289_139 : palette.all (goodPair 289 palette 139) = true := by decide +kernel
private theorem ok289_137 : palette.all (goodPair 289 palette 137) = true := by decide +kernel
private theorem ok289_136 : palette.all (goodPair 289 palette 136) = true := by decide +kernel
private theorem ok289_131 : palette.all (goodPair 289 palette 131) = true := by decide +kernel
private theorem ok289_130 : palette.all (goodPair 289 palette 130) = true := by decide +kernel
private theorem ok289_128 : palette.all (goodPair 289 palette 128) = true := by decide +kernel
private theorem ok289_127 : palette.all (goodPair 289 palette 127) = true := by decide +kernel
private theorem ok289_126 : palette.all (goodPair 289 palette 126) = true := by decide +kernel
private theorem ok289_125 : palette.all (goodPair 289 palette 125) = true := by decide +kernel
private theorem ok289_118 : palette.all (goodPair 289 palette 118) = true := by decide +kernel
private theorem ok289_117 : palette.all (goodPair 289 palette 117) = true := by decide +kernel
private theorem ok289_116 : palette.all (goodPair 289 palette 116) = true := by decide +kernel
private theorem ok289_115 : palette.all (goodPair 289 palette 115) = true := by decide +kernel
private theorem ok289_113 : palette.all (goodPair 289 palette 113) = true := by decide +kernel
private theorem ok289_112 : palette.all (goodPair 289 palette 112) = true := by decide +kernel
private theorem ok289_111 : palette.all (goodPair 289 palette 111) = true := by decide +kernel
private theorem ok289_108 : palette.all (goodPair 289 palette 108) = true := by decide +kernel
private theorem ok289_107 : palette.all (goodPair 289 palette 107) = true := by decide +kernel
private theorem ok289_101 : palette.all (goodPair 289 palette 101) = true := by decide +kernel
private theorem ok289_99 : palette.all (goodPair 289 palette 99) = true := by decide +kernel
private theorem ok289_93 : palette.all (goodPair 289 palette 93) = true := by decide +kernel
private theorem ok289_85 : palette.all (goodPair 289 palette 85) = true := by decide +kernel
private theorem ok289_83 : palette.all (goodPair 289 palette 83) = true := by decide +kernel
private theorem ok289_82 : palette.all (goodPair 289 palette 82) = true := by decide +kernel
private theorem ok289_81 : palette.all (goodPair 289 palette 81) = true := by decide +kernel
private theorem ok289_78 : palette.all (goodPair 289 palette 78) = true := by decide +kernel
private theorem ok289_76 : palette.all (goodPair 289 palette 76) = true := by decide +kernel
private theorem ok289_75 : palette.all (goodPair 289 palette 75) = true := by decide +kernel
private theorem ok289_73 : palette.all (goodPair 289 palette 73) = true := by decide +kernel
private theorem ok289_69 : palette.all (goodPair 289 palette 69) = true := by decide +kernel
private theorem ok289_67 : palette.all (goodPair 289 palette 67) = true := by decide +kernel
private theorem ok289_66 : palette.all (goodPair 289 palette 66) = true := by decide +kernel
private theorem ok289_64 : palette.all (goodPair 289 palette 64) = true := by decide +kernel
private theorem ok289_61 : palette.all (goodPair 289 palette 61) = true := by decide +kernel
private theorem ok289_60 : palette.all (goodPair 289 palette 60) = true := by decide +kernel
private theorem ok289_56 : palette.all (goodPair 289 palette 56) = true := by decide +kernel
private theorem ok289_48 : palette.all (goodPair 289 palette 48) = true := by decide +kernel
private theorem ok289_42 : palette.all (goodPair 289 palette 42) = true := by decide +kernel
private theorem ok289_37 : palette.all (goodPair 289 palette 37) = true := by decide +kernel
private theorem ok289_36 : palette.all (goodPair 289 palette 36) = true := by decide +kernel
private theorem ok289_34 : palette.all (goodPair 289 palette 34) = true := by decide +kernel
private theorem ok289_33 : palette.all (goodPair 289 palette 33) = true := by decide +kernel
private theorem ok289_32 : palette.all (goodPair 289 palette 32) = true := by decide +kernel
private theorem ok289_28 : palette.all (goodPair 289 palette 28) = true := by decide +kernel
private theorem ok289_26 : palette.all (goodPair 289 palette 26) = true := by decide +kernel
private theorem ok289_25 : palette.all (goodPair 289 palette 25) = true := by decide +kernel
private theorem ok289_23 : palette.all (goodPair 289 palette 23) = true := by decide +kernel
private theorem ok289_22 : palette.all (goodPair 289 palette 22) = true := by decide +kernel
private theorem ok289_21 : palette.all (goodPair 289 palette 21) = true := by decide +kernel
private theorem ok289_17 : palette.all (goodPair 289 palette 17) = true := by decide +kernel
private theorem ok289_11 : palette.all (goodPair 289 palette 11) = true := by decide +kernel
private theorem ok289_10 : palette.all (goodPair 289 palette 10) = true := by decide +kernel
private theorem ok289_8 : palette.all (goodPair 289 palette 8) = true := by decide +kernel
private theorem ok289_7 : palette.all (goodPair 289 palette 7) = true := by decide +kernel
private theorem ok289_6 : palette.all (goodPair 289 palette 6) = true := by decide +kernel
private theorem ok289_3 : palette.all (goodPair 289 palette 3) = true := by decide +kernel
private theorem ok289_2 : palette.all (goodPair 289 palette 2) = true := by decide +kernel
private theorem ok289_1 : palette.all (goodPair 289 palette 1) = true := by decide +kernel
private theorem rect289 : Rectifies 289 Palette := by
  have bounds (x : ℤ) (hx : x ∈ palette) : 0 ≤ x ∧ x < 289 := by
    have := palette_bounds x hx
    omega
  have checks : palette.all (fun a => palette.all (goodPair 289 palette a)) = true :=
    (rows_cons ok289_1 (rows_cons ok289_2 (rows_cons ok289_3 (rows_cons ok289_6 (rows_cons ok289_7 (rows_cons ok289_8 (rows_cons ok289_10 (rows_cons ok289_11 (rows_cons ok289_17 (rows_cons ok289_21 (rows_cons ok289_22 (rows_cons ok289_23 (rows_cons ok289_25 (rows_cons ok289_26 (rows_cons ok289_28 (rows_cons ok289_32 (rows_cons ok289_33 (rows_cons ok289_34 (rows_cons ok289_36 (rows_cons ok289_37 (rows_cons ok289_42 (rows_cons ok289_48 (rows_cons ok289_56 (rows_cons ok289_60 (rows_cons ok289_61 (rows_cons ok289_64 (rows_cons ok289_66 (rows_cons ok289_67 (rows_cons ok289_69 (rows_cons ok289_73 (rows_cons ok289_75 (rows_cons ok289_76 (rows_cons ok289_78 (rows_cons ok289_81 (rows_cons ok289_82 (rows_cons ok289_83 (rows_cons ok289_85 (rows_cons ok289_93 (rows_cons ok289_99 (rows_cons ok289_101 (rows_cons ok289_107 (rows_cons ok289_108 (rows_cons ok289_111 (rows_cons ok289_112 (rows_cons ok289_113 (rows_cons ok289_115 (rows_cons ok289_116 (rows_cons ok289_117 (rows_cons ok289_118 (rows_cons ok289_125 (rows_cons ok289_126 (rows_cons ok289_127 (rows_cons ok289_128 (rows_cons ok289_130 (rows_cons ok289_131 (rows_cons ok289_136 (rows_cons ok289_137 (rows_cons ok289_139 (rows_cons ok289_140 (rows_cons ok289_142 (rows_cons ok289_143 (rows_cons ok289_144 (rows_cons ok289_145 (rows_cons ok289_147 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact of_pairs bounds checks

private theorem ok291_147 : palette.all (goodPair 291 palette 147) = true := by decide +kernel
private theorem ok291_145 : palette.all (goodPair 291 palette 145) = true := by decide +kernel
private theorem ok291_144 : palette.all (goodPair 291 palette 144) = true := by decide +kernel
private theorem ok291_143 : palette.all (goodPair 291 palette 143) = true := by decide +kernel
private theorem ok291_142 : palette.all (goodPair 291 palette 142) = true := by decide +kernel
private theorem ok291_140 : palette.all (goodPair 291 palette 140) = true := by decide +kernel
private theorem ok291_139 : palette.all (goodPair 291 palette 139) = true := by decide +kernel
private theorem ok291_137 : palette.all (goodPair 291 palette 137) = true := by decide +kernel
private theorem ok291_136 : palette.all (goodPair 291 palette 136) = true := by decide +kernel
private theorem ok291_131 : palette.all (goodPair 291 palette 131) = true := by decide +kernel
private theorem ok291_130 : palette.all (goodPair 291 palette 130) = true := by decide +kernel
private theorem ok291_128 : palette.all (goodPair 291 palette 128) = true := by decide +kernel
private theorem ok291_127 : palette.all (goodPair 291 palette 127) = true := by decide +kernel
private theorem ok291_126 : palette.all (goodPair 291 palette 126) = true := by decide +kernel
private theorem ok291_125 : palette.all (goodPair 291 palette 125) = true := by decide +kernel
private theorem ok291_118 : palette.all (goodPair 291 palette 118) = true := by decide +kernel
private theorem ok291_117 : palette.all (goodPair 291 palette 117) = true := by decide +kernel
private theorem ok291_116 : palette.all (goodPair 291 palette 116) = true := by decide +kernel
private theorem ok291_115 : palette.all (goodPair 291 palette 115) = true := by decide +kernel
private theorem ok291_113 : palette.all (goodPair 291 palette 113) = true := by decide +kernel
private theorem ok291_112 : palette.all (goodPair 291 palette 112) = true := by decide +kernel
private theorem ok291_111 : palette.all (goodPair 291 palette 111) = true := by decide +kernel
private theorem ok291_108 : palette.all (goodPair 291 palette 108) = true := by decide +kernel
private theorem ok291_107 : palette.all (goodPair 291 palette 107) = true := by decide +kernel
private theorem ok291_101 : palette.all (goodPair 291 palette 101) = true := by decide +kernel
private theorem ok291_99 : palette.all (goodPair 291 palette 99) = true := by decide +kernel
private theorem ok291_93 : palette.all (goodPair 291 palette 93) = true := by decide +kernel
private theorem ok291_85 : palette.all (goodPair 291 palette 85) = true := by decide +kernel
private theorem ok291_83 : palette.all (goodPair 291 palette 83) = true := by decide +kernel
private theorem ok291_82 : palette.all (goodPair 291 palette 82) = true := by decide +kernel
private theorem ok291_81 : palette.all (goodPair 291 palette 81) = true := by decide +kernel
private theorem ok291_78 : palette.all (goodPair 291 palette 78) = true := by decide +kernel
private theorem ok291_76 : palette.all (goodPair 291 palette 76) = true := by decide +kernel
private theorem ok291_75 : palette.all (goodPair 291 palette 75) = true := by decide +kernel
private theorem ok291_73 : palette.all (goodPair 291 palette 73) = true := by decide +kernel
private theorem ok291_69 : palette.all (goodPair 291 palette 69) = true := by decide +kernel
private theorem ok291_67 : palette.all (goodPair 291 palette 67) = true := by decide +kernel
private theorem ok291_66 : palette.all (goodPair 291 palette 66) = true := by decide +kernel
private theorem ok291_64 : palette.all (goodPair 291 palette 64) = true := by decide +kernel
private theorem ok291_61 : palette.all (goodPair 291 palette 61) = true := by decide +kernel
private theorem ok291_60 : palette.all (goodPair 291 palette 60) = true := by decide +kernel
private theorem ok291_56 : palette.all (goodPair 291 palette 56) = true := by decide +kernel
private theorem ok291_48 : palette.all (goodPair 291 palette 48) = true := by decide +kernel
private theorem ok291_42 : palette.all (goodPair 291 palette 42) = true := by decide +kernel
private theorem ok291_37 : palette.all (goodPair 291 palette 37) = true := by decide +kernel
private theorem ok291_36 : palette.all (goodPair 291 palette 36) = true := by decide +kernel
private theorem ok291_34 : palette.all (goodPair 291 palette 34) = true := by decide +kernel
private theorem ok291_33 : palette.all (goodPair 291 palette 33) = true := by decide +kernel
private theorem ok291_32 : palette.all (goodPair 291 palette 32) = true := by decide +kernel
private theorem ok291_28 : palette.all (goodPair 291 palette 28) = true := by decide +kernel
private theorem ok291_26 : palette.all (goodPair 291 palette 26) = true := by decide +kernel
private theorem ok291_25 : palette.all (goodPair 291 palette 25) = true := by decide +kernel
private theorem ok291_23 : palette.all (goodPair 291 palette 23) = true := by decide +kernel
private theorem ok291_22 : palette.all (goodPair 291 palette 22) = true := by decide +kernel
private theorem ok291_21 : palette.all (goodPair 291 palette 21) = true := by decide +kernel
private theorem ok291_17 : palette.all (goodPair 291 palette 17) = true := by decide +kernel
private theorem ok291_11 : palette.all (goodPair 291 palette 11) = true := by decide +kernel
private theorem ok291_10 : palette.all (goodPair 291 palette 10) = true := by decide +kernel
private theorem ok291_8 : palette.all (goodPair 291 palette 8) = true := by decide +kernel
private theorem ok291_7 : palette.all (goodPair 291 palette 7) = true := by decide +kernel
private theorem ok291_6 : palette.all (goodPair 291 palette 6) = true := by decide +kernel
private theorem ok291_3 : palette.all (goodPair 291 palette 3) = true := by decide +kernel
private theorem ok291_2 : palette.all (goodPair 291 palette 2) = true := by decide +kernel
private theorem ok291_1 : palette.all (goodPair 291 palette 1) = true := by decide +kernel
private theorem rect291 : Rectifies 291 Palette := by
  have bounds (x : ℤ) (hx : x ∈ palette) : 0 ≤ x ∧ x < 291 := by
    have := palette_bounds x hx
    omega
  have checks : palette.all (fun a => palette.all (goodPair 291 palette a)) = true :=
    (rows_cons ok291_1 (rows_cons ok291_2 (rows_cons ok291_3 (rows_cons ok291_6 (rows_cons ok291_7 (rows_cons ok291_8 (rows_cons ok291_10 (rows_cons ok291_11 (rows_cons ok291_17 (rows_cons ok291_21 (rows_cons ok291_22 (rows_cons ok291_23 (rows_cons ok291_25 (rows_cons ok291_26 (rows_cons ok291_28 (rows_cons ok291_32 (rows_cons ok291_33 (rows_cons ok291_34 (rows_cons ok291_36 (rows_cons ok291_37 (rows_cons ok291_42 (rows_cons ok291_48 (rows_cons ok291_56 (rows_cons ok291_60 (rows_cons ok291_61 (rows_cons ok291_64 (rows_cons ok291_66 (rows_cons ok291_67 (rows_cons ok291_69 (rows_cons ok291_73 (rows_cons ok291_75 (rows_cons ok291_76 (rows_cons ok291_78 (rows_cons ok291_81 (rows_cons ok291_82 (rows_cons ok291_83 (rows_cons ok291_85 (rows_cons ok291_93 (rows_cons ok291_99 (rows_cons ok291_101 (rows_cons ok291_107 (rows_cons ok291_108 (rows_cons ok291_111 (rows_cons ok291_112 (rows_cons ok291_113 (rows_cons ok291_115 (rows_cons ok291_116 (rows_cons ok291_117 (rows_cons ok291_118 (rows_cons ok291_125 (rows_cons ok291_126 (rows_cons ok291_127 (rows_cons ok291_128 (rows_cons ok291_130 (rows_cons ok291_131 (rows_cons ok291_136 (rows_cons ok291_137 (rows_cons ok291_139 (rows_cons ok291_140 (rows_cons ok291_142 (rows_cons ok291_143 (rows_cons ok291_144 (rows_cons ok291_145 (rows_cons ok291_147 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact of_pairs bounds checks

private def obstruction : ℕ → Obstruction
  | 1 => ⟨1,1,1,2⟩
  | 2 => ⟨1,1,1,3⟩
  | 3 => ⟨1,1,1,7⟩
  | 4 => ⟨1,1,1,17⟩
  | 5 => ⟨1,1,1,6⟩
  | 6 => ⟨1,1,1,7⟩
  | 7 => ⟨1,1,1,8⟩
  | 8 => ⟨1,1,1,17⟩
  | 9 => ⟨1,1,1,10⟩
  | 10 => ⟨1,1,1,11⟩
  | 11 => ⟨1,1,1,23⟩
  | 12 => ⟨1,1,1,25⟩
  | 13 => ⟨1,1,1,66⟩
  | 14 => ⟨1,1,1,85⟩
  | 15 => ⟨1,1,1,61⟩
  | 16 => ⟨1,1,1,17⟩
  | 17 => ⟨1,1,1,69⟩
  | 18 => ⟨1,1,1,37⟩
  | 19 => ⟨1,1,1,115⟩
  | 20 => ⟨1,1,1,21⟩
  | 21 => ⟨1,1,1,22⟩
  | 22 => ⟨1,1,1,23⟩
  | 23 => ⟨1,1,1,93⟩
  | 24 => ⟨1,1,1,25⟩
  | 25 => ⟨1,1,1,26⟩
  | 26 => ⟨1,1,1,131⟩
  | 27 => ⟨1,1,1,28⟩
  | 28 => ⟨1,1,1,85⟩
  | 29 => ⟨1,2,3,33⟩
  | 30 => ⟨1,1,1,61⟩
  | 31 => ⟨1,1,1,32⟩
  | 32 => ⟨1,1,1,33⟩
  | 33 => ⟨1,1,1,34⟩
  | 34 => ⟨1,1,1,69⟩
  | 35 => ⟨1,1,1,36⟩
  | 36 => ⟨1,1,1,37⟩
  | 37 => ⟨1,1,1,75⟩
  | 38 => ⟨1,1,1,115⟩
  | 39 => ⟨1,1,1,118⟩
  | 40 => ⟨1,1,1,81⟩
  | 41 => ⟨1,1,1,42⟩
  | 42 => ⟨1,1,1,85⟩
  | 43 => ⟨1,1,1,130⟩
  | 44 => ⟨1,2,3,48⟩
  | 45 => ⟨1,1,1,136⟩
  | 46 => ⟨1,1,1,93⟩
  | 47 => ⟨1,1,1,48⟩
  | 48 => ⟨1,3,101,7⟩
  | 49 => ⟨1,8,64,22⟩
  | 50 => ⟨1,1,1,101⟩
  | 51 => ⟨1,3,56,7⟩
  | 52 => ⟨1,2,3,56⟩
  | 53 => ⟨1,1,1,107⟩
  | 54 => ⟨1,2,3,112⟩
  | 55 => ⟨1,1,1,56⟩
  | 56 => ⟨1,1,1,113⟩
  | 57 => ⟨1,1,1,115⟩
  | 58 => ⟨1,8,73,22⟩
  | 59 => ⟨1,1,1,60⟩
  | 60 => ⟨1,1,1,61⟩
  | 61 => ⟨1,2,3,126⟩
  | 62 => ⟨1,2,3,66⟩
  | 63 => ⟨1,1,1,64⟩
  | 64 => ⟨1,3,69,7⟩
  | 65 => ⟨1,1,1,66⟩
  | 66 => ⟨1,1,1,67⟩
  | 67 => ⟨1,3,139,7⟩
  | 68 => ⟨1,1,1,69⟩
  | 69 => ⟨1,1,1,139⟩
  | 70 => ⟨1,2,3,144⟩
  | 71 => ⟨1,1,1,143⟩
  | 72 => ⟨1,1,1,73⟩
  | 73 => ⟨1,1,1,147⟩
  | 74 => ⟨1,1,1,75⟩
  | 75 => ⟨1,1,1,76⟩
  | 76 => ⟨1,3,81,7⟩
  | 77 => ⟨1,1,1,78⟩
  | 78 => ⟨1,2,3,82⟩
  | 79 => ⟨1,2,3,83⟩
  | 80 => ⟨1,1,1,81⟩
  | 81 => ⟨1,1,1,82⟩
  | 82 => ⟨1,1,1,83⟩
  | 83 => ⟨1,22,126,64⟩
  | 84 => ⟨1,1,1,85⟩
  | 85 => ⟨1,6,11,101⟩
  | 86 => ⟨1,8,101,22⟩
  | 87 => ⟨1,11,21,118⟩
  | 88 => ⟨1,3,93,7⟩
  | 89 => ⟨1,2,3,93⟩
  | 90 => ⟨1,17,33,139⟩
  | 91 => ⟨1,6,11,107⟩
  | 92 => ⟨1,1,1,93⟩
  | 93 => ⟨1,8,108,22⟩
  | 94 => ⟨1,7,107,113⟩
  | 95 => ⟨1,6,11,111⟩
  | 96 => ⟨1,3,101,7⟩
  | 97 => ⟨1,2,3,101⟩
  | 98 => ⟨1,8,113,22⟩
  | 99 => ⟨1,6,11,115⟩
  | 100 => ⟨1,1,1,101⟩
  | 101 => ⟨1,8,116,22⟩
  | 102 => ⟨1,3,107,7⟩
  | 103 => ⟨1,2,3,107⟩
  | 104 => ⟨1,2,3,108⟩
  | 105 => ⟨1,11,21,136⟩
  | 106 => ⟨1,1,1,107⟩
  | 107 => ⟨1,1,1,108⟩
  | 108 => ⟨1,2,3,112⟩
  | 109 => ⟨1,2,3,113⟩
  | 110 => ⟨1,1,1,111⟩
  | 111 => ⟨1,1,1,112⟩
  | 112 => ⟨1,1,1,113⟩
  | 113 => ⟨1,3,118,7⟩
  | 114 => ⟨1,1,1,115⟩
  | 115 => ⟨1,1,1,116⟩
  | 116 => ⟨1,8,131,22⟩
  | 117 => ⟨1,1,1,118⟩
  | 118 => ⟨1,7,131,137⟩
  | 119 => ⟨1,76,32,107⟩
  | 120 => ⟨1,6,11,136⟩
  | 121 => ⟨1,3,126,7⟩
  | 122 => ⟨1,2,3,126⟩
  | 123 => ⟨1,2,3,127⟩
  | 124 => ⟨1,2,3,128⟩
  | 125 => ⟨1,1,1,126⟩
  | 126 => ⟨1,1,1,127⟩
  | 127 => ⟨1,1,1,128⟩
  | 128 => ⟨1,6,11,144⟩
  | 129 => ⟨1,1,1,130⟩
  | 130 => ⟨1,1,1,131⟩
  | 131 => ⟨1,3,136,7⟩
  | 132 => ⟨1,2,3,136⟩
  | 133 => ⟨1,2,3,137⟩
  | 134 => ⟨1,3,139,7⟩
  | 135 => ⟨1,1,1,136⟩
  | 136 => ⟨1,1,1,137⟩
  | 137 => ⟨1,3,142,7⟩
  | 138 => ⟨1,1,1,139⟩
  | 139 => ⟨1,1,1,140⟩
  | 140 => ⟨1,2,3,144⟩
  | 141 => ⟨1,1,1,142⟩
  | 142 => ⟨1,1,1,143⟩
  | 143 => ⟨1,1,1,144⟩
  | 144 => ⟨1,56,111,22⟩
  | 145 => ⟨1,56,111,21⟩
  | 146 => ⟨1,1,1,147⟩
  | 147 => ⟨1,75,2,76⟩
  | 148 => ⟨1,64,127,42⟩
  | 149 => ⟨1,56,111,17⟩
  | 150 => ⟨1,76,1,76⟩
  | 151 => ⟨1,93,34,126⟩
  | 152 => ⟨1,85,17,101⟩
  | 153 => ⟨1,64,127,37⟩
  | 154 => ⟨1,64,127,36⟩
  | 155 => ⟨1,56,111,11⟩
  | 156 => ⟨1,56,111,10⟩
  | 157 => ⟨1,64,127,33⟩
  | 158 => ⟨1,56,111,8⟩
  | 159 => ⟨1,56,111,7⟩
  | 160 => ⟨1,56,111,6⟩
  | 161 => ⟨1,82,2,83⟩
  | 162 => ⟨1,64,127,28⟩
  | 163 => ⟨1,56,111,3⟩
  | 164 => ⟨1,56,111,2⟩
  | 165 => ⟨1,56,111,1⟩
  | 166 => ⟨1,130,93,56⟩
  | 167 => ⟨1,64,127,23⟩
  | 168 => ⟨1,64,127,22⟩
  | 169 => ⟨1,64,127,21⟩
  | 170 => ⟨1,66,131,26⟩
  | 171 => ⟨1,66,131,25⟩
  | 172 => ⟨1,69,137,33⟩
  | 173 => ⟨1,64,127,17⟩
  | 174 => ⟨1,66,131,22⟩
  | 175 => ⟨1,66,131,21⟩
  | 176 => ⟨1,107,37,143⟩
  | 177 => ⟨1,69,137,28⟩
  | 178 => ⟨1,108,37,144⟩
  | 179 => ⟨1,64,127,11⟩
  | 180 => ⟨1,64,127,10⟩
  | 181 => ⟨1,130,78,26⟩
  | 182 => ⟨1,64,127,8⟩
  | 183 => ⟨1,64,127,7⟩
  | 184 => ⟨1,64,127,6⟩
  | 185 => ⟨1,66,131,11⟩
  | 186 => ⟨1,66,131,10⟩
  | 187 => ⟨1,64,127,3⟩
  | 188 => ⟨1,64,127,2⟩
  | 189 => ⟨1,64,127,1⟩
  | 190 => ⟨1,66,131,6⟩
  | 191 => ⟨1,107,22,128⟩
  | 192 => ⟨1,107,21,127⟩
  | 193 => ⟨1,66,131,3⟩
  | 194 => ⟨1,66,131,2⟩
  | 195 => ⟨1,66,131,1⟩
  | 196 => ⟨1,115,33,147⟩
  | 197 => ⟨1,69,137,8⟩
  | 198 => ⟨1,69,137,7⟩
  | 199 => ⟨1,69,137,6⟩
  | 200 => ⟨1,101,1,101⟩
  | 201 => ⟨1,115,28,142⟩
  | 202 => ⟨1,69,137,3⟩
  | 203 => ⟨1,69,137,2⟩
  | 204 => ⟨1,69,137,1⟩
  | 205 => ⟨2,73,144,10⟩
  | 206 => ⟨1,107,7,113⟩
  | 207 => ⟨1,107,6,112⟩
  | 208 => ⟨1,142,75,8⟩
  | 209 => ⟨1,108,6,113⟩
  | 210 => ⟨1,116,21,136⟩
  | 211 => ⟨1,107,2,108⟩
  | 212 => ⟨1,107,1,107⟩
  | 213 => ⟨1,111,8,118⟩
  | 214 => ⟨1,108,1,108⟩
  | 215 => ⟨1,111,6,116⟩
  | 216 => ⟨1,112,7,118⟩
  | 217 => ⟨2,111,3,112⟩
  | 218 => ⟨1,111,3,113⟩
  | 219 => ⟨1,111,2,112⟩
  | 220 => ⟨1,111,1,111⟩
  | 221 => ⟨1,112,2,113⟩
  | 222 => ⟨1,112,1,112⟩
  | 223 => ⟨2,113,1,112⟩
  | 224 => ⟨1,113,1,113⟩
  | 225 => ⟨1,118,10,127⟩
  | 226 => ⟨2,115,2,115⟩
  | 227 => ⟨1,115,2,116⟩
  | 228 => ⟨1,115,1,115⟩
  | 229 => ⟨1,126,22,147⟩
  | 230 => ⟨1,116,1,116⟩
  | 231 => ⟨3,128,22,147⟩
  | 232 => ⟨1,127,21,147⟩
  | 233 => ⟨2,128,21,147⟩
  | 234 => ⟨1,118,1,118⟩
  | 235 => ⟨2,127,17,142⟩
  | 236 => ⟨1,127,17,143⟩
  | 237 => ⟨2,128,17,143⟩
  | 238 => ⟨1,128,17,144⟩
  | 239 => ⟨6,126,7,127⟩
  | 240 => ⟨1,126,11,136⟩
  | 241 => ⟨2,127,11,136⟩
  | 242 => ⟨1,127,11,137⟩
  | 243 => ⟨1,127,10,136⟩
  | 244 => ⟨1,131,17,147⟩
  | 245 => ⟨1,126,6,131⟩
  | 246 => ⟨2,127,6,131⟩
  | 247 => ⟨2,126,3,127⟩
  | 248 => ⟨1,126,3,128⟩
  | 249 => ⟨1,126,2,127⟩
  | 250 => ⟨1,126,1,126⟩
  | 251 => ⟨1,127,2,128⟩
  | 252 => ⟨1,127,1,127⟩
  | 253 => ⟨2,128,1,127⟩
  | 254 => ⟨1,128,1,128⟩
  | 255 => ⟨1,131,6,136⟩
  | 256 => ⟨2,130,2,130⟩
  | 257 => ⟨1,130,2,131⟩
  | 258 => ⟨1,130,1,130⟩
  | 259 => ⟨2,131,1,130⟩
  | 260 => ⟨1,131,1,131⟩
  | 261 => ⟨3,137,10,144⟩
  | 262 => ⟨1,137,11,147⟩
  | 263 => ⟨1,136,8,143⟩
  | 264 => ⟨1,136,7,142⟩
  | 265 => ⟨1,137,8,144⟩
  | 266 => ⟨1,137,7,143⟩
  | 267 => ⟨1,137,6,142⟩
  | 268 => ⟨2,136,2,136⟩
  | 269 => ⟨1,136,2,137⟩
  | 270 => ⟨1,136,1,136⟩
  | 271 => ⟨1,139,6,144⟩
  | 272 => ⟨1,137,1,137⟩
  | 273 => ⟨2,139,3,140⟩
  | 274 => ⟨2,139,2,139⟩
  | 275 => ⟨1,139,2,140⟩
  | 276 => ⟨1,139,1,139⟩
  | 277 => ⟨1,142,6,147⟩
  | 278 => ⟨1,140,1,140⟩
  | 279 => ⟨2,142,3,143⟩
  | 280 => ⟨1,142,3,144⟩
  | 281 => ⟨1,142,2,143⟩
  | 282 => ⟨1,142,1,142⟩
  | 283 => ⟨1,143,2,144⟩
  | 284 => ⟨1,143,1,143⟩
  | 285 => ⟨2,144,1,143⟩
  | 286 => ⟨1,144,1,144⟩
  | 287 => ⟨6,147,1,142⟩
  | 288 => ⟨3,147,3,147⟩
  | 290 => ⟨2,147,2,147⟩
  | 292 => ⟨1,147,1,147⟩
  | _ => ⟨0,0,0,0⟩

private def obstructionOK (q : ℕ) : Bool :=
  let o := obstruction q
  decide (o.a ∈ seedDigits ∧ o.b ∈ seedDigits ∧ o.c ∈ seedDigits ∧ o.d ∈ seedDigits ∧
    (q:ℤ) ∣ o.a+o.c-2*o.b ∧ (q:ℤ) ∣ o.b+o.d-2*o.c ∧
    ¬ (o.a+o.c=2*o.b ∧ o.b+o.d=2*o.c))

private theorem objections : ∀ j : Fin 293, 0 < j.val → j.val ≠ 289 → j.val ≠ 291 →
    obstructionOK j.val = true := by decide +kernel

/-- Exact for every positive stride, simultaneously for the original 60
points and every intermediate palette up to the four extra sites of the two
sharp triple exchanges. In particular the property is not monotone at 289. -/
theorem exact_strides {q : ℕ} (hq : 0 < q) {D : Set ℤ}
    (lower : Seed ⊆ D) (upper : D ⊆ Palette) :
    Projects (q:ℤ) D ↔ q = 289 ∨ q = 291 ∨ 293 ≤ q := by
  rw [projection_iff (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)]
  constructor
  · intro h
    by_contra! fail
    obtain ⟨n₁,n₂,small⟩ := fail
    have t := objections ⟨q,by omega⟩ hq n₁ n₂
    simp only [obstructionOK,decide_eq_true_eq] at t
    obtain ⟨ha,hb,hc,hd,h₁,h₂,wrong⟩ := t
    exact wrong (h _ (lower ha) _ (lower hb) _ (lower hc) _ (lower hd) h₁ h₂)
  · rintro (rfl | rfl | h)
    · exact rectifies_subset rect289 upper
    · exact rectifies_subset rect291 upper
    · apply interval_rectifies (a := 1) (b := 147) (fun x hx => palette_bounds x (upper hx))
      omega

open Erdos142Local

private theorem run_isAP (r : Run) (hd : 0 < r.step) :
    ((r.points.toFinset : Finset ℕ) : Set ℕ).IsAPOfLength 4 := by
  rcases r with ⟨a, d⟩
  change 0 < d at hd
  refine ⟨a, d, ?_, ?_⟩
  · have hn : (Run.points ⟨a,d⟩).Nodup := by
      simp [Run.points]
      omega
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hn]
    rfl
  · ext z
    simp only [Finset.mem_coe, List.mem_toFinset]
    constructor
    · intro hz
      simp only [Run.points, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨2, by decide, by simp⟩
      · exact ⟨3, by decide, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      interval_cases i <;> simp [Run.points]

def liftNat (S : Set ℕ) : Set ℤ := (fun x : ℕ => (x : ℤ)) '' S

private def NoRun (S : Set ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → a+3*d ∈ S → False

private theorem catalogue_iff (S : Set ℕ) : S.IsAPOfLengthFree 4 ↔ NoRun S := by
  constructor
  · intro free a d hd ha hb hc he
    let r : Run := ⟨a,d⟩
    have inc : (↑r.points.toFinset : Set ℕ) ⊆ S := by
      intro y hy
      have ym := List.mem_toFinset.mp hy
      simp only [r,Run.points,List.mem_cons,List.not_mem_nil,or_false] at ym
      rcases ym with rfl | rfl | rfl | rfl <;> assumption
    exact (by decide : ¬ ((4 : ℕ∞) ≤ 1)) (free _ inc (run_isAP r hd))
  · rintro nr t ht ⟨a,d,hcard,hpts⟩
    by_cases hd : d = 0
    · subst d
      have heq : t = {a} := by
        ext z
        rw [hpts]
        constructor
        · rintro ⟨i, _, rfl⟩
          simp
        · rintro rfl
          exact ⟨0, by decide, by simp⟩
      simpa [heq] using hcard.ge
    · have inside (i : ℕ) (hi : i < 4) : a + i*d ∈ S := by
        apply ht
        rw [hpts]
        exact ⟨i,by exact_mod_cast hi,by simp⟩
      exact (nr a d (by omega) (by simpa using inside 0 (by decide))
        (by simpa using inside 1 (by decide)) (inside 2 (by decide))
        (inside 3 (by decide))).elim

/-- The integer equations used for projection agree with the catalogue's
definition for natural sets, including progressions in reverse order. -/
theorem free_lift_iff (S : Set ℕ) : Free (liftNat S) ↔ S.IsAPOfLengthFree 4 := by
  rw [catalogue_iff]
  constructor
  · intro free a d hd ha hb hc he
    have h := free _ ⟨a,ha,rfl⟩ _ ⟨a+d,hb,rfl⟩ _ ⟨a+2*d,hc,rfl⟩ _ ⟨a+3*d,he,rfl⟩
      (by constructor <;> push_cast <;> ring)
    dsimp at h
    omega
  · rintro nr _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ ⟨p,t⟩
    dsimp at *
    by_contra neq
    have p' : a+c=2*b := by exact_mod_cast p
    have t' : b+d=2*c := by exact_mod_cast t
    by_cases h : a < b
    · apply nr a (b-a) (by omega) ha
      · convert hb using 1
        omega
      · convert hc using 1
        omega
      · convert hd using 1
        omega
    · apply nr d (c-d) (by omega) hd
      · convert hc using 1
        omega
      · convert hb using 1
        omega
      · convert ha using 1
        omega

private theorem free_subset {S T : Set ℤ} (h : Free T) (sub : S ⊆ T) : Free S :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

private theorem seed_eq_lift : Seed = liftNat (seed : Set ℕ) := by
  have cert : seedDigits.toFinset = seed.image (fun i : ℕ => (i : ℤ)) := by decide +kernel
  ext x
  change (x ∈ seedDigits) ↔ ∃ i ∈ seed, (i:ℤ) = x
  rw [← List.mem_toFinset,cert,Finset.mem_image]

theorem seed_in_palette : Seed ⊆ Palette := by
  have h : seedDigits.all (fun x => palette.contains x) = true := by decide +kernel
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

theorem seed_free : Free Seed := by
  rw [seed_eq_lift, free_lift_iff]
  exact Erdos142Local.safe_sound _ (by decide +kernel)

def spread (A : Finset ℕ) : Finset ℕ :=
  (A.product seed).image (fun z => 289*(z.1-1)+z.2)

private theorem site_bounds {d : ℕ} (hd : d ∈ seed) : 1 ≤ d ∧ d ≤ 147 :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1

/-- Each row contributes all 60 digits, in an interval of length 147, and
the rows are exactly 289 units apart. -/
theorem spread_witness {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hf : (A : Set ℕ).IsAPOfLengthFree 4) :
    spread A ⊆ Finset.Icc 1 (289*(n-1)+147) ∧
    (↑(spread A) : Set ℕ).IsAPOfLengthFree 4 ∧ (spread A).card = 60*A.card := by
  have bounds (i) (hi : i ∈ A) := Finset.mem_Icc.mp (hA hi)
  have seedCard : seed.card = 60 := by decide +kernel
  constructor
  · intro y hy
    obtain ⟨⟨i,d⟩,h,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi,hd⟩ := Finset.mem_product.mp h
    have := bounds i hi
    have := site_bounds hd
    apply Finset.mem_Icc.mpr
    dsimp
    constructor <;> omega
  constructor
  · let A' : Set ℤ := {u | u+1 ∈ liftNat (A : Set ℕ)}
    have af := (free_lift_iff (A : Set ℕ)).2 hf
    have af' : Free A' := by
      intro i hi j hj k hk l hl H
      have h := af (i+1) hi (j+1) hj (k+1) hk (l+1) hl
        (by obtain ⟨u,v⟩ := H; constructor <;> omega)
      omega
    apply (free_lift_iff _).1
    apply free_subset (independent_rows (q := 289) (by decide) rect289 af' (fun _ => Seed)
      (fun _ _ => seed_in_palette) (fun _ _ => seed_free))
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨i,d⟩,h,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hd⟩ := Finset.mem_product.mp h
    have low := (bounds i hi).1
    refine ⟨(i:ℤ)-1, ?_,(d:ℤ), ?_, ?_⟩
    · change ((i:ℤ)-1)+1 ∈ liftNat (A : Set ℕ)
      exact ⟨i,hi,by simp⟩
    · rw [seed_eq_lift]
      exact ⟨d,hd,rfl⟩
    · dsimp
      simp [Nat.cast_sub low]
  · have inj : Set.InjOn (fun z : ℕ × ℕ => 289*(z.1-1)+z.2) ↑(A.product seed) := by
      rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
      obtain ⟨hi,ha⟩ := Finset.mem_product.mp hi
      obtain ⟨hj,hb⟩ := Finset.mem_product.mp hj
      have := bounds i hi
      have := bounds j hj
      have := site_bounds ha
      have := site_bounds hb
      dsimp at he
      apply Prod.ext <;> dsimp <;> omega
    rw [spread,Finset.card_image_of_injOn inj,Finset.product_eq_sprod,Finset.card_product,
      seedCard,Nat.mul_comm]

/-- A lower bound for the catalogue's actual extremal number, for every
natural n. The interval length keeps both endpoints of the seed. -/
theorem four_progression_recurrence (n : ℕ) :
    60 * Set.IsAPOfLengthFree.maxCard 4 n ≤
      Set.IsAPOfLengthFree.maxCard 4 (289*(n-1)+147) := by
  let sizes (m : ℕ) : Set ℕ := {Finset.card A | (A) (_ : A ⊆ Finset.Icc 1 m)
    (_ : (A : Set ℕ).IsAPOfLengthFree 4)}
  have bounded (m : ℕ) : BddAbove (sizes m) := by
    refine ⟨(Finset.Icc 1 m).card, ?_⟩
    rintro k ⟨A,ha,_,rfl⟩
    exact Finset.card_le_card ha
  have nonempty : (sizes n).Nonempty := by
    refine ⟨0,∅,by simp,?_,rfl⟩
    apply (catalogue_iff _).2
    intro a d hd ha
    simp at ha
  obtain ⟨A,ha,hf,he⟩ := Nat.sSup_mem nonempty (bounded n)
  obtain ⟨ht,hfree,hcard⟩ := spread_witness ha hf
  change 60*sSup (sizes n) ≤ sSup (sizes (289*(n-1)+147))
  apply le_csSup (bounded _)
  exact ⟨spread A,ht,hfree,hcard.trans (congrArg (60*·) he)⟩

def optionMask (t : Fin 3) : ℕ :=
  if t.val = 0 then seedMask else if t.val = 1 then
    219614709781417123621335463259558711019048398
  else 258640928642100484449978246507733736768015822

private theorem option_checks : ∀ t : Fin 3, safe (optionMask t) = true ∧
    (members (optionMask t)).image (fun z : ℕ => (z : ℤ)) ⊆ palette.toFinset ∧
    (members (optionMask t)).card = (if t.val=0 then 60 else 59) := by decide +kernel

/-- On each row one may independently choose the original seed or either
of the two sharp four-deletion / three-insertion witnesses. -/
theorem independent_exchange_choices {A : Set ℤ} (hA : Free A) (choice : ℤ → Fin 3) :
    Free (Stack 289 A (fun i => liftNat (members (optionMask (choice i)) : Set ℕ))) := by
  apply independent_rows (q := 289) (by decide) rect289 hA
  · rintro i _ _ ⟨x,hx,rfl⟩
    exact List.mem_toFinset.mp ((option_checks (choice i)).2.1 (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  · intro i _
    exact (free_lift_iff _).2 (safe_sound _ (option_checks (choice i)).1)

theorem lower_3600 : 3600 ≤ Set.IsAPOfLengthFree.maxCard 4 42341 := by
  have low := Nat.mul_le_mul_left 60 Erdos142Local.seed_lower_bound
  exact low.trans (four_progression_recurrence 147)

#print axioms projection_iff
#print axioms independent_rows
#print axioms exact_strides
#print axioms spread_witness
#print axioms four_progression_recurrence
#print axioms independent_exchange_choices
#print axioms lower_3600
end Erdos142Blocks
