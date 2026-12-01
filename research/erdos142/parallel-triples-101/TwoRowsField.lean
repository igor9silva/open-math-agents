import Mathlib

/-! The exact two-row obstruction over every field of characteristic different
from two and three. The arguments also work over fields of characteristic zero. -/
namespace ParallelTriples.TwoRowsField

variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def Occupied (s d x : K) : Prop :=
  x = 0 ∨ x = s ∨ x = 2*s ∨ x = d ∨ x = d+s ∨ x = d+2*s

def Four (s d : K) : Prop := ∃ a h : K, h ≠ 0 ∧ Occupied s d a ∧
  Occupied s d (a+h) ∧ Occupied s d (a+2*h) ∧ Occupied s d (a+3*h)

inductive PositiveRatio (s d : K) : Prop where
  | one (e : d=s)
  | two (e : d=2*s)
  | three (e : d=3*s)
  | four (e : d=4*s)
  | half (e : 2*d=s)
  | threeHalves (e : 2*d=3*s)

def Resonant (s d : K) : Prop := PositiveRatio s d ∨ PositiveRatio s (-d)

private abbrev Label := Fin 3 × Fin 2

private def position (s d : K) (q : Label) : K := (q.1.val:K)*s + (q.2.val:K)*d

private theorem labelled {s d x : K} (h : Occupied s d x) : ∃ q, x=position s d q := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(0,0),by norm_num [position]⟩
  · exact ⟨(1,0),by norm_num [position]⟩
  · exact ⟨(2,0),by norm_num [position]⟩
  · exact ⟨(0,1),by norm_num [position]⟩
  · exact ⟨(1,1),by norm_num [position,add_comm]⟩
  · exact ⟨(2,1),by norm_num [position,add_comm]⟩

private def second (x y z : ℕ) : ℤ := x + z - 2*(y:ℤ)
private def rows (a b c : Label) := second a.2 b.2 c.2
private def columns (a b c : Label) := second a.1 b.1 c.1

private theorem switch : ∀ a b c e : Label,
    (a≠b ∧ a≠c ∧ a≠e ∧ b≠c ∧ b≠e ∧ c≠e) →
    rows a b c ≠ 0 ∨ rows b c e ≠ 0 := by decide +kernel

private theorem row_bounds : ∀ a b c : Label, -2 ≤ rows a b c ∧ rows a b c ≤ 2 := by decide +kernel
private theorem column_bounds : ∀ a b c : Label, -4 ≤ columns a b c ∧ columns a b c ≤ 4 := by decide +kernel

private theorem coefficient {s d : K} (a b c : Label)
    (h : position s d a + position s d c = 2*position s d b) :
    (rows a b c : K)*d = -(columns a b c : K)*s := by
  unfold position at h
  simp only [rows,columns,second,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  linear_combination h

private theorem flip {s d : K} (h : Resonant s (-d)) : Resonant s d := by
  simpa only [Resonant,neg_neg,or_comm] using h

private theorem unit_coefficient {t : ℤ} {s d : K} (nz : d≠0)
    (lo : -4 ≤ t) (hi : t ≤ 4) (h : d=(t:K)*s) : Resonant s d := by
  interval_cases t <;> norm_num at h
  · exact Or.inr (.four (by linear_combination -h))
  · exact Or.inr (.three (by linear_combination -h))
  · exact Or.inr (.two (by linear_combination -h))
  · exact Or.inr (.one (by linear_combination -h))
  · exact (nz h).elim
  · exact Or.inl (.one h)
  · exact Or.inl (.two h)
  · exact Or.inl (.three h)
  · exact Or.inl (.four h)

private theorem double_coefficient {t : ℤ} {s d : K} (two : (2:K)≠0) (nz : d≠0)
    (lo : -4 ≤ t) (hi : t ≤ 4) (h : 2*d=(t:K)*s) : Resonant s d := by
  have cancel {x y : K} (eq : 2*x=2*y) : x=y := mul_left_cancel₀ two eq
  interval_cases t <;> norm_num at h
  · exact Or.inr (.two (cancel (by linear_combination -h)))
  · exact Or.inr (.threeHalves (by linear_combination -h))
  · exact Or.inr (.one (cancel (by linear_combination -h)))
  · exact Or.inr (.half (by linear_combination -h))
  · exact (nz (h.resolve_left two)).elim
  · exact Or.inl (.half h)
  · exact Or.inl (.one (h.resolve_right two))
  · exact Or.inl (.threeHalves h)
  · exact Or.inl (.two (cancel (by linear_combination h)))

private theorem from_coefficient {r t : ℤ} {s d : K} (two : (2:K)≠0) (nz : d≠0)
    (lo : -2 ≤ r) (hi : r ≤ 2) (nonzero : r≠0) (small : -4 ≤ t) (big : t ≤ 4)
    (h : (r:K)*d = (t:K)*s) : Resonant s d := by
  have options : r = -2 ∨ r = -1 ∨ r = 1 ∨ r = 2 := by omega
  rcases options with rfl|rfl|rfl|rfl <;> norm_num at h
  · exact flip (double_coefficient two (neg_ne_zero.mpr nz) small big (by linear_combination h))
  · exact flip (unit_coefficient (neg_ne_zero.mpr nz) small big h)
  · exact unit_coefficient nz small big h
  · exact double_coefficient two nz small big h

private theorem necessary {s d : K} (two : (2:K)≠0) (three : (3:K)≠0) (nz : d≠0)
    (prog : Four s d) : Resonant s d := by
  obtain ⟨a,h,step,h0,h1,h2,h3⟩ := prog
  obtain ⟨i,ei⟩ := labelled h0
  obtain ⟨j,ej⟩ := labelled h1
  obtain ⟨k,ek⟩ := labelled h2
  obtain ⟨l,el⟩ := labelled h3
  have separate {u v : Label} {x y : K} (hx : x=position s d u) (hy : y=position s d v)
      (ne : x≠y) : u≠v := by rintro rfl; exact ne (hx.trans hy.symm)
  have th2 := mul_ne_zero two step
  have th3 := mul_ne_zero three step
  have split := switch i j k l ⟨
    separate ei ej (by intro eq; apply step; linear_combination -eq),
    separate ei ek (by intro eq; apply th2; linear_combination -eq),
    separate ei el (by intro eq; apply th3; linear_combination -eq),
    separate ej ek (by intro eq; apply step; linear_combination -eq),
    separate ej el (by intro eq; apply th2; linear_combination -eq),
    separate ek el (by intro eq; apply step; linear_combination -eq)⟩
  have rule (u v w : Label) (different : rows u v w ≠ 0)
      (sum : position s d u + position s d w = 2*position s d v) : Resonant s d := by
    obtain ⟨rlo,rhi⟩ := row_bounds u v w
    obtain ⟨clo,chi⟩ := column_bounds u v w
    apply from_coefficient (t := -columns u v w) two nz rlo rhi different (by omega) (by omega)
    simpa using coefficient u v w sum
  rcases split with first | last
  · apply rule i j k first; rw [←ei,←ej,←ek]; ring
  · apply rule j k l last; rw [←ej,←ek,←el]; ring

private theorem position_occupied (s d : K) (q : Label) : Occupied s d (position s d q) := by
  rcases q with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [position,Occupied,add_comm]

private theorem construct {s d a h : K} (step : h≠0) (i j k l : Label)
    (ei : a=position s d i) (ej : a+h=position s d j)
    (ek : a+2*h=position s d k) (el : a+3*h=position s d l) : Four s d := by
  exact ⟨a,h,step,ei ▸ position_occupied s d i,ej ▸ position_occupied s d j,
    ek ▸ position_occupied s d k,el ▸ position_occupied s d l⟩

private theorem sufficient {s d : K} (two : (2:K)≠0) (hs : s≠0) (hd : d≠0)
    (p : PositiveRatio s d) : Four s d := by
  cases p with
  | one e =>
    apply construct (a:=0) hs (0,0) (1,0) (2,0) (2,1) <;> norm_num [position]
    linear_combination -e
  | two e =>
    apply construct (a:=0) hs (0,0) (1,0) (2,0) (1,1) <;> norm_num [position]
    linear_combination -e
  | three e =>
    apply construct (a:=0) hs (0,0) (1,0) (2,0) (0,1) <;> norm_num [position]
    linear_combination -e
  | four e => apply construct (a:=0) (mul_ne_zero two hs) (0,0) (2,0) (0,1) (2,1) <;>
      norm_num [position] <;> first | ring1 | linear_combination -e
  | half e => apply construct (a:=0) hd (0,0) (0,1) (1,0) (1,1) <;> norm_num [position] <;> linear_combination e
  | threeHalves e =>
    have step : d-s≠0 := by intro eq; apply hs; linear_combination 2*eq-e
    apply construct (a:=s) step (1,0) (0,1) (2,0) (1,1) <;> norm_num [position] <;>
      first | ring1 | linear_combination e

private theorem shift_site {s d x : K} (hx : Occupied s (-d) x) : Occupied s d (x+d) := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Occupied,add_comm,add_left_comm]

private theorem swap {s d : K} (h : Four s (-d)) : Four s d := by
  obtain ⟨a,k,pos,h0,h1,h2,h3⟩ := h
  refine ⟨a+d,k,pos,shift_site h0,?_,?_,?_⟩
  · simpa only [add_right_comm a d k] using shift_site h1
  · simpa only [add_right_comm a d (2*k)] using shift_site h2
  · simpa only [add_right_comm a d (3*k)] using shift_site h3

theorem four_iff {s d : K} (two : (2:K)≠0) (three : (3:K)≠0) (hs : s≠0) (hd : d≠0) :
    Four s d ↔ Resonant s d := by
  refine ⟨necessary two three hd,?_⟩
  rintro (positive | negative)
  · exact sufficient two hs hd positive
  · exact swap (sufficient two hs (neg_ne_zero.mpr hd) negative)

#print axioms four_iff
end ParallelTriples.TwoRowsField
