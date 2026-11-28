import Ciclico101
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Two disjoint arithmetic windows in the cyclic group of order 101

Conditional only on the interval bound r₄(140) ≤ 57, no cyclically
four-term-progression-free subset of ℤ/101ℤ has 40 or more points.
The proof uses both the first and the mixed second moment of two windows.
-/
namespace Erdos142Cyclic101
open Erdos142Prime Erdos142Periodic
open scoped BigOperators
set_option maxRecDepth 12000

private def mark (D : Finset ℤ) (x : ℤ) : ℕ := if x%101 ∈ D then 1 else 0

private theorem mark_mod (D : Finset ℤ) (x c : ℤ) :
    mark D (x%101+c) = mark D (x+c) := by
  simp [mark,Int.add_emod]

private theorem marked_sum {D : Finset ℤ} (sub : D ⊆ residues) :
    (∑ a ∈ residues, mark D a) = D.card := by
  simp only [mark,← Finset.card_filter]
  congr 1
  ext a
  constructor
  · intro h
    obtain ⟨hr,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hr
    rwa [Int.emod_eq_of_lt lo hi] at hm
  · intro h
    have hr := sub h
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hr
    exact Finset.mem_filter.mpr ⟨hr,by rwa [Int.emod_eq_of_lt lo hi]⟩

/-- An affine permutation preserves the sum of an arbitrary function on the residues. -/
private theorem affine_sum (f : ℤ → ℕ) (c e : ℤ) (nz : ¬(101:ℤ) ∣ e) :
    (∑ x ∈ residues, f ((c+x*e)%101)) = ∑ y ∈ residues, f y := by
  let g (x : ℤ) := (c+x*e)%101
  have inj : Set.InjOn g (Set.Ico 0 101) := by
    intro x hx y hy eq
    have div := Int.modEq_iff_dvd.mp (show Int.ModEq 101 (c+x*e) (c+y*e) from eq)
    rw [show c+y*e-(c+x*e)=(y-x)*e by ring] at div
    obtain ⟨xl,xu⟩ := hx
    obtain ⟨yl,yu⟩ := hy
    have := small_dvd (by decide : (0:ℤ)<101) (by omega : -101<y-x) (by omega : y-x<101)
      ((prime101.dvd_or_dvd div).resolve_right nz)
    omega
  have into : Set.MapsTo g (Set.Ico 0 101) (Set.Ico 0 101) :=
    fun x _ => ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  apply Finset.sum_bij (fun x _ => g x)
  · intro x hx
    exact Finset.mem_Ico.mpr (into (Finset.mem_Ico.mp hx))
  · intro x hx y hy eq
    exact inj (Finset.mem_Ico.mp hx) (Finset.mem_Ico.mp hy) eq
  · intro y hy
    obtain ⟨x,hx,eq⟩ := onto_interval into inj (Finset.mem_Ico.mp hy)
    exact ⟨x,Finset.mem_Ico.mpr hx,eq⟩
  · intros
    rfl

private theorem full_cycle {D : Finset ℤ} (sub : D ⊆ residues)
    (a : ℤ) {d : ℤ} (hd : d∈slopes) :
    (∑ j ∈ Finset.range 101, mark D (a+(j:ℤ)*d)) = D.card := by
  have ⟨lo,hi⟩ := slope_range hd
  have nz : ¬(101:ℤ) ∣ d := fun h => (not_le.mpr hi) (Int.le_of_dvd lo h)
  calc
    _ = ∑ x ∈ residues, mark D (a+x*d) := by
      apply Finset.sum_bij (s:=Finset.range 101) (t:=residues)
        (f:=fun j : ℕ => mark D (a+(j:ℤ)*d)) (g:=fun x : ℤ => mark D (a+x*d))
        (fun (j : ℕ) _ => (j:ℤ))
      · intro j hj
        have := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · intros
        omega
      · intro x hx
        obtain ⟨xl,xu⟩ := Finset.mem_Ico.mp hx
        exact ⟨x.toNat,Finset.mem_range.mpr (by omega),by omega⟩
      · intros
        rfl
    _ = ∑ x ∈ residues, mark D ((a+x*d)%101) := by simp [mark]
    _ = _ := (affine_sum _ a d nz).trans (marked_sum sub)

private def occ (D : Finset ℤ) (w u : ℕ) (t : ℤ × ℤ) : ℕ :=
  ∑ j ∈ Finset.range w, mark D (t.2+((u+j:ℕ):ℤ)*t.1)

private theorem occ_bound {D : Finset ℤ} (sub : D ⊆ residues)
    (cyc : CyclicFree 4 101 (D : Set ℤ)) (table : Set.IsAPOfLengthFree.maxCard 4 140 ≤ 57)
    (size : D.card=40) (u : ℕ) (d a : ℤ) (hd : d∈slopes) : occ D 39 u (d,a)≤17 := by
  let b := a+(u:ℤ)*d
  have bound := le_trans (window_bound cyc hd b (m:=140) (by decide)) table
  have shift (j : ℕ) : mark D (b+((101+j:ℕ):ℤ)*d) = mark D (a+((u+j:ℕ):ℤ)*d) := by
    dsimp [b]
    rw [show a+(u:ℤ)*d+(101+(j:ℤ))*d = (a+((u:ℤ)+j)*d)+d*101 by ring]
    simp [mark]
  change (Finset.filter _ (Finset.range (101+39))).card ≤ 57 at bound
  rw [Finset.card_filter] at bound
  change (∑ j ∈ Finset.range (101+39), mark D (b+(j:ℤ)*d)) ≤ 57 at bound
  rw [Finset.sum_range_add,full_cycle sub b hd,size] at bound
  simp only [shift] at bound
  change (∑ j ∈ Finset.range 39, mark D (a+((u+j:ℕ):ℤ)*d)) ≤ 17
  omega

private def transforms := slopes ×ˢ residues

private def atIndex (D : Finset ℤ) (i : ℕ) (t : ℤ × ℤ) := mark D (t.2+(i:ℤ)*t.1)

private theorem marginal {D : Finset ℤ} (sub : D ⊆ residues) (i : ℕ) :
    (∑ t ∈ transforms, atIndex D i t) = 100*D.card := by
  rw [transforms,Finset.sum_product]
  have each (d : ℤ) : (∑ a ∈ residues, atIndex D i (d,a))=D.card := by
    have reindex := affine_sum (mark D) ((i:ℤ)*d) 1 (by decide)
    simpa only [atIndex,mark,mul_one,Int.emod_emod,add_comm] using reindex.trans (marked_sum sub)
  simp [each,show slopes.card=100 by decide]

private theorem pair_count {D : Finset ℤ} (sub : D ⊆ residues)
    (i j : ℕ) (ij : i<j) (gap : j-i<101) :
    (∑ t ∈ transforms, atIndex D i t * atIndex D j t) = D.card*(D.card-1) := by
  let k := j-i
  have cast : (k:ℤ)=(j:ℤ)-(i:ℤ) := by dsimp [k]; omega
  have nz : (k:ℤ)%101≠0 := by dsimp [k]; omega
  have shift (d : ℤ) :
      (∑ a ∈ residues, atIndex D i (d,a)*atIndex D j (d,a)) =
      ∑ a ∈ residues, mark D a * mark D (a+(k:ℤ)*d) := by
    have perm := affine_sum (fun x => mark D x*mark D (x+(k:ℤ)*d)) ((i:ℤ)*d) 1 (by decide)
    rw [← perm]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_one,mark_mod,atIndex]
    have e₁ : mark D (a+(i:ℤ)*d) = mark D (((i:ℤ)*d+a)%101) := by
      simp [mark,add_comm]
    have e₂ : a+(j:ℤ)*d=(i:ℤ)*d+a+(k:ℤ)*d := by rw [cast]; ring
    rw [e₁,e₂]
  rw [transforms,Finset.sum_product]
  simp only [shift]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ residues, mark D a*(D.card-1) := by
      apply Finset.sum_congr rfl
      intro a hr
      rw [← Finset.mul_sum]
      by_cases ha : a∈D
      · have count : (∑ d ∈ slopes, mark D (a+(k:ℤ)*d)) = D.card-1 := by
          simp only [mark,← Finset.card_filter]
          simpa only [if_neg nz] using slope_count sub ha k
        rw [count]
      · obtain ⟨al,au⟩ := Finset.mem_Ico.mp hr
        have zero : mark D a=0 := by simp [mark,Int.emod_eq_of_lt al au,ha]
        simp [zero]
    _ = _ := by rw [← Finset.sum_mul,marked_sum sub]

private theorem first_moment {D : Finset ℤ} (sub : D ⊆ residues) (w u : ℕ) :
    (∑ t ∈ transforms, occ D w u t) = w*(100*D.card) := by
  change (∑ t ∈ transforms, ∑ j ∈ Finset.range w, atIndex D (u+j) t) = _
  rw [Finset.sum_comm]
  simp [marginal sub]

private theorem mixed_moment {D : Finset ℤ} (sub : D ⊆ residues) (w : ℕ) (width : 2*w≤101) :
    (∑ t ∈ transforms, occ D w 0 t * occ D w w t) = w*(w*(D.card*(D.card-1))) := by
  have expand (t : ℤ × ℤ) : occ D w 0 t * occ D w w t =
      ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, atIndex D i t * atIndex D (w+j) t := by
    change (∑ i ∈ Finset.range w, atIndex D (0+i) t)*(∑ j ∈ Finset.range w, atIndex D (w+j) t) = _
    simp only [Nat.zero_add]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [expand]
  rw [Finset.sum_comm]
  have row (i : ℕ) (hi : i∈Finset.range w) :
      (∑ t ∈ transforms, ∑ j ∈ Finset.range w, atIndex D i t * atIndex D (w+j) t) =
      w*(D.card*(D.card-1)) := by
    rw [Finset.sum_comm]
    have e (j : ℕ) (hj : j∈Finset.range w) :
        (∑ t ∈ transforms, atIndex D i t*atIndex D (w+j) t) = D.card*(D.card-1) := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      exact pair_count sub i (w+j) (by omega) (by omega)
    rw [Finset.sum_congr rfl e]
    simp
  rw [Finset.sum_congr rfl row]
  simp

private theorem moment_bound {D : Finset ℤ} (sub : D ⊆ residues) (w b : ℕ) (width : 2*w≤101)
    (cap : ∀ u d a, d ∈ slopes → occ D w u (d,a) ≤ b) :
    b*(w*(100*D.card)) + b*(w*(100*D.card)) ≤ 10100*(b*b) + w*(w*(D.card*(D.card-1))) := by
  have pointwise (t : ℤ × ℤ) (ht : t ∈ transforms) :
      b*occ D w 0 t + b*occ D w w t ≤ b*b + occ D w 0 t * occ D w w t := by
    obtain ⟨d,a⟩ := t
    have hd := (Finset.mem_product.mp ht).1
    have hx := cap 0 d a hd
    have hy := cap w d a hd
    zify at hx hy ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have tot := Finset.sum_le_sum pointwise
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,first_moment sub,mixed_moment sub w width,
    Finset.sum_const,show transforms.card=10100 by
      rw [transforms,Finset.card_product,show slopes.card=100 by decide,show residues.card=101 by decide],
    nsmul_eq_mul,Nat.cast_ofNat] at tot
  nlinarith only [tot]

/-- Any verified w-site interval bound gives a mixed second moment bound at period 101. -/
theorem two_window_inequality {D : Finset ℤ} (sub : D ⊆ residues)
    (cyc : CyclicFree 4 101 (D : Set ℤ)) (w b : ℕ) (width : 2*w≤101)
    (bound : Set.IsAPOfLengthFree.maxCard 4 w ≤ b) :
    b*(w*(100*D.card)) + b*(w*(100*D.card)) ≤ 10100*(b*b) + w*(w*(D.card*(D.card-1))) := by
  apply moment_bound sub w b width
  intro u d a hd
  have win := (window_bound cyc hd (a+(u:ℤ)*d) (m:=w) (by omega)).trans bound
  rw [window,Finset.card_filter] at win
  have eq (j : ℕ) : a+(u:ℤ)*d+(j:ℤ)*d = a+((u+j:ℕ):ℤ)*d := by push_cast; ring
  simpa only [occ,mark,eq] using win

/-- The first and mixed second moments rule out 40 using the tabulated interval bound. -/
theorem upper_39_of_interval {D : Finset ℤ} (sub : D ⊆ residues)
    (cyc : CyclicFree 4 101 (D : Set ℤ)) (table : Set.IsAPOfLengthFree.maxCard 4 140 ≤ 57) :
    D.card ≤ 39 := by
  by_contra! large
  have prev := upper_40_of_interval sub cyc table
  have size : D.card=40 := by omega
  have bound := moment_bound sub 39 17 (by decide) (occ_bound sub cyc table size)
  rw [size] at bound
  norm_num at bound

#print axioms two_window_inequality
#print axioms upper_39_of_interval
end Erdos142Cyclic101
