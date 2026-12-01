import TwoRowsNormalized

namespace ParallelRows
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem scale_row {k s b x q : ℕ} (hq : 0 < q) :
    Row k (q*s) (q*b) (q*x) ↔ Row k s b x := by
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨j,hj,Nat.eq_of_mul_eq_mul_left hq ?_⟩
    calc q*x = q*b+j*(q*s) := h
      _ = q*(b+j*s) := by ring
  · rintro ⟨j,hj,eq⟩
    exact ⟨j,hj,by rw [eq]; ring⟩

private theorem scale_pair {k s d x q : ℕ} (hq : 0 < q) :
    Pair k (q*s) (q*d) (q*x) ↔ Pair k s d x := by
  have zero := scale_row (k:=k) (s:=s) (b:=0) (x:=x) hq
  simpa only [Pair,mul_zero] using or_congr zero (scale_row (k:=k) (s:=s) (b:=d) (x:=x) hq)

private theorem scaled_divides {k s d q x : ℕ} (h : Pair k (q*s) (q*d) x) : q ∣ x := by
  rcases h with ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩
  · exact ⟨j*s,by rw [eq]; ring⟩
  · exact ⟨d+j*s,by rw [eq]; ring⟩

theorem scale_run {k s d q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    Run k (q*s) (q*d) ↔ Run k s d := by
  constructor
  · rintro ⟨a,t,ht,all⟩
    have da : q ∣ a := scaled_divides (by simpa using all 0 (by omega))
    have dat : q ∣ a+t := scaled_divides (by simpa using all 1 (by omega))
    obtain ⟨u,hu⟩ := (Nat.dvd_add_iff_right da).mpr dat
    obtain ⟨b,hb⟩ := da
    refine ⟨b,u,by by_contra! h; simp [show u=0 by omega,hu] at ht,?_⟩
    intro i hi
    apply (scale_pair hq).mp
    convert all i hi using 1
    rw [hb,hu]
    ring
  · rintro ⟨a,t,ht,all⟩
    refine ⟨q*a,q*t,Nat.mul_pos hq ht,?_⟩
    intro i hi
    convert (scale_pair hq).mpr (all i hi) using 1
    ring

private theorem not_one_row {k s b a t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (all : ∀ i < k, Row k s b (a+i*t)) : False := by
  have sub : ((range k).image (fun i => a+i*t)) ⊆ ((range (k-1)).image (fun j => b+j*s)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := all i (mem_range.mp hi)
    exact mem_image.mpr ⟨j,mem_range.mpr hj,eq.symm⟩
  have inj : Function.Injective (fun i : ℕ => a+i*t) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel h)
  have size := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj,card_range,card_range] at size
  omega

private theorem residue_row {k s b x : ℕ} (h : Row k s b x) : (x : ZMod s) = (b : ZMod s) := by
  obtain ⟨j,hj,rfl⟩ := h
  simp

/-- An arithmetic progression visiting two residues alternates between them. -/
theorem divides_twice {k s d : ℕ} (hk : 3 ≤ k) (h : Run k s d) : s ∣ 2*d := by
  obtain ⟨a,t,ht,all⟩ := h
  by_cases zero : (d : ZMod s)=0
  · exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff d s).mp zero) 2
  have moving : (t : ZMod s) ≠ 0 := by
    intro fixed
    have same (i : ℕ) : ((a+i*t : ℕ) : ZMod s)=(a : ZMod s) := by simp [fixed]
    by_cases atZero : (a : ZMod s)=0
    · apply not_one_row (b:=0) (s:=s) (a:=a) (by omega : 0 < k) ht
      intro i hi
      rcases all i hi with left | right
      · exact left
      · exact (zero ((residue_row right).symm.trans ((same i).trans atZero))).elim
    · apply not_one_row (b:=d) (s:=s) (a:=a) (by omega : 0 < k) ht
      intro i hi
      rcases all i hi with left | right
      · exact (atZero (by simpa using (same i).symm.trans (residue_row left))).elim
      · exact right
  have values (i : ℕ) (hi : i < k) :
      (a : ZMod s)+i*(t : ZMod s)=0 ∨ (a : ZMod s)+i*(t : ZMod s)=d := by
    rcases all i hi with first | second
    · left; simpa using residue_row first
    · right; simpa using residue_row second
  have v0 := values 0 (by omega)
  have v1 := values 1 (by omega)
  have v2 := values 2 (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero] at v0
  simp only [Nat.cast_one,one_mul] at v1
  simp only [Nat.cast_ofNat] at v2
  apply (ZMod.natCast_eq_zero_iff (2*d) s).mp
  push_cast
  rcases v0 with h0 | h0 <;> rcases v1 with h1 | h1 <;> rcases v2 with h2 | h2
  · exfalso; apply moving; linear_combination h1 - h0
  · exfalso; apply moving; linear_combination h1 - h0
  · linear_combination h2 - 2*h1 + h0
  · exfalso; apply moving; linear_combination h2 - h1
  · exfalso; apply moving; linear_combination h2 - h1
  · linear_combination 2*h1 - h0 - h2
  · exfalso; apply moving; linear_combination h1 - h0
  · exfalso; apply moving; linear_combination h1 - h0

#print axioms scale_run
#print axioms divides_twice
end ParallelRows
