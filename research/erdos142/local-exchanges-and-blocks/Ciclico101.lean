import LinhasPorPeriodo
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Four-term-progression-free sets in the cyclic group of order 101

Every 140-position arithmetic window contains at most r₄(140) marks.
Starting the windows at a marked residue and summing over all 100 slopes
weights that residue twice per slope. This gives the upper bound 40
when one uses the tabulated interval value r₄(140)=57.
-/
namespace Erdos142Cyclic101
open Erdos142Prime Erdos142Periodic Erdos142Transfer
open scoped BigOperators
set_option maxRecDepth 12000

def residues : Finset ℤ := Finset.Ico 0 101
def slopes := residues.erase 0
def window (D : Finset ℤ) (a d : ℤ) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun j => (a+(j:ℤ)*d)%101∈D)

theorem prime101 : Prime (101:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
theorem slope_range {d : ℤ} (hd : d∈slopes) : 0<d ∧ d<101 := by
  rcases Finset.mem_erase.mp hd with ⟨nz,h⟩
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
  omega

theorem window_bound {D : Finset ℤ} (cyc : CyclicFree 4 101 (D : Set ℤ))
    {d : ℤ} (hd : d∈slopes) (a : ℤ) {m : ℕ} (cap : m≤303) :
    (window D a d m).card ≤ Set.IsAPOfLengthFree.maxCard 4 m := by
  let S := (window D a d m).image Nat.succ
  have sub : S ⊆ Finset.Icc 1 m := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have free : (S : Set ℕ).IsAPOfLengthFree 4 := by
    apply (lift_free_iff (k:=4) (by decide) _).1
    rintro ⟨b,e,he,run⟩
    have place (j : ℤ) (jl : 0≤j) (ju : j<4) :
        1≤b+j*e ∧ b+j*e≤(m:ℤ) ∧ (a+(b+j*e-1)*d)%101∈D := by
      obtain ⟨x,hx,eq⟩ := run j jl ju
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hv,good⟩ := Finset.mem_filter.mp hv
      have vt := Finset.mem_range.mp hv
      change ((v+1:ℕ):ℤ)=b+j*e at eq
      push_cast at eq
      have ve : b+j*e-1=(v:ℤ) := by omega
      exact ⟨by omega,by omega,ve.symm ▸ good⟩
    have lo := (place 0 (by decide) (by decide)).1
    have hi := (place 3 (by decide) (by decide)).2.1
    have et : e<101 := by omega
    obtain ⟨dp,du⟩ := slope_range hd
    have nd (v : ℤ) (lv : 0<v) (uv : v<101) : ¬(101:ℤ) ∣ v := by
      intro div
      have := Int.le_of_dvd lv div
      omega
    have nz : (e*d)%101≠0 := by
      intro zero
      rcases prime101.dvd_or_dvd (Int.dvd_of_emod_eq_zero zero) with x | x
      · exact nd _ he et x
      · exact nd _ dp du x
    let start := a+(b-1)*d
    apply cyc
    refine ⟨start%101,(e*d)%101,Int.emod_nonneg _ (by decide),
      Int.emod_lt_of_pos _ (by decide),lt_of_le_of_ne (Int.emod_nonneg _ (by decide)) (Ne.symm nz),
      Int.emod_lt_of_pos _ (by decide),?_⟩
    intro j jl ju
    have mem := (place j jl ju).2.2
    rw [show a+(b+j*e-1)*d=start+j*(e*d) by dsimp [start];ring] at mem
    simpa [Int.add_emod,Int.mul_emod] using mem
  apply le_csSup (s:={Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 m)
      (_ : (S : Set ℕ).IsAPOfLengthFree 4)})
  · refine ⟨(Finset.Icc 1 m).card,?_⟩
    rintro x ⟨A,h,_,rfl⟩
    exact Finset.card_le_card h
  · exact ⟨S,sub,free,Finset.card_image_of_injective _ Nat.succ_injective⟩

private theorem sum_bound (U : Finset ℤ) (f : ℤ → ℕ) (B : ℕ)
    (bound : ∀ d∈U, f d≤B) : (∑ d ∈ U, f d) ≤ U.card*B := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul]
    have prev := ih (fun d hd => bound d (Finset.mem_insert_of_mem hd))
    have next := bound a (Finset.mem_insert_self _ _)
    omega

theorem slope_count {D : Finset ℤ} (sub : D ⊆ residues) {a : ℤ} (ha : a∈D)
    (j : ℕ) : (slopes.filter (fun d => (a+(j:ℤ)*d)%101∈D)).card =
      if (j:ℤ)%101=0 then 100 else D.card-1 := by
  have ⟨al,au⟩ := Finset.mem_Ico.mp (sub ha)
  have ar := Int.emod_eq_of_lt al au
  by_cases zero : (j:ℤ)%101=0
  · have eq (d : ℤ) : (a+(j:ℤ)*d)%101=a := by
      rw [Int.add_emod,Int.mul_emod,zero,zero_mul,Int.zero_emod,add_zero,Int.emod_emod,ar]
    simp only [eq,ha,if_pos zero]
    decide
  · rw [if_neg zero]
    let f (d : ℤ) := (a+(j:ℤ)*d)%101
    have nz : ¬(101:ℤ) ∣ (j:ℤ) := by
      intro dvd
      exact zero (Int.emod_eq_zero_of_dvd dvd)
    have inj : Set.InjOn f (Set.Ico 0 101) := by
      intro d hd e he same
      have cong : Int.ModEq 101 (a+(j:ℤ)*d) (a+(j:ℤ)*e) := same
      have dvd := Int.modEq_iff_dvd.mp cong
      rw [show a+(j:ℤ)*e-(a+(j:ℤ)*d)=(e-d)*(j:ℤ) by ring] at dvd
      have ⟨dl,du⟩ := hd
      have ⟨el,eu⟩ := he
      have := small_dvd (by decide : (0:ℤ)<101) (by omega : -101<e-d) (by omega : e-d<101)
        ((prime101.dvd_or_dvd dvd).resolve_right nz)
      omega
    have into : Set.MapsTo f (Set.Ico 0 101) (Set.Ico 0 101) :=
      fun d _ => ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    let good := residues.filter (fun d => f d∈D)
    have image : good.image f = D := by
      ext x
      constructor
      · intro hx
        obtain ⟨d,member,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp member).2
      · intro hx
        obtain ⟨d,hd,eq⟩ := onto_interval into inj (Finset.mem_Ico.mp (sub hx))
        exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr hd,eq.symm ▸ hx⟩,eq⟩
    have card : good.card=D.card := by
      rw [← image,Finset.card_image_of_injOn]
      intro d hd e he
      exact inj (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1)
        (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1)
    have good0 : 0∈good := Finset.mem_filter.mpr ⟨by decide,by simpa [f,ar] using ha⟩
    rw [slopes,Finset.filter_erase,Finset.card_erase_of_mem good0,card]

/-- Sum the window bound over slopes starting at any marked residue. -/
theorem window_inequality {D : Finset ℤ} (sub : D ⊆ residues) (nonempty : D.Nonempty)
    (cyc : CyclicFree 4 101 (D : Set ℤ)) (m : ℕ) (cap : m≤303) :
    (∑ j ∈ Finset.range m, if (j:ℤ)%101=0 then 100 else D.card-1) ≤
      100*Set.IsAPOfLengthFree.maxCard 4 m := by
  obtain ⟨a,ha⟩ := nonempty
  calc
    _ = ∑ j ∈ Finset.range m, ∑ d ∈ slopes, if (a+(j:ℤ)*d)%101∈D then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter,slope_count sub ha]
    _ = ∑ d ∈ slopes, (window D a d m).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [window,Finset.card_filter]
    _ ≤ slopes.card * Set.IsAPOfLengthFree.maxCard 4 m :=
      sum_bound _ _ _ (fun d hd => window_bound cyc hd a cap)
    _ = _ := by rw [show slopes.card=100 by decide]

theorem upper_40_of_interval {D : Finset ℤ} (sub : D ⊆ residues)
    (cyc : CyclicFree 4 101 (D : Set ℤ)) (table : Set.IsAPOfLengthFree.maxCard 4 140 ≤ 57) :
    D.card ≤ 40 := by
  by_contra! large
  have bound := window_inequality sub (Finset.card_pos.mp (by omega)) cyc 140 (by decide)
  have formula (s : ℕ) :
      (∑ j ∈ Finset.range 140, if (j:ℤ)%101=0 then 100 else s) = 200+138*s := by
    have f (j : ℕ) : (if (j:ℤ)%101=0 then 100 else s) =
        (if (j:ℤ)%101=0 then 100 else 0) + (if (j:ℤ)%101=0 then 0 else s) := by split <;> simp_all
    simp_rw [f]
    rw [Finset.sum_add_distrib]
    have e (j : ℕ) : (if (j:ℤ)%101=0 then 0 else s) = (if (j:ℤ)%101≠0 then 1 else 0)*s := by
      by_cases j0 : (j:ℤ)%101=0 <;> simp [j0]
    simp_rw [e]
    rw [← Finset.sum_mul,show (∑ j ∈ Finset.range 140, if (j:ℤ)%101=0 then 100 else 0)=200 by decide,
      show (∑ j ∈ Finset.range 140, if (j:ℤ)%101≠0 then 1 else 0)=138 by decide]
  rw [formula] at bound
  omega

/-- A 31-residue example in a translate of the interval [0,78]. -/
private def mask : ℕ := 315321467836602410603729
def digits : Finset ℕ := (Finset.range 79).filter (fun j => mask.testBit j = true)

def signedDigits : Finset ℤ := digits.image (fun j : ℕ => (j:ℤ))

private theorem signed_eq : (signedDigits : Set ℤ) = Lift (digits : Set ℕ) := by
  ext x
  simp [signedDigits,Lift]

private def marked (x : ℤ) : Bool := mask.testBit (x%101).toNat
private def clear (a d : ℤ) : Bool :=
  !(marked a && marked (a+d) && marked (a+2*d) && marked (a+3*d))

private theorem clear_all : (List.range 101).all (fun a =>
    (List.range 100).all (fun i => clear (a:ℤ) ((i:ℤ)+1))) = true := by decide +kernel

theorem lower_31 : signedDigits.card=31 ∧ signedDigits ⊆ residues ∧
    CyclicFree 4 101 (signedDigits : Set ℤ) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,d,al,au,dl,du,run⟩
  have mark {x : ℤ} (hx : x%101∈signedDigits) : marked x = true := by
    obtain ⟨v,h,eq⟩ := Finset.mem_image.mp hx
    change mask.testBit (x%101).toNat = true
    change (v:ℤ)=x%101 at eq
    rw [← eq,Int.toNat_natCast]
    exact (Finset.mem_filter.mp h).2
  have row := List.all_eq_true.mp clear_all a.toNat (List.mem_range.mpr (by omega))
  have miss := List.all_eq_true.mp row (d-1).toNat (List.mem_range.mpr (by omega))
  change clear (a.toNat:ℤ) (((d-1).toNat:ℤ)+1) = true at miss
  rw [Int.toNat_of_nonneg al,Int.toNat_of_nonneg (by omega),sub_add_cancel] at miss
  have b0 : marked a=true := by simpa using mark (run 0 (by decide) (by decide))
  have b1 : marked (a+d)=true := by simpa using mark (run 1 (by decide) (by decide))
  have b2 := mark (run 2 (by decide) (by decide))
  have b3 := mark (run 3 (by decide) (by decide))
  simp [clear,b0,b1,b2,b3] at miss

theorem transfer_31 (n : ℕ) : 31 * Set.IsAPOfLengthFree.maxCard 4 n ≤
    Set.IsAPOfLengthFree.maxCard 4 ((n-1)*101+79) := by
  have room : digits ⊆ Finset.Icc 0 78 := by decide +kernel
  have cyc := lower_31.2.2
  rw [signed_eq] at cyc
  have plain := short_of_cyclic (by decide : (2:ℤ)≤4) (by decide : (0:ℤ)<101)
    (by decide : (2:ℤ)<4) cyc
  have claim := extremal_transfer (h:=2) (by decide : 2≤4) (by decide) (by decide)
    (by decide) (by decide : 78<101) digits room plain n
  simpa only [show digits.card=31 by decide +kernel, Nat.add_assoc] using claim

#print axioms upper_40_of_interval
#print axioms window_inequality
#print axioms lower_31
#print axioms transfer_31
end Erdos142Cyclic101
