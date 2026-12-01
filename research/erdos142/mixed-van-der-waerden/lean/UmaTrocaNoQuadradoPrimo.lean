import LacunaExplicitaParaPrimos

/-! A two-for-one boundary exchange in the classical greedy square for prime lengths. -/
namespace Erdos142PrimeSquare
open Finset Erdos142Seven Erdos142PrimeDigits Erdos142PrefixCompactness
set_option maxHeartbeats 1800000

def multiples (p : ℕ) := (Icc 1 (p-1)).image (fun j : ℕ => j*p)
def distances (p : ℕ) := insert (p+1) (Icc 2 (p-1))
def topHoles (p : ℕ) := (distances p).image (fun e => p*p-e)
def competitor (p : ℕ) := Icc 1 (p*p) \ (multiples p ∪ topHoles p)

private theorem cross {p a d : ℕ} (prime : p.Prime) (nd : ¬p∣d) :
    ∃ i<p,p∣a+i*d := by
  let : Fact p.Prime := ⟨prime⟩
  have dn : (d:ZMod p)≠0 := fun eq => nd ((ZMod.natCast_eq_zero_iff d p).mp eq)
  let x : ZMod p := -(a:ZMod p)/(d:ZMod p)
  have ex : (a:ZMod p)+x*d=0 := by dsimp [x]; field_simp; ring
  refine ⟨x.val,x.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rwa [ZMod.natCast_zmod_val]

private theorem hits {p a d : ℕ} (prime : p.Prime) (hp : 3≤p) (lo : 1≤a) (hd : 0<d)
    (hi : a+(p-1)*d≤p*p) : ∃ i<p,a+i*d∈multiples p ∪ topHoles p := by
  have product : (p-1)*p+p=p*p := by
    simpa [Nat.add_mul] using congrArg (·*p) (Nat.sub_add_cancel (show 1≤p by omega))
  have dmax : d≤p+1 := by
    by_contra! huge
    have m := Nat.mul_le_mul_left (p-1) (show p+2≤d by omega)
    rw [Nat.mul_add] at m
    omega
  have low {j : ℕ} (j1 : 1≤j) (j2 : j<p) : j*p∈multiples p ∪ topHoles p :=
    mem_union_left _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,rfl⟩)
  have top {e : ℕ} (he : e=p+1 ∨ 2≤e ∧ e<p) : p*p-e∈multiples p ∪ topHoles p := by
    apply mem_union_right
    refine mem_image.mpr ⟨e,mem_insert.mpr ?_,rfl⟩
    exact he.imp_right (fun h => mem_Icc.mpr ⟨h.1,by omega⟩)
  by_cases step : p∣d
  · obtain ⟨j,eq⟩ := step
    have j1 : j=1 := by
      by_contra! ne
      by_cases zero : j=0
      · simp [zero] at eq; omega
      · have m := Nat.mul_le_mul_left p (show 2≤j by omega)
        omega
    have dp : d=p := by simp [eq,j1]
    clear eq
    subst d
    by_cases last : a=p
    · refine ⟨0,by omega,?_⟩
      simpa [last] using (low (j:=1) (by omega) (by omega))
    · by_cases near : a=p-1
      · have prev : (p-2)*p+p=(p-1)*p := by
          simpa [Nat.add_mul] using congrArg (·*p) (show p-2+1=p-1 by omega)
        refine ⟨p-2,by omega,?_⟩
        rw [show a+(p-2)*p=p*p-(p+1) by omega]
        exact top (Or.inl rfl)
      · refine ⟨p-1,by omega,?_⟩
        rw [show a+(p-1)*p=p*p-(p-a) by omega]
        exact top (Or.inr ⟨by omega,by omega⟩)
  · obtain ⟨i,ip,dvd⟩ := cross (a:=a) prime step
    obtain ⟨j,ej⟩ := dvd
    have limit := Nat.mul_le_mul_right d (show i≤p-1 by omega)
    by_cases endpoint : a+i*d=p*p
    · have final : i=p-1 := by
        by_contra! bad
        have before := Nat.mul_lt_mul_of_pos_right (show i<p-1 by omega) hd
        omega
      rw [final] at endpoint
      by_cases one : d=1
      · subst d
        refine ⟨p-3,by omega,?_⟩
        rw [show a+(p-3)*1=p*p-2 by omega]
        exact top (Or.inr ⟨by omega,by omega⟩)
      · have prev : (p-2)*d+d=(p-1)*d := by
          simpa [Nat.add_mul] using congrArg (·*d) (show p-2+1=p-1 by omega)
        have ne : d≠p := fun eq => step (eq ▸ dvd_refl p)
        refine ⟨p-2,by omega,?_⟩
        rw [show a+(p-2)*d=p*p-d by omega]
        exact top (by omega)
    · have j1 : 1≤j := by
        by_contra! h
        have zero : j=0 := by omega
        simp [zero] at ej
        omega
      have j2 : j<p := by
        by_contra! lt
        have too := Nat.mul_le_mul_left p lt
        omega
      exact ⟨i,ip,by rw [ej,Nat.mul_comm p j]; exact low j1 j2⟩

theorem square_free {p : ℕ} (prime : p.Prime) (hp : 3≤p) :
    ((competitor p:Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  apply (free_iff prime.one_lt _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_sdiff.mp (run (p-1) (by omega))).1).2
  obtain ⟨i,ip,hit⟩ := hits prime hp lo hd hi
  exact (mem_sdiff.mp (run i ip)).2 hit

theorem beats_cube {p : ℕ} (prime : p.Prime) (hp : 3≤p) : (p-1)^2<r p (p^2) := by
  have m : (multiples p).card≤p-1 := by simpa [multiples] using (card_image_le (s:=Icc 1 (p-1)) (f:=fun j : ℕ => j*p))
  have interval : (Icc 2 (p-1) : Finset ℕ).card=p-2 := by simp; omega
  have cost := card_insert_le (p+1) (Icc 2 (p-1))
  change (distances p).card≤_ at cost
  have t : (topHoles p).card≤(distances p).card := card_image_le
  have total := card_union_le (multiples p) (topHoles p)
  have keep := le_card_sdiff (multiples p ∪ topHoles p) (Icc 1 (p*p))
  change _ ≤ (competitor p).card at keep
  have avail : (Icc 1 (p*p):Finset ℕ).card=p*p := by simp
  have best := ProgressionProduct.card_le_maxCard (S:=competitor p) sdiff_subset (square_free prime hp)
  change (competitor p).card≤r p (p*p) at best
  have equality : (p-1)^2+1+2*(p-1)=p*p := calc
    _ = (p-1+1)*(p-1+1) := by ring
    _ = p*p := by rw [Nat.sub_add_cancel (show 1≤p by omega)]
  rw [pow_two p]
  omega

theorem square_obstruction {p : ℕ} (prime : p.Prime) (hp : 3≤p) :
    (∀ A : Set ℕ,A.IsAPOfLengthFree p → ∃ n≤p^2,Erdos142TernaryAssembly.count A n<r p n) ∧
      1+1/(p:ℝ)^2≤bestFactor p :=
  ⟨fun _ free => prefix_shortfall prime (beats_cube prime hp) free,gap_at_power prime hp (beats_cube prime hp)⟩

#print axioms beats_cube
#print axioms square_obstruction
end Erdos142PrimeSquare
