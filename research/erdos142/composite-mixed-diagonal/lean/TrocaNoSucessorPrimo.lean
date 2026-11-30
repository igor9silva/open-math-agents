import GradeInicialPar

/-! A competitor at p²+p−1 for progressions of length p+1. -/
namespace Erdos142PrimeSuccessor
open Finset Erdos142Seven Erdos142EvenGrid
set_option maxHeartbeats 2300000

def horizon (p : ℕ) := p*p+(p-1)
def w (p : ℕ) := 1+(p-1)*p
def shiftedHoles (p : ℕ) := (Icc 2 (p-2)).image (fun e : ℕ => w p+e)
def holes (p : ℕ) := insert (2+(p-2)*p) (markers p (p-2) ∪ shiftedHoles p)
def kept (p : ℕ) := Icc 1 (horizon p) \ holes p

private theorem hits {p a d : ℕ} (prime : p.Prime) (hp : 5≤p) (lo : 1≤a) (hd : 0 < d)
    (hi : a+p*d≤horizon p) : ∃ i≤p,a+i*d∈holes p := by
  have horizonEq : horizon p=p*p+(p-1) := rfl
  have back : 1+(p-1)*p=w p := rfl
  have product := congrArg (·*p) (show p-1+1=p by omega)
  have subprod := congrArg (·*p) (show p-2+1=p-1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at product subprod
  have edge : w p+p=1+p*p := by omega
  have extra : (2+(p-2)*p)+(p-1)=w p := by omega
  have low {j : ℕ} (j1 : 1≤j) (jq : j≤p-2) : 1+j*p∈holes p :=
    mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨j1,jq⟩,rfl⟩))
  have left : 2+(p-2)*p∈holes p := mem_insert_self _ _
  have top {e : ℕ} (e1 : 2≤e) (e2 : e≤p-2) : w p+e∈holes p :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨e,mem_Icc.mpr ⟨e1,e2⟩,rfl⟩))
  have dmax : d≤p := by
    by_contra! bad
    have surplus :=  Nat.mul_le_mul_left p (show p+1≤d by omega)
    rw [Nat.mul_succ] at surplus
    omega
  by_cases equal : d=p
  · subst d
    by_cases first : a=1
    · exact ⟨1,by omega,by simpa only [first] using (low (j:=1) (by omega) (by omega))⟩
    · by_cases second : a=2
      · exact ⟨p-2,by omega,by simpa only [second] using left⟩
      · refine ⟨p-1,by omega,?_⟩
        rw [show a+(p-1)*p=w p+(a-1) by omega]
        exact top (by omega) (by omega)
  · have small : d < p := by omega
    obtain ⟨i,ip,j,eq⟩ := cross_one (by omega : 0 < p) lo (Nat.coprime_of_lt_prime (by omega) small prime).symm
    have extent := Nat.mul_le_mul_right d ip.le
    have jp : j≤p := by
      by_contra! bad
      have surplus :=  Nat.mul_le_mul_right p (show p+1≤j by omega)
      rw [Nat.succ_mul] at surplus
      omega
    by_cases zero : j=0
    · have start : a=1 := by simp [zero] at eq; omega
      by_cases last : d=p-1
      · refine ⟨p-1,by omega,?_⟩
        have calcPrev := congrArg (·*d) (show p-1+1=p by omega)
        simp only [Nat.add_mul,Nat.one_mul] at calcPrev
        have endEq : p*d=(p-1)*p := by rw [last,Nat.mul_comm p]
        rwa [show a+(p-1)*d=2+(p-2)*p by omega]
      · refine ⟨p,le_rfl,?_⟩
        rw [start,Nat.mul_comm p d]; exact low hd (by omega)
    · by_cases early : j≤p-2
      · exact ⟨i,ip.le,by rw [eq]; exact low (by omega) early⟩
      · by_cases atW : j=p-1
        · have here : a+i*d=w p := by rw [eq,atW,back]
          by_cases one : d=1
          · subst d
            by_cases room : i+2≤p
            · exact ⟨i+2,room,by rw [show a+(i+2)*1=w p+2 by omega]; exact top (by decide) (by omega)⟩
            · have last : i=p-1 := by omega
              exact ⟨0,by omega,by rw [show a+0*1=2+(p-2)*p by omega]; exact left⟩
          · by_cases near : d=p-1
            · have nonzero : 0 < i := by
                by_contra! z
                have iz : i=0 := by omega
                have start : a=w p := by simpa [iz] using here
                have three := Nat.mul_le_mul_left p (show 3≤d by omega)
                omega
              have prev := congrArg (·*d) (show i-1+1=i by omega)
              simp only [Nat.add_mul,Nat.one_mul] at prev
              exact ⟨i-1,by omega,by rw [show a+(i-1)*d=2+(p-2)*p by omega]; exact left⟩
            · refine ⟨i+1,by omega,?_⟩
              rw [Nat.succ_mul,show a+(i*d+d)=w p+d by omega]
              exact top (by omega) (by omega)
        · have endJ : j=p := by omega
          have here : a+i*d=1+p*p := by rw [eq,endJ]
          have successor := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ip)
          rw [Nat.succ_mul] at successor
          have within : d≤p-2 := by omega
          by_cases one : d=1
          · subst d
            exact ⟨i-2,by omega,by rw [show a+(i-2)*1=w p+(p-2) by omega]; exact top (by omega) le_rfl⟩
          · have nonzero : 0 < i := by
              by_contra! z
              have iz : i=0 := by omega
              have start : a=1+p*p := by simpa [iz] using here
              have lower := Nat.mul_le_mul_left p hd
              omega
            have prev := congrArg (·*d) (show i-1+1=i by omega)
            simp only [Nat.add_mul,Nat.one_mul] at prev
            refine ⟨i-1,by omega,?_⟩
            rw [show a+(i-1)*d=w p+(p-d) by omega]
            exact top (by omega) (by omega)

theorem free {p : ℕ} (prime : p.Prime) (hp : 5≤p) : ((kept p:Finset ℕ):Set ℕ).IsAPOfLengthFree (p+1:ℕ) := by
  apply (free_iff (show 1 < p+1 by omega) _).mpr
  intro a d hd run
  have lo := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at lo
  have hi := (mem_Icc.mp (mem_sdiff.mp (run p (by omega))).1).2
  obtain ⟨i,ip,hit⟩ := hits prime hp lo hd hi
  exact (mem_sdiff.mp (run i (by omega))).2 hit

theorem competitor_bound {p : ℕ} (prime : p.Prime) (hp : 5≤p) :
    horizon p ≤ r (p+1) (horizon p)+(2*p-4) := by
  have m : (markers p (p-2)).card ≤ p-2 := by simpa [markers] using (card_image_le (s:=Icc 1 (p-2)) (f:=fun j : ℕ => 1+j*p))
  have s : (shiftedHoles p).card ≤ p-3 := by
    have h := card_image_le (s:=Icc 2 (p-2)) (f:=fun e : ℕ => w p+e)
    change (shiftedHoles p).card≤_ at h
    simp only [Nat.card_Icc] at h
    omega
  have u := card_union_le (markers p (p-2)) (shiftedHoles p)
  have ins := card_insert_le (2+(p-2)*p) (markers p (p-2) ∪ shiftedHoles p)
  change (holes p).card≤_ at ins
  have diff := le_card_sdiff (holes p) (Icc 1 (horizon p))
  change _ ≤ (kept p).card at diff
  have size : (Icc 1 (horizon p):Finset ℕ).card=horizon p := by simp
  have cap := ProgressionProduct.card_le_maxCard (S:=kept p) sdiff_subset (free prime hp)
  change (kept p).card≤r (p+1) (horizon p) at cap
  omega

#print axioms competitor_bound
end Erdos142PrimeSuccessor
