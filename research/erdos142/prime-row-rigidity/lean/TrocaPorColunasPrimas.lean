import MeiaLinhaNoQuadradoPrimo

/-! One designated missing site in each complete column, with common backward
multiples blocking all step sizes at the restored final multiple of p. -/
namespace Erdos142PrimeColumnExchange
open Finset Erdos142Seven Erdos142PrimePlateau Erdos142FirstHorizon Erdos142PrimeHalfRow
set_option maxHeartbeats 2000000

structure Placement (p j : ℕ) where
  site : ℕ → ℕ
  inside : ∀ b,1 ≤ b → b ≤ j → 1 ≤ site b ∧ site b ≤ start p+j ∧ site b%p=b
  rightOne : site 1=start p+1
  leftTwo : site 2=start p-(p-2)
  backward : ∀ d,2 ≤ d → d < p → ∃ b,1 ≤ b ∧ b ≤ j ∧
    ∃ l,l ≤ p-1-j/d ∧ site b+l*d=start p

def marks {p j : ℕ} (s : Placement p j) := (Icc 1 j).image s.site
def kept {p j : ℕ} (s : Placement p j) := Icc 1 (start p+j) \ (oldHoles p ∪ marks s)

theorem free {p j : ℕ} (prime : p.Prime) (pj : j+2 ≤ p) (hj : 2 ≤ j) (s : Placement p j) :
    ((kept s:Finset ℕ):Set ℕ).IsAPOfLengthFree p := by
  have hp := prime.one_lt
  let w := start p
  have wp : w+p=p^2 := by
    have z := congrArg (·*p) (show p-1+1=p by omega)
    simpa only [w,start,Nat.add_mul,Nat.one_mul,pow_two] using z
  apply (free_iff hp _).mpr
  intro a d hd run
  have first := (mem_Icc.mp (mem_sdiff.mp (run 0 (by omega))).1).1
  simp only [zero_mul,add_zero] at first
  have last := (mem_Icc.mp (mem_sdiff.mp (run (p-1) (by omega))).1).2
  change a+(p-1)*d ≤ w+j at last
  have avoids (i : ℕ) (hi : i < p) : a+i*d∉oldHoles p∪marks s := (mem_sdiff.mp (run i hi)).2
  have mark (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ j) : s.site b∈oldHoles p∪marks s :=
    mem_union_right _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨lo,hi⟩,rfl⟩)
  have dmax : d ≤ p := by
    by_contra! big
    have b := Nat.mul_le_mul_left (p-1) (show p+1 ≤ d by omega)
    rw [Nat.mul_succ] at b
    change w+(p-1) ≤ (p-1)*d at b
    omega
  by_cases dp : d=p
  · subst d
    change a+w ≤ w+j at last
    obtain ⟨_,inside,res⟩ := s.inside a first (by omega)
    have eq := Nat.mod_add_div (s.site a) p
    rw [res,mul_comm p] at eq
    have pos : 0 < p := prime.pos
    have ip : s.site a/p < p := (Nat.div_lt_iff_lt_mul pos).mpr (by
      change s.site a ≤ w+j at inside
      rw [←pow_two]; omega)
    apply avoids _ ip
    rw [eq]
    exact mark a first (by omega)
  have unit := (Nat.coprime_of_lt_prime hd.ne' (show d < p by omega) prime).symm
  obtain ⟨i,ip,c,eq⟩ := Erdos142EvenGrid.cross_one prime.pos (show 1 ≤ a+1 by omega) unit
  have cross : a+i*d=c*p := by omega
  have reach := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
  have cp : c < p := by
    by_contra! large
    have bound := Nat.mul_le_mul_right p large
    rw [←pow_two] at bound
    omega
  have c1 : 1 ≤ c := by
    by_contra! bad
    have zero : c=0 := by omega
    rw [zero,zero_mul] at cross
    omega
  by_cases old : c ≤ p-2
  · exact avoids i ip (mem_union_left _ (mem_image.mpr ⟨c,mem_Icc.mpr ⟨c1,old⟩,cross.symm⟩))
  have center : a+i*d=w := by simpa only [show c=p-1 by omega,w,start] using cross
  by_cases one : d=1
  · subst d
    simp only [Nat.mul_one] at center
    by_cases tip : i=p-1
    · apply avoids 1 (by omega)
      have loc : a+1*1=s.site 2 := by rw [s.leftTwo]; change _=w-(p-2); omega
      exact loc ▸ mark 2 (by omega) hj
    · apply avoids (i+1) (by omega)
      have loc : a+(i+1)*1=s.site 1 := by rw [s.rightOne]; change _=w+1; omega
      exact loc ▸ mark 1 le_rfl (by omega)
  obtain ⟨b,b1,bj,l,hl,hit⟩ := s.backward d (by omega) (by omega)
  have split := congrArg (·*d) (Nat.sub_add_cancel (show i ≤ p-1 by omega))
  simp only [Nat.add_mul] at split
  have ahead : p-1-i ≤ j/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have li : l ≤ i := by omega
  have advance := congrArg (·*d) (Nat.sub_add_cancel li)
  simp only [Nat.add_mul] at advance
  change s.site b+l*d=w at hit
  apply avoids (i-l) (by omega)
  rw [show a+(i-l)*d=s.site b by omega]
  exact mark b b1 bj

theorem improves {p j : ℕ} (prime : p.Prime) (pj : j+2 ≤ p) (hj : 2 ≤ j)
    (s : Placement p j) : firstFailure p ≤ start p+j := by
  have a := congrArg ((p-1)*·) (show p-1+1=p by omega)
  have b := congrArg (·*p) (show p-1+1=p by omega)
  simp only [Nat.mul_add,Nat.mul_one,←pow_two] at a
  simp only [Nat.add_mul,Nat.one_mul,←pow_two] at b
  change (p-1)^2+(p-1)=start p at a
  change start p+p=p^2 at b
  apply (criterion prime (by omega) (by omega) (by omega)).mpr
  have cap := ProgressionProduct.card_le_maxCard (S:=kept s) sdiff_subset (free prime pj hj s)
  change (kept s).card ≤ r p (start p+j) at cap
  have old : (oldHoles p).card ≤ p-2 := by
    simpa [oldHoles] using (card_image_le (s:=Icc 1 (p-2)) (f:=fun i : ℕ => i*p))
  have fresh : (marks s).card ≤ j := by simpa [marks] using (card_image_le (s:=Icc 1 j) (f:=s.site))
  have together := card_union_le (oldHoles p) (marks s)
  have size := le_card_sdiff (oldHoles p∪marks s) (Icc 1 (start p+j))
  change (Icc 1 (start p+j):Finset ℕ).card-_ ≤ (kept s).card at size
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at size
  omega

#print axioms improves
end Erdos142PrimeColumnExchange
