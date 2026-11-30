import CadeiaDaColoracaoExtremal

/-! One hole must lie on each side of a line with an interior residue.
Two consecutive divisors force the distance to the first of these holes
to exceed the width of the row. Reflection tests the other side. -/
namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Composite
set_option maxHeartbeats 3200000

def lineSites (a p B : ℕ) := (range B).image (fun i => a+i*p)

theorem line_sub {H : Finset ℕ} {a p B : ℕ} (chain : Chain H a p B) : lineSites a p B ⊆ H := by
  intro y hy;obtain ⟨i,hi,rfl⟩:=mem_image.mp hy;exact chain i (mem_range.mp hi)

theorem line_card {a p B : ℕ} (pp : 0<p) : (lineSites a p B).card=B := by
  unfold lineSites;rw [card_image_of_injOn,card_range]
  exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_right pp (Nat.add_left_cancel e)

private theorem one_on_each_side {p c : ℕ} {H : Finset ℕ} (hp : 5≤p) (low : 3≤c) (high : c≤p)
    (hit : hits (p+2) (p*(p+1)+2) H) (budget : H.card≤p+1) (chain : Chain H (c+p) p (p-1)) :
    ∃ x y, x≤p+2 ∧ p*p<y ∧ H=insert x (insert y (lineSites (c+p) p (p-1))) := by
  let S:=lineSites (c+p) p (p-1)
  have nval : p*(p+1)+2=p*p+p+2 := by ring
  obtain ⟨i,ik,xi⟩:=hit (1,1) (show valid (p+2) (p*(p+1)+2) (1,1) by
    change 1≤1 ∧ 0<1 ∧ 1+(p+2-1)*1≤p*(p+1)+2;rw [nval,Nat.mul_one];omega)
  obtain ⟨j,jk,yj⟩:=hit (p*p+1,1) (show valid (p+2) (p*(p+1)+2) (p*p+1,1) by
    change 1≤p*p+1 ∧ 0<1 ∧ p*p+1+(p+2-1)*1≤p*(p+1)+2;rw [nval,Nat.mul_one];omega)
  let x:=1+i
  let y:=p*p+1+j
  have xh : x∈H := by simpa [x,sites] using xi
  have yh : y∈H := by simpa [y,sites] using yj
  have xl : x≤p+2 := by dsimp [x];omega
  have yl : p*p<y := by dsimp [y];omega
  have peak : p+2≤p*p := by nlinarith only [hp,Nat.mul_le_mul_right p hp]
  have xn : x∉S := by intro mem;obtain ⟨z,_,eq⟩:=mem_image.mp mem;omega
  have yn : y∉S := by
    intro mem;obtain ⟨z,hz,eq⟩:=mem_image.mp mem
    have mul:=Nat.mul_le_mul_right p (show z+2≤p by have := mem_range.mp hz;omega)
    rw [Nat.add_mul,Nat.two_mul] at mul;omega
  have diff : x≠y := by omega
  have inside : insert x (insert y S)⊆H := insert_subset xh (insert_subset yh (line_sub chain))
  have size : (insert x (insert y S)).card = p+1 := by
    rw [card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro diff xn),
      card_insert_of_notMem yn,line_card (by omega : 0<p)];omega
  exact ⟨x,y,xl,yl,(eq_of_subset_of_card_le inside (by omega)).symm⟩

theorem no_large_offset {p c : ℕ} {H : Finset ℕ} (prime : p.Prime) (hp : 19≤p)
    (low : 3≤c) (high : c≤p) (big : p+3≤2*c) (outside : c∉H)
    (hit : hits (p+2) (p*(p+1)+2) H) (budget : H.card≤p+1) (chain : Chain H (c+p) p (p-1)) : False := by
  obtain ⟨x,y,xmax,ymin,shape⟩:=one_on_each_side (by omega) low high hit budget chain
  let D:=(p+1)/4
  have dlow : 5≤D := by dsimp [D];omega
  have pp : p≤4*D+2 := by dsimp [D];omega
  have before : 2*D<c := by dsimp only [D];omega
  have spend (d : ℕ) (dpos : 0<d) (dD : d≤D) : 0<gap c x ∧ d∣gap c x := by
    have dp : d+2≤p := by dsimp only [D] at dD;omega
    have early : c+d*p<p*p := by
      have mul:=Nat.mul_le_mul_right p dp
      rw [Nat.add_mul,Nat.two_mul] at mul;omega
    have target : p*p < p*(p+1)+2 := by rw [Nat.mul_add,Nat.mul_one];omega
    obtain ⟨z,where_,nz,divides⟩:=coprime_step (p:=p+2) (q:=2) (b:=p) (B:=d)
      (by omega) prime.pos dpos le_rfl (Nat.coprime_of_lt_prime (by omega) (by omega) prime)
      (by omega) (by omega) outside hit
    obtain ⟨mem,excluded⟩:=mem_sdiff.mp where_
    obtain ⟨inH,loc⟩:=mem_inter.mp mem
    have hi := (mem_Icc.mp loc).2
    rw [shape,mem_insert,mem_insert] at inH
    rcases inH with rfl | rfl | inS
    · exact ⟨nz,divides⟩
    · omega
    · obtain ⟨i,_,rfl⟩:=mem_image.mp inS
      have dist : (i+1)*p≤d*p := by rw [Nat.succ_mul];omega
      have short:=Nat.le_of_mul_le_mul_right dist prime.pos
      exact False.elim (excluded (mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,short⟩,
        by rw [Nat.succ_mul];omega⟩))
  have old:=spend (D-1) (by omega) (by omega)
  have next:=spend D (by omega) le_rfl
  have cop : Nat.Coprime (D-1) D := by
    conv_rhs => rw [show D=D-1+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have lower:=Nat.le_of_dvd old.1 (cop.mul_dvd_of_dvd_of_dvd old.2 next.2)
  have upper : gap c x≤p := by unfold gap;split <;> omega
  by_cases small : D=5
  · have end_ : p≤22 := by omega
    have p19 : p=19 := by interval_cases p <;> first | rfl | norm_num1 at prime
    rw [small] at lower;omega
  · have five : 5*D≤(D-1)*D := Nat.mul_le_mul_right D (by omega)
    omega

#print axioms no_large_offset
end Erdos142CompositeExtremal
