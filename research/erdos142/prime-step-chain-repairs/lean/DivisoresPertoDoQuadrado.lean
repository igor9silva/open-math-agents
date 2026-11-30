import ExcessoCentralDeIncidencias
import DensidadeDasIncidenciasNasBordas

/-! In a narrow enough band a physical endpoint difference has at most two
admissible divisors, including composite divisors. Its factor offsets have
product strictly below p, so reducing the difference modulo p recovers it. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2500000

private theorem swap_factors {a b c e : ℕ} (sum_ : a+b=c+e) (product_ : a*b=c*e) :
    a=c ∨ a=e := by
  have sumZ : (a:ℤ)+b=c+e := by exact_mod_cast sum_
  have prodZ : (a:ℤ)*b=c*e := by exact_mod_cast product_
  have root : ((a:ℤ)-c)*((a:ℤ)-e)=0 := by nlinarith [congrArg (fun x : ℤ => (a:ℤ)*x) sumZ]
  rcases mul_eq_zero.mp root with x|x
  · left;omega
  · right;omega

private theorem offsets {p S d Δ : ℕ} (sp : S<p) (narrow : 2*S^2<p)
    (floor_ : p*(p-2*S)≤Δ) (near : p-S≤d) (top : d≤p) (divides : d∣Δ) (cap : Δ≤p*d) :
    ∃ q,q≤p ∧ Δ=d*q ∧ (p-d)*(p-q)=Δ%p ∧
      Δ+p*((p-d)+(p-q))=p*p+(p-d)*(p-q) := by
  obtain ⟨q,hq⟩:=divides
  have hd : 0<d := by omega
  have hqcap : q≤p := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ hd
    rw [←hq,Nat.mul_comm d p];exact cap
  have qfloor : p-2*S≤q := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ (by omega)
    exact floor_.trans (hq ▸ Nat.mul_le_mul_right q top)
  let a:=p-d
  let b:=p-q
  have aa : d+a=p := by dsimp [a];omega
  have bb : q+b=p := by dsimp [b];omega
  have short : a*b<p := calc
    _ ≤ S*(2*S) := Nat.mul_le_mul (by dsimp [a];omega) (by dsimp [b];omega)
    _ = 2*S^2 := by ring
    _ < p := narrow
  have formula : Δ+p*(a+b)=p*p+a*b := by
    rw [hq]
    nlinarith only [congrArg (fun x : ℕ => x*(q+b)) aa,
      congrArg (fun x : ℕ => p*x) bb,congrArg (fun x : ℕ => a*x) bb,
      congrArg (fun x : ℕ => x*b) aa]
  have rem:=congrArg (fun x : ℕ => x%p) formula
  simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.add_zero,
    Nat.mod_mod,Nat.mod_eq_of_lt short] at rem
  exact ⟨q,hqcap,hq,rem.symm,formula⟩

theorem two_directions_near_square {p S d e Δ : ℕ} (sp : S<p) (narrow : 2*S^2<p)
    (floor_ : p*(p-2*S)≤Δ) (nearD : p-S≤d) (nearE : p-S≤e) (dtop : d≤p) (etop : e≤p)
    (divD : d∣Δ) (divE : e∣Δ) (capD : Δ≤p*d) (capE : Δ≤p*e) (ne : d≠e) :
    Δ=d*e := by
  obtain ⟨q,ql,dq,rq,eq⟩:=offsets sp narrow floor_ nearD dtop divD capD
  obtain ⟨r,rl,er,rr,ee⟩:=offsets sp narrow floor_ nearE etop divE capE
  have prod_ := rq.trans rr.symm
  have eq_sum : p*((p-d)+(p-q))=p*((p-e)+(p-r)) := by omega
  have sums:=Nat.eq_of_mul_eq_mul_left (by omega : 0<p) eq_sum
  rcases swap_factors sums prod_ with same|swapped
  · omega
  · have d_r : d=r := by omega
    rw [er,←d_r,Nat.mul_comm]

private theorem difference_floor {p j S : ℕ} {H : Finset ℕ} {z : ℕ×ℕ} (js : j≤S) (sp : S<p)
    (hz : z∈outerPairs p j S H) : p*(p-2*S)≤z.2-z.1 := by
  obtain ⟨l,r⟩:=mem_product.mp hz
  have front:=(mem_filter.mp l).2
  have back:=(mem_filter.mp r).2
  by_cases wide : p≤2*S
  · simp [Nat.sub_eq_zero_of_le wide]
  have positive : 0<S := by
    by_contra! h;have eq : S=0 := by omega
    have zero : j=0 := by omega
    simp [eq,zero] at front
  have u : (S-1)*p+p=S*p := by rw [←Nat.succ_mul,show (S-1).succ=S by omega]
  have b : p*(p-S)=p*(p-2*S)+S*p := by
    rw [show p-S=(p-2*S)+S by omega,Nat.mul_add,Nat.mul_comm p S]
  omega

theorem short_pair_overlap {p j S : ℕ} (js : j≤S) (sp : S<p) (narrow : 2*S^2<p)
    (D H : Finset ℕ) (near : ∀ d∈D,p-S≤d ∧ d≤p)
    (z : ℕ×ℕ) (hz : z∈outerPairs p j S H) : (activeDirections p D z).card≤2 := by
  by_contra! big
  obtain ⟨d,e,f,hd,he,hf,de,df,ef⟩:=two_lt_card_iff.mp big
  have product_ {x y : ℕ} (hx : x∈activeDirections p D z) (hy : y∈activeDirections p D z)
      (neq : x≠y) : z.2-z.1=x*y := by
    obtain ⟨mx,lx,rx,cx⟩:=mem_filter.mp hx
    obtain ⟨my,ly,ry,cy⟩:=mem_filter.mp hy
    exact two_directions_near_square sp narrow (difference_floor js sp hz)
      (near x mx).1 (near y my).1 (near x mx).2 (near y my).2
      ((Nat.modEq_iff_dvd' lx.le).mp rx) ((Nat.modEq_iff_dvd' ly.le).mp ry)
      (by omega) (by omega) neq
  have dpos:= (near d (mem_filter.mp hd).1).1
  exact ef (Nat.eq_of_mul_eq_mul_left (by omega : 0<d) ((product_ hd he de).symm.trans (product_ hd hf df)))

theorem short_band_distinct_pairs {p j S : ℕ} (off : 0<j) (js : j≤S) (sp : S<p)
    (narrow : 2*S^2<p) (room : (S-1)*p+j≤p*(p-S)) (H D : Finset ℕ)
    (near : ∀ d∈D,p-S≤d ∧ d+j<p) (unit : HitsStep p 1 (p*(p-1)+j) H)
    (hits : ∀ d∈D,HitsStep p d (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (∑ d∈D,(p-j-d))≤2*(usedPairs p D (outerPairs p j S H)).card :=
  demand_for_distinct_pairs off sp room H D near unit hits budget
    (short_pair_overlap js sp narrow D H (fun d h => ⟨(near d h).1,by have := (near d h).2;omega⟩))

#print axioms two_directions_near_square
#print axioms short_band_distinct_pairs
end Erdos142StepFringes
