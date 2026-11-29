import CoberturaNaPrimeiraPosicao
import RigidezDoPlatoPrimo

/-! A quantitative plateau from the first retained site, with a complete
ordinary-size cutoff at 1024 for the two-extra-color problem. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2600000

theorem step_cover_bits {p A j : ℕ} (pp : 0 < p) (ap : A < p) (cover : StepCover p A j) :
    A ≤ bits p+(2*bits p+1)*j := by
  obtain ⟨S,card,small,all_⟩ := cover
  have max := Nat.mul_le_mul (Nat.sub_le p 1) ap.le
  have bill := lcm_charge pp ap (S:=S) (fun n hn => by
    obtain ⟨n1,high⟩ := mem_Icc.mp (small n hn)
    exact mem_Icc.mpr ⟨n1,by nlinarith only [high,max,Nat.zero_le (p*p)]⟩) (fun d hd => by
      obtain ⟨t,_,mem⟩ := all_ d hd;exact ⟨t*d,mem,dvd_mul_left ..⟩)
  exact bill.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card) _)

theorem transversal_frontier {p j : ℕ} {H : Finset ℕ} (prime : p.Prime) (hj : 1 ≤ j) (jp : j ≤ p)
    (hit : hits p ((p-1)*p+j) H) (cheap : H.card ≤ p+j-2) :
    (p-1)/j < 8*(p.sqrt+j+2) ∨ (p-1)/j ≤ bits p+(2*bits p+1)*j := by
  let A := (p-1)/j
  have fit : j*A ≤ p-1 := Nat.mul_div_le .. 
  by_cases long : 8*(p.sqrt+j+2) ≤ A
  · right
    obtain ⟨u,room,ones⟩ := singleton_block prime.pos hj (Nat.le_add_right ..) hit cheap fit
    have r := Nat.mul_le_mul_right p room
    obtain ⟨c,c1,cp,band⟩ := actual_long_column prime.pos (r.trans (Nat.le_add_right ..))
      (by simpa only [mul_comm p (p-1)] using Nat.le_add_right ((p-1)*p) j)
      hit cheap (Nat.lt_succ_sqrt p).le (by omega) ones
    have ap : A < p := (Nat.div_le_self ..).trans_lt (Nat.sub_lt prime.pos (by decide))
    exact step_cover_bits prime.pos ap (band_step_cover prime hj jp (by omega) ap room c1 cp hit cheap band)
  · left;omega

theorem rounded_block {p j : ℕ} (pp : 0 < p) (hj : 0 < j) :
    p ≤ j*((p-1)/j+1) := by
  have eq := Nat.mod_add_div (p-1) j
  have rem := Nat.mod_lt (p-1) hj
  rw [Nat.mul_succ];omega

theorem square_log_plateau {p j : ℕ} (prime : p.Prime) (hj : 1 ≤ j) (jp : j ≤ p)
    (large : 1024*j^2*bits p < p) : r p (p*(p-1)+j)=(p-1)^2 := by
  apply plateau_of_no_transversal prime
  intro H _ hit cheap
  let u := p.sqrt
  let L := bits p
  have l1 : 1 ≤ L := Nat.le_add_left 1 _
  have u1 : 1 ≤ u := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ p from prime.pos))
  have cap := rounded_block prime.pos hj
  rcases transversal_frontier prime hj jp hit cheap with short|small
  · by_cases ju : u < j
    · have bigger : p < j^2 := (Nat.lt_succ_sqrt' p).trans_le (Nat.pow_le_pow_left (by omega : u+1 ≤ j) 2)
      have lifted := Nat.mul_le_mul (by decide : 1 ≤ 1024) (Nat.le_refl (j^2))
      have ll := Nat.mul_le_mul_left (1024*j^2) l1
      change 1024*j^2*L < p at large;nlinarith only [bigger,lifted,ll,large]
    · have inside : (p-1)/j+1 ≤ 32*u := by change (p-1)/j < 8*(u+j+2) at short;omega
      have upto := cap.trans (Nat.mul_le_mul_left j inside)
      have sq := Nat.pow_le_pow_left upto 2
      have u2 : u^2 ≤ p := Nat.sqrt_le' p
      have far := Nat.mul_le_mul_left (1024*j^2) u2
      have cancel : p ≤ 1024*j^2 := by
        apply Nat.le_of_mul_le_mul_right (c:=p) _ prime.pos
        nlinarith only [sq,far]
      have ll := Nat.mul_le_mul_left (1024*j^2) l1
      change 1024*j^2*L < p at large;nlinarith only [large,cancel,ll]
  · have work := Nat.mul_le_mul_left j (show (p-1)/j+1 ≤ L+(2*L+1)*j+1 by change _ ≤ L+(2*L+1)*j at small;omega)
    have jL := Nat.mul_le_mul_right L hj
    have jjL := Nat.mul_le_mul_left (j^2) l1
    have lscale := Nat.mul_le_mul_left (j*L) hj
    have j2 := Nat.le_mul_self j
    have jl := Nat.mul_le_mul_left j l1
    have core : p ≤ 5*j^2*L := by nlinarith only [cap,work,jL,jjL,lscale,j2,jl]
    change 1024*j^2*L < p at large;nlinarith only [large,core,Nat.zero_le (j^2*L)]

theorem maran_1024 {p : ℕ} (prime : p.Prime) (hp : 1024 ≤ p) :
    w₂ p (p+2)=p*(p-1)+3 := by
  let u := p.sqrt
  have big : 32 ≤ u := Nat.le_sqrt'.mpr (by simpa using hp)
  have us : u^2 ≤ p := Nat.sqrt_le' p
  have growth := Nat.mul_le_mul_left u big
  have size : 3*(8*(u+3+2)) ≤ p-1 := by nlinarith only [big,us,growth,show p-1+1=p by omega]
  have long := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by simpa only [mul_comm 3] using size)
  have k0 : 10 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr (by simpa using hp)
  have bitsGrow (k : ℕ) (h : 10 ≤ k) : 21*(k+1)+12 < 2^k := by
    induction k,h using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have far := (bitsGrow _ k0).trans_le (Nat.log2_self_le prime.ne_zero)
  apply (fixed_offset prime (by omega) 2).mpr
  change r p (p*(p-1)+3)=(p-1)^2
  apply plateau_of_no_transversal prime
  intro H _ hit cheap
  have dis := transversal_frontier prime (j:=3) (by decide) (by omega) hit cheap
  have lower := rounded_block (j:=3) prime.pos (by decide)
  change (p-1)/3 < 8*(u+3+2) ∨ (p-1)/3 ≤ _ at dis
  unfold bits at dis;omega

#print axioms square_log_plateau
#print axioms maran_1024
end Erdos142PrimeRigidity
