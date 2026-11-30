import TracoDaDiagonalComposta
import CertificadosDePassos
import EspelhoDaJanela

/-! At the endpoint p(p+1)+3 only three nonanchors can occupy a
closed window of A(p+2)+1 sites containing A anchors. An interior
failure to continue the diagonal must therefore cover all steps with
three distances, in the sense of the existing finite certificates. -/
namespace Erdos142Composite
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

theorem closed_window_budget {k R A N l : ℕ} {H : Finset ℕ} (kp : 0 < k)
    (hit : hits k N H) (space : R*k+1 ≤ N) (size : H.card ≤ R+2)
    (lp : 1 ≤ l) (fits : l+A*k ≤ N) : (H ∩ Icc l (l+A*k)).card ≤ A+3 := by
  classical
  let v:=l-1
  let e:=l+A*k
  let L:=sliceH H 0 v
  let T:=sliceH H e N
  let W:=H∩Icc l e
  have right:=slice_cost kp hit (a:=e) (b:=N) fits le_rfl
  have left_:=slice_cost kp hit (a:=0) (b:=v) (Nat.zero_le _) (by dsimp only [v];omega)
  simp only [Nat.sub_zero] at left_
  have lw : Disjoint L W := disjoint_left.mpr (fun x hl hw => by
    have lo:=(mem_Icc.mp (mem_inter.mp hw).2).1;have hi:=(mem_filter.mp hl).2.2
    dsimp only [v] at hi;omega)
  have lt_ : Disjoint L T := disjoint_left.mpr (fun x hl ht => by
    have lo:=(mem_filter.mp ht).2.1;have hi:=(mem_filter.mp hl).2.2
    dsimp only [v,e] at *;omega)
  have wt : Disjoint W T := disjoint_left.mpr (fun x hw ht => by
    have hi:=(mem_Icc.mp (mem_inter.mp hw).2).2;have lo:=(mem_filter.mp ht).2.1;omega)
  have sub : (L∪W)∪T ⊆ H := union_subset (union_subset (filter_subset ..) inter_subset_left) (filter_subset ..)
  have total:=card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨lt_,wt⟩),card_union_of_disjoint lw] at total
  have floorBound : R ≤ v/k+(N-e)/k+A+1 := by
    by_contra! short
    have high:=Nat.mul_le_mul_right k (show v/k+(N-e)/k+A+2 ≤ R by omega)
    have dm:=Nat.mod_add_div v k
    have dn:=Nat.mod_add_div (N-e) k
    rw [Nat.mul_comm k] at dm dn
    have vm:=Nat.mod_lt v kp
    have nm:=Nat.mod_lt (N-e) kp
    simp only [Nat.add_mul,Nat.two_mul] at high
    dsimp only [v,e] at *
    omega
  change v/k ≤ L.card at left_
  change (N-e)/k ≤ T.card at right
  change W.card ≤ A+3
  omega

theorem diagonal_front {p A x : ℕ} {H : Finset ℕ} (prime : p.Prime) (p3 : 3 ≤ p)
    (small : A < p) (left_ : 2*A < x) (right_ : x+A*p ≤ p*(p+1)+3)
    (kept : x∉H) (hit : hits (p+2) (p*(p+1)+3) H) (budget : H.card ≤ p+1)
    (line : ∀ i∈Icc 1 A,x+i*p∈H) : StepCover p A 3 := by
  classical
  let N:=p*(p+1)+3
  let U:=freeSites x p 2 A H
  let W:=H∩Icc (x-2*A) (x+A*p)
  let F:=anchors x p A
  let S:=(U.image (gap x)).filter (fun n => n∈Icc 1 ((p-1)*A))
  have rk : (p-1)*(p+2)+5=N := by
    have eq:=congrArg (·*(p+2)) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    simp only [Nat.add_mul,Nat.one_mul] at eq
    dsimp only [N];nlinarith only [eq]
  have width : x-2*A+A*(p+2)=x+A*p := by rw [Nat.mul_add,Nat.mul_comm A 2];omega
  have cap : W.card ≤ A+3 := by
    have raw := closed_window_budget (R:=p-1) (A:=A) (l:=x-2*A) (by omega : 0 < p+2)
      hit (by omega) (by omega) (by omega) (by rwa [width])
    rwa [width] at raw
  have inside : F⊆W := by
    intro y hy;obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    have idx:=mem_Icc.mp hi
    have top:=Nat.mul_le_mul_right p idx.2
    exact mem_inter.mpr ⟨line i hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have count : F.card=A := by
    dsimp [F,anchors];rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
    exact fun i _ j _ e => Nat.eq_of_mul_eq_mul_right prime.pos (Nat.add_left_cancel e)
  have local_ : U.card ≤ 3 := by
    have balance:=card_sdiff_add_card_eq_card inside
    change U.card+F.card=W.card at balance
    omega
  refine ⟨S,((card_filter_le ..).trans card_image_le).trans local_,fun n hn => (mem_filter.mp hn).2,?_⟩
  intro d hd
  obtain ⟨d1,dA⟩:=mem_Icc.mp hd
  have xleft:=Nat.mul_le_mul_left 2 dA
  have xright:=Nat.mul_le_mul_right p dA
  have cop : p.Coprime d := Nat.coprime_of_lt_prime (by omega) (dA.trans_lt small) prime
  obtain ⟨y,here,nz,div⟩:=coprime_step (p:=p+2) (q:=2) (b:=p) (B:=d)
    (by omega) prime.pos d1 le_rfl cop (by omega) (by omega) kept hit
  obtain ⟨inW,out⟩:=mem_sdiff.mp here
  obtain ⟨hy,loc⟩:=mem_inter.mp inW
  obtain ⟨lo,hi⟩:=mem_Icc.mp loc
  have edge : y≠x+d*p := fun e => out (mem_image.mpr ⟨d,mem_Icc.mpr ⟨d1,le_rfl⟩,e.symm⟩)
  have notF : y∉F := by
    intro yF;obtain ⟨i,idx,rfl⟩:=mem_image.mp yF
    have ip : i*p ≤ d*p := by omega
    have id_:=Nat.le_of_mul_le_mul_right ip prime.pos
    exact out (mem_image.mpr ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp idx).1,id_⟩,rfl⟩)
  have inU : y∈U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hy,mem_Icc.mpr ⟨by omega,by omega⟩⟩,notF⟩
  obtain ⟨v,vdef⟩:=div
  have bound : v ≤ p-1 := by
    by_contra! beyond
    have pay:=Nat.mul_le_mul_left d (show p ≤ v by omega)
    have lower:=Nat.mul_le_mul_left d (show 3 ≤ p from p3)
    dsimp only [gap] at nz vdef
    split at vdef <;> omega
  have vp : 0 < v := by
    by_contra! none
    rw [show v=0 by omega,Nat.mul_zero] at vdef;omega
  have top:=Nat.mul_le_mul bound dA
  refine ⟨v,mem_Icc.mpr ⟨vp,bound⟩,mem_filter.mpr ⟨?_,mem_Icc.mpr ⟨by rw [Nat.mul_comm,←vdef];exact nz,top⟩⟩⟩
  rw [Nat.mul_comm,←vdef]
  exact mem_image_of_mem _ inU

#print axioms closed_window_budget
#print axioms diagonal_front
end Erdos142Composite
