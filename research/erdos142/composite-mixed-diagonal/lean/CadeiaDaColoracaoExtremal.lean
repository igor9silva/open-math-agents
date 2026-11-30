import DiagonalCompostaDesdeQuarentaUm

/-! A rectangle with p−1 full rows and at least one extra site already
forces long columns of slope two in the short terminal regime. These
versions apply on both sides of the mixed-number transition. -/
namespace Erdos142CompositeExtremal
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Composite
set_option maxHeartbeats 3000000

theorem seed_in_rectangle {p A N : ℕ} {H : Finset ℕ} (p3 : 3 ≤ p)
    (spaceRows : (p-1)*(p+2) ≤ N) (blocks : 3*A ≤ p-1) (hit : hits (p+2) N H) (budget : H.card ≤ p+1)
    (straight : ∀ {u : ℕ} {c : ℕ → ℕ},(u+A)*(p+2) ≤ N →
      SingletonRun (p+2) u A H c → ∀ i,i<A → c i+2*i=c 0) :
    ∃ z,Chain H z p A := by
  let k:=p+2
  let R:=p-1
  have space : (0+R)*k ≤ N := by simpa only [Nat.zero_add] using spaceRows
  have cheap : (window k 0 R H).card < R+3*1 := by
    have sub : window k 0 R H ⊆ H := inter_subset_left
    have cap:= (card_le_card sub).trans budget
    dsimp only [R] at *;omega
  obtain ⟨v,above,low⟩:=cheap_window (show 0 < k by dsimp [k];omega) hit space blocks cheap
  let u:=0+v*A
  have fit : (u+A)*k ≤ N := by
    have small:=Nat.mul_le_mul_right A (show v+1 ≤ 3 by omega)
    rw [Nat.succ_mul] at small
    apply (Nat.mul_le_mul_right k (show u+A ≤ R by dsimp only [u,R];omega)).trans
    omega
  change (window k u A H).card < A+1 at low
  have one:=exactly_one_rows (p:=k) (by dsimp [k];omega) hit fit (Nat.le_of_lt_succ low)
  obtain ⟨col,run⟩:=singleton_run_choice one
  refine ⟨u*k+col 0,?_⟩
  intro i hi
  have mem:=run_site run hi
  have slope:=straight fit run i hi
  have shape : (u+i)*k+col i=u*k+col 0+i*p := by
    rw [Nat.add_mul,show i*k=i*p+2*i by dsimp [k];ring]
    omega
  simpa only [shape] using mem

theorem seed_in_composite_rectangle {p A s N : ℕ} {H : Finset ℕ} (prime : p.Prime) (p3 : 3 ≤ p)
    (composite : ¬(p+2).Prime) (spaceRows : (p-1)*(p+2) ≤ N) (blocks : 3*A ≤ p-1) (s1 : 0 < s)
    (sqrtBound : p+2 ≤ s*(s+1)) (long : 2*s+1 ≤ A) (spread : p+2 ≤ 4*(A-1))
    (hit : hits (p+2) N H) (budget : H.card ≤ p+1) :
    ∃ z,Chain H z p A := by
  apply seed_in_rectangle p3 spaceRows blocks hit budget
  intro u col fit run
  let k:=p+2
  have d:=Nat.minFac_sq_le_self (show 0 < k by dsimp [k];omega) composite
  have dA : k.minFac ≤ A := by
    by_contra! bad
    have excess:=Nat.mul_le_mul (show s+1 ≤ k.minFac by omega) (show s+1 ≤ k.minFac by omega)
    nlinarith only [d,excess,sqrtBound,show k=p+2 from rfl,Nat.zero_le s]
  have odd : Odd k := (prime.odd_of_ne_two (by omega)).add_even (by decide : Even 2)
  exact composite_trace odd (by dsimp [k];omega) fit hit run s1 sqrtBound long spread
    (Nat.minFac_dvd k) (Nat.minFac_prime (show k≠1 by dsimp [k];omega)).one_lt dA
theorem front_in_rectangle {p A x N : ℕ} {H : Finset ℕ} (prime : p.Prime) (p3 : 3 ≤ p)
    (space : (p-1)*(p+2)+1 ≤ N) (small : A < p) (left_ : 2*A < x) (right_ : x+A*p ≤ N)
    (kept : x∉H) (hit : hits (p+2) N H) (budget : H.card ≤ p+1)
    (line : ∀ i∈Icc 1 A,x+i*p∈H) : StepCover p A 3 := by
  classical
  let U:=freeSites x p 2 A H
  let W:=H∩Icc (x-2*A) (x+A*p)
  let F:=anchors x p A
  let S:=(U.image (gap x)).filter (fun n => n∈Icc 1 ((p-1)*A))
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

theorem ends_in_rectangle {p A N a B : ℕ} {H : Finset ℕ} (prime : p.Prime) (p5 : 5 ≤ p)
    (space : (p-1)*(p+2)+1 ≤ N) (Ap : 0 < A) (half : 2*A ≤ p) (AB : A ≤ B)
    (fit : H⊆Icc 1 N) (hit : hits (p+2) N H) (budget : H.card ≤ p+1)
    (chain : Chain H a p B) (leftFree : a-p∉H) (rightFree : a+B*p∉H)
    (noCover : ¬StepCover p A 3) : a ≤ 2*p ∧ N < a+B*p+p := by
  have aa : 1 ≤ a := (mem_Icc.mp (fit (by simpa using chain 0 (by omega)))).1
  have small : A < p := by omega
  have prior (i : ℕ) (i1 : 1 ≤ i) : (i-1)*p+p=i*p := by
    rw [←Nat.succ_mul,show (i-1).succ=i by omega]
  constructor
  · by_contra! large
    have ap : p ≤ a := by omega
    have s : ∀ i∈Icc 1 A,a-p+i*p∈H := by
      intro i hi;obtain ⟨i1,iA⟩:=mem_Icc.mp hi
      have e:=prior i i1
      rw [show a-p+i*p=a+(i-1)*p by omega]
      exact chain _ (by omega)
    have right_ := (mem_Icc.mp (fit (s A (mem_Icc.mpr ⟨Ap,le_rfl⟩)))).2
    exact noCover (front_in_rectangle prime (by omega) space small (by omega) right_ leftFree hit budget s)
  · by_contra! near
    let y:=a+B*p
    let x:=Erdos142Diagonal.flip N y
    have yroom : y+p ≤ N := near
    have left_ : 2*A < x := by dsimp only [x,Erdos142Diagonal.flip];omega
    have mem (i : ℕ) (iA : i ≤ A) (i1 : 1 ≤ i) :
        x+i*p=Erdos142Diagonal.flip N (a+(B-i)*p) := by
      have mul:=congrArg (·*p) (Nat.sub_add_cancel (show i ≤ B by omega))
      simp only [Nat.add_mul] at mul
      dsimp only [x,y,Erdos142Diagonal.flip];omega
    have s : ∀ i∈Icc 1 A,x+i*p∈reflected N H := by
      intro i hi;obtain ⟨i1,iA⟩:=mem_Icc.mp hi
      rw [mem i iA i1]
      exact mem_image_of_mem _ (chain _ (by omega))
    have right_ : x+A*p ≤ N := by
      rw [mem A le_rfl Ap];unfold Erdos142Diagonal.flip;omega
    have out : x∉reflected N H := by
      intro h;obtain ⟨v,hv,e⟩:=mem_image.mp h
      change Erdos142Diagonal.flip N v=Erdos142Diagonal.flip N y at e
      have vhi:=(mem_Icc.mp (fit hv)).2
      have back:=congrArg (Erdos142Diagonal.flip N) e
      rw [flip_involutive (by omega : v ≤ N+1),flip_involutive (by omega : y ≤ N+1)] at back
      have memy : y∈H := by rw [←back];exact hv
      exact rightFree memy
    exact noCover (front_in_rectangle prime (by omega) space small left_ right_ out
      (reflected_hits (by omega) hit) (card_image_le.trans budget) s)

theorem long_chain {p N : ℕ} {H : Finset ℕ} (prime : p.Prime) (low : 47≤p)
    (comp : ¬(p+2).Prime) (space : (p-1)*(p+2)+1≤N) (fit : H⊆Icc 1 N)
    (hit : hits (p+2) N H) (budget : H.card≤p+1) :
    ∃ a B,1≤a ∧ a≤2*p ∧ N<a+B*p+p ∧ Chain H a p B ∧ a-p∉H ∧ a+B*p∉H := by
  let A:=(p-1)/3
  let s:=(A-1)/2
  have lowA : 15≤A := by dsimp [A];omega
  have lows : 7 ≤ s := by dsimp only [s];omega
  have long : 2*s+1≤A := by dsimp only [s];omega
  have near : p≤6*s+9 := by dsimp only [s,A];omega
  have sq : p+2 ≤ s*(s+1) := by
    have growth:=Nat.mul_le_mul_right s lows
    nlinarith only [growth,lows,near]
  have spread : p+2≤4*(A-1) := by dsimp [A];omega
  obtain ⟨z,hz⟩ := seed_in_composite_rectangle prime (by omega) comp (by omega) (Nat.mul_div_le (p-1) 3)
    (by omega) sq long spread hit budget
  obtain ⟨a,B,m,_,extent,ap,chain,leftFree,rightFree⟩:=extend_chain fit prime.pos (by omega : 0<A) hz
  obtain ⟨small,far⟩:=ends_in_rectangle prime (by omega) space (by omega : 0<A)
    (by dsimp [A]; omega) (by omega) fit hit budget chain leftFree rightFree (forbidden_steps prime (by omega))
  exact ⟨a,B,ap,small,far,chain,leftFree,rightFree⟩

#print axioms long_chain
end Erdos142CompositeExtremal
