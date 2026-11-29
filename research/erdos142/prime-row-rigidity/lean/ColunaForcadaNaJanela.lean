import CoberturaNaPrimeiraPosicao

/-! A constant band forces the same column throughout any low-budget
window if the steps in the band cannot be covered by the local surplus
plus one distances. Translation makes both endpoint choices uniform. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def localWindow (p v K : ℕ) (H : Finset ℕ) := (Icc 1 (K*p)).filter (fun x => v*p+x∈H)

theorem local_size (p v K : ℕ) (H : Finset ℕ) :
    (localWindow p v K H).card ≤ (window p v K H).card := by
  let f (x : ℕ) := v*p+x
  have incl : (localWindow p v K H).image f ⊆ window p v K H := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨at_,h⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp at_
    exact mem_inter.mpr ⟨h,mem_Icc.mpr ⟨by dsimp [f];omega,by dsimp [f];rw [Nat.add_mul];omega⟩⟩
  have q := card_le_card incl
  rwa [card_image_of_injective _ (fun x y e => Nat.add_left_cancel e)] at q

theorem local_hits {p N v K : ℕ} {H : Finset ℕ} (hit : hits p N H) (room : (v+K)*p≤N) :
    hits p (K*p) (localWindow p v K H) := by
  rintro ⟨a,d⟩ ⟨lo,pos,hi⟩
  change 1 ≤ a at lo
  change 0 < d at pos
  change a+(p-1)*d ≤ K*p at hi
  rw [Nat.add_mul] at room
  obtain ⟨i,ip,mem⟩ := hit (v*p+a,d) (show valid p N (v*p+a,d) from ⟨by omega,pos,by change v*p+a+(p-1)*d≤N;omega⟩)
  have earlier := Nat.mul_le_mul_right d (show i ≤ p-1 by omega)
  exact ⟨i,ip,mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 1≤a+i*d;omega,by change a+i*d≤K*p;omega⟩,
    by simpa only [sites,Nat.add_assoc] using mem⟩⟩

theorem column_forced {p R A j u c : ℕ} {T : Finset ℕ} (prime : p.Prime)
    (ap : A<p) (pos : 0<A) (hj : 1≤j) (c1 : 1≤c) (cp : c≤p) (fit : u+A≤R)
    (hit : hits p (R*p) T) (budget : T.card≤R+j-1)
    (band : ∀ i,i<A → (u+i)*p+c∈T) (no : ¬StepCover p A j) :
    ∀ i,i<R → i*p+c∈T := by
  intro i iR
  by_contra absent
  have edge := Nat.mul_le_mul_right p (show i+1≤R by omega)
  rw [Nat.succ_mul] at edge
  have kept : ∃ x,x∈Icc 1 (R*p) ∧ x%p=c%p ∧ x∉T :=
    ⟨i*p+c,mem_Icc.mpr ⟨by omega,by omega⟩,by simp [Nat.add_mod],absent⟩
  obtain ⟨x,inside,miss,rays⟩ := first_retained prime.pos c1 cp pos (Nat.mul_le_mul_right p fit) band kept
  exact no (frontier_cover_rows prime ap hj le_rfl hit budget inside miss rays)

/-- If the local row count permits at most j−1 excess holes, a
column band whose first A steps require more than j distances fills
every row of the window in that column. -/
theorem force_window {p N K v u A c j : ℕ} {H : Finset ℕ} (prime : p.Prime)
    (pos : 0<A) (ap : A<p) (hj : 1≤j) (room : (v+K)*p≤N) (left_ : v≤u) (right_ : u+A≤v+K)
    (c1 : 1≤c) (cp : c≤p) (hit : hits p N H) (small : (window p v K H).card≤K+j-1)
    (band : ∀ i,i<A → (u+i)*p+c∈H) (no : ¬StepCover p A j) :
    ∀ i,i<K → (v+i)*p+c∈H := by
  let T := localWindow p v K H
  have size : T.card≤K+j-1 := (local_size p v K H).trans small
  have local_ := local_hits hit room
  have rel {i : ℕ} (ik : i<K) : i*p+c∈T ↔ (v+i)*p+c∈H := by
    have upper := Nat.mul_le_mul_right p (show i+1≤K by omega)
    rw [Nat.succ_mul] at upper
    have loc : i*p+c∈Icc 1 (K*p) := mem_Icc.mpr ⟨by omega,by omega⟩
    simp only [T,localWindow,mem_filter,loc,true_and,Nat.add_mul,Nat.add_assoc]
  have initial (i : ℕ) (iA : i<A) : (u-v+i)*p+c∈T := by
    apply (rel (by omega)).mpr
    simpa only [show v+(u-v+i)=u+i by omega] using band i iA
  have fill := column_forced (R:=K) prime ap pos hj c1 cp
    (by omega : u-v+A≤K) local_ size initial no
  exact fun i hi => (rel hi).mp (fill i hi)

theorem window_contradiction {p K v u A c : ℕ} {H : Finset ℕ} (prime : p.Prime) (pp : 3≤p)
    (pos : 0<A) (ak : 0<K) (kp : K<p) (within : v+K≤p-1) (left_ : v≤u) (right_ : u+A≤v+K)
    (c1 : 1≤c) (cp : c≤p) (hit : hits p ((p-1)*p+3) H) (budget : H.card≤p+1)
    (small : (window p v K H).card≤K+1) (band : ∀ i,i<A → (u+i)*p+c∈H)
    (two : ¬StepCover p A 2) (three : ¬StepCover p K 3) : False := by
  have room := (Nat.mul_le_mul_right p within).trans (Nat.le_add_right ((p-1)*p) 3)
  have fill := force_window prime pos (by omega) (by decide : 1≤2) room left_ right_ c1 cp hit
    (by omega : (window p v K H).card≤K+2-1) band two
  exact three (band_step_cover prime (by decide : 1≤3) pp ak kp within c1 cp hit (by omega) fill)


#print axioms window_contradiction
end Erdos142DomainProof
