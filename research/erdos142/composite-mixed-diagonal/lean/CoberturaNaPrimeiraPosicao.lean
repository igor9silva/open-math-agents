import OrcamentoDeUmaFaixa
import PrimeiraPosicaoLivre

/-! All steps up to the band length must be intercepted by at most j
different distances on one side of the first retained position. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 2400000

def StepCover (p A j : ℕ) : Prop := ∃ S : Finset ℕ,S.card ≤ j ∧
  (∀ m∈S,m∈Icc 1 ((p-1)*A)) ∧ ∀ d∈Icc 1 A,∃ t∈Icc 1 (p-1),t*d∈S

theorem frontier_cover_rows {R p N A j x : ℕ} {H : Finset ℕ} (prime : p.Prime) (Ap : A < p)
    (hj : 1 ≤ j) (space : R*p ≤ N) (hit : hits p N H) (budget : H.card ≤ R+j-1)
    (inside : x∈Icc 1 N) (kept : x∉H)
    (edge : (x+A*p ≤ N ∧ ∀ k∈Icc 1 A,x+k*p∈H) ∨ (A*p < x ∧ ∀ k∈Icc 1 A,x-k*p∈H)) :
    StepCover p A j := by
  classical
  let forward := x+A*p ≤ N ∧ ∀ k∈Icc 1 A,x+k*p∈H
  have back (no : ¬forward) : A*p < x ∧ ∀ k∈Icc 1 A,x-k*p∈H := edge.resolve_left no
  let point (m : ℕ) := if forward then x+m else x-m
  let v := if forward then x else x-A*p-1
  obtain ⟨x1,xN⟩ := mem_Icc.mp inside
  have fits : v+A*p ≤ N := by
    by_cases f : forward
    · simpa only [v,if_pos f] using f.1
    · have h := (back f).1;dsimp only [v];rw [if_neg f];omega
  have dist {m : ℕ} (limit : m ≤ A*p) : gap x (point m)=m := by
    by_cases f : forward
    · simp [gap,point,if_pos f]
    · have h := (back f).1
      dsimp only [gap,point];rw [if_neg f];split <;> omega
  have inWindow {m : ℕ} (nz : 1 ≤ m) (limit : m ≤ A*p) : v < point m ∧ point m ≤ v+A*p := by
    by_cases f : forward
    · dsimp only [v,point];simp only [if_pos f];omega
    · have h := (back f).1;dsimp only [v,point];simp only [if_neg f];omega
  let anchors := (Icc 1 A).image (fun k => point (k*p))
  let W := sliceH H v (v+A*p)
  have anchor_in {k : ℕ} (hk : k∈Icc 1 A) : point (k*p)∈H := by
    by_cases f : forward
    · simpa only [point,if_pos f] using f.2 k hk
    · simpa only [point,if_neg f] using (back f).2 k hk
  have sub : anchors ⊆ W := by
    intro y mem;obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨anchor_in hk,inWindow (Nat.mul_pos lo prime.pos) (Nat.mul_le_mul_right p hi)⟩
  have size : anchors.card=A := by
    change ((Icc 1 A).image _).card=A
    rw [card_image_of_injOn,Nat.card_Icc];omega
    intro k hk l hl eq
    have e := congrArg (gap x) eq
    rw [dist (Nat.mul_le_mul_right p (mem_Icc.mp hk).2),dist (Nat.mul_le_mul_right p (mem_Icc.mp hl).2)] at e
    exact Nat.eq_of_mul_eq_mul_right prime.pos e
  have affordable := slice_budget_rows prime.pos hit space budget fits hj sub size
  let S := ((W \ anchors).image (gap x)).filter (fun m => m∈Icc 1 ((p-1)*A))
  refine ⟨S,((card_le_card (filter_subset ..)).trans card_image_le).trans affordable,
    fun _ h => (mem_filter.mp h).2,?_⟩
  intro d hd;obtain ⟨d1,da⟩ := mem_Icc.mp hd
  let b := (p-1)*d
  have bmax : b ≤ A*p := by
    calc b ≤ p*A := Nat.mul_le_mul (Nat.sub_le p 1) da
         _ = _ := mul_comm .. 
  have selected : ∃ t,t < p ∧ point (t*d)∈H := by
    by_cases f : forward
    · have ok : valid p N (x,d) := ⟨x1,d1,by change x+b ≤ N;have := f.1;omega⟩
      obtain ⟨t,tp,mem⟩ := hit _ ok;exact ⟨t,tp,by simpa [point,if_pos f,sites] using mem⟩
    · have safety := (back f).1
      have ok : valid p N (x-b,d) := ⟨by omega,d1,by change x-b+b ≤ N;omega⟩
      obtain ⟨i,ip,mem⟩ := hit _ ok
      let t := p-1-i
      have ar := congrArg (·*d) (show t+i=p-1 by dsimp [t];omega)
      simp only [Nat.add_mul] at ar
      change t*d+i*d=b at ar
      change x-b+i*d∈H at mem
      exact ⟨t,by dsimp [t];omega,by simp only [point,if_neg f];rwa [show x-t*d=x-b+i*d by omega]⟩
  obtain ⟨t,tp,mem⟩ := selected
  have tn : t ≠ 0 := by
    rintro rfl;have eq0 : point (0*d)=x := by simp [point]
    exact kept (eq0 ▸ mem)
  have tl : t ≤ p-1 := by omega
  have bound := Nat.mul_le_mul tl da
  have nz := Nat.mul_pos (show 0 < t by omega) d1
  have short_ : t*d ≤ A*p := (Nat.mul_le_mul_right d tl).trans bmax
  have no : point (t*d)∉anchors := by
    intro m;obtain ⟨k,hk,eq⟩ := mem_image.mp m
    have e := congrArg (gap x) eq
    rw [dist (Nat.mul_le_mul_right p (mem_Icc.mp hk).2),dist short_] at e
    have divides : p ∣ t*d := e ▸ dvd_mul_left p k
    rcases prime.dvd_mul.mp divides with z|z
    · exact (Nat.le_of_dvd (by omega) z).not_gt tp
    · exact (Nat.le_of_dvd d1 z).not_gt (da.trans_lt Ap)
  refine ⟨t,mem_Icc.mpr ⟨by omega,tl⟩,mem_filter.mpr ⟨?_,mem_Icc.mpr ⟨nz,bound⟩⟩⟩
  exact mem_image.mpr ⟨point (t*d),mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,inWindow nz short_⟩,no⟩,dist short_⟩

theorem frontier_cover {p N A j x : ℕ} {H : Finset ℕ} (prime : p.Prime) (Ap : A < p)
    (hj : 1 ≤ j) (space : (p-1)*p ≤ N) (hit : hits p N H) (budget : H.card ≤ p+j-2)
    (inside : x∈Icc 1 N) (kept : x∉H)
    (edge : (x+A*p ≤ N ∧ ∀ k∈Icc 1 A,x+k*p∈H) ∨ (A*p < x ∧ ∀ k∈Icc 1 A,x-k*p∈H)) :
    StepCover p A j :=
  frontier_cover_rows prime Ap hj space hit (by have := prime.two_le;omega) inside kept edge

theorem band_step_cover {p j u A c : ℕ} {H : Finset ℕ} (prime : p.Prime)
    (hj : 1 ≤ j) (jp : j ≤ p) (a1 : 0 < A) (ap : A < p) (fits : u+A ≤ p-1)
    (c1 : 1 ≤ c) (cp : c ≤ p) (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2)
    (band : ∀ i,i<A → (u+i)*p+c∈H) : StepCover p A j := by
  have kept := retained_in_column prime.two_le jp c1 cp hit budget
  have room := Nat.mul_le_mul_right p fits
  obtain ⟨x,in_,keep,bound⟩ := first_retained prime.pos c1 cp a1 (room.trans (Nat.le_add_right ..)) band kept
  exact frontier_cover prime ap hj (Nat.le_add_right ..) hit budget in_ keep bound

#print axioms band_step_cover
end Erdos142PrimeRigidity
