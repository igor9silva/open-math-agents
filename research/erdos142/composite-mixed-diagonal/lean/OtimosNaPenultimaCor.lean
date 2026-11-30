import FamiliasDeMaximizadores
import FimDaFaixaEntrePrimos

/-! At c=k−1, all translates work until the first progression of
step p fits. That progression leaves just the column of residue one. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven Erdos142MissingSites Erdos142CompositeExtremal Erdos142MixedPlateau
set_option maxHeartbeats 1950000

theorem penultimate_translate_hits {p m n w b : ℕ} (pr : p.Prime) (m2 : 2 ≤ m) (mp : m ≤ p)
    (bw : b < w) (edge : n+w=(p+m-1)*p+2*m) (cap : n ≤ (p+m-1)*p+1)
    (phase : n ≤ (p+m-1)*p ∨ b+1=m) : hits (p+m) n (shiftedSites p m (p+m-1) b) := by
  let c:=p+m-1
  have pc : p < c := by dsimp only [c];omega
  rintro ⟨a,e⟩ ⟨a1,ep,fit⟩
  change 1 ≤ a at a1
  change 0 < e at ep
  change a+c*e ≤ n at fit
  change n ≤ c*p+1 at cap
  change n+w=c*p+2*m at edge
  have ep' : e ≤ p := by
    by_contra! wrong
    have cut:=Nat.mul_le_mul_left c (show p+1 ≤ e by omega)
    rw [Nat.mul_succ] at cut;omega
  by_cases eq : e=p
  · subst e
    have first : a=1 := by omega
    change n ≤ c*p ∨ b+1=m at phase
    have residue : b+1=m := by omega
    refine ⟨1,by omega,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by change 1 ≤ c-1;omega⟩,?_⟩⟩
    change m+1*p-b=a+1*p;omega
  have cop : e.Coprime p := (Nat.coprime_of_lt_prime ep.ne' (by omega) pr).symm
  obtain ⟨v,vk,hx⟩:=regular_step (c:=c) (a:=a+b) m2 mp (by omega) ep
    (by change a+b+c*e ≤ c*p+2*m-1;omega) (by omega) cop
  obtain ⟨i,hi,hs⟩:=mem_image.mp hx
  change m+i*p=a+b+v*e at hs
  exact ⟨v,vk,mem_image.mpr ⟨i,hi,by change m+i*p-b=a+v*e;omega⟩⟩

theorem before_prime_step {p m d n w : ℕ} (pr : p.Prime) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < p+m-1) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1)+(w-2*m) ≤ p+m) (price : m*(2*d+w+1)+(w-2*m) ≤ p+m)
    (wp : w ≤ p) (w1 : 0 < w) (room : w+2 ≤ p+m-1) (edge : n+w=(p+m-1)*p+2*m)
    (below : n ≤ (p+m-1)*p) :
    let c:=p+m-1
    largestFreeSets (p+m) n=(range w).image (fun b => Icc 1 n\shiftedSites p m c b) ∧
    (largestFreeSets (p+m) n).card=w ∧ r (p+m) n=n-(c-1) := by
  let c:=p+m-1
  have more:=Nat.mul_le_mul_left m (show 3 ≤ 3*d+1 by omega)
  obtain ⟨f,h,v⟩:=translated_census_of_hits (c:=c) pr.pos m2 d2 dc cover cost price wp w1 room edge
    (fun b bw => penultimate_translate_hits pr m2 (by omega) bw edge (by omega) (Or.inl below))
  have cut:=Nat.mul_le_mul_right p (show c-1+1 ≤ c by dsimp only [c];omega)
  rw [Nat.succ_mul] at cut
  have span:=Nat.le_mul_of_pos_right (c-1) pr.pos
  change n+w=c*p+2*m at edge
  apply optimizer_profile_from_census (by omega) (by dsimp only [c];omega) (by omega) f h v

theorem only_first_residue {p m d : ℕ} (pr : p.Prime) (m2 : 2 ≤ m)
    (d2 : 2 ≤ d) (dc : d < p+m-1) (cover : CoveredAbove p (p+m) d)
    (cost : m*(3*d+1) ≤ p+m) (price : m*(2*d+(2*m-1)+1) ≤ p+m) :
    let c:=p+m-1
    let n:=c*p+1
    largestFreeSets (p+m) n={Icc 1 n\regularSites p 1 c} := by
  classical
  let c:=p+m-1
  let n:=c*p+1
  let U:=Icc 1 n
  let Q:=regularSites p 1 c
  let w:=2*m-1
  have pp:=pr.pos
  have much:=Nat.mul_le_mul_left m (show 4 ≤ 3*d+1 by omega)
  have mp : 2*m < p := by omega
  have room : w+2 ≤ c := by dsimp only [w,c];omega
  have edge : n+w=c*p+2*m := by dsimp only [n,w];omega
  have low : c-1 ≤ n := by
    have le:=Nat.le_mul_of_pos_right c pr.pos
    dsimp only [n];omega
  have small (F : Finset ℕ) (box : F⊆U) (hit : hits (p+m) n F) (sz : F.card=c-1) : F=Q := by
    obtain ⟨y,ord⟩:=ordered_exists (by omega) box sz
    obtain ⟨b,lim,fixed⟩:=one_phase (slack:=0) (t:=w) ord (by omega) hit d2 dc cover
      (by simpa using cost) (by simpa [w] using price) (by dsimp only [n];omega) (by dsimp only [w];omega) room (by omega)
    obtain ⟨v,_,mem⟩:=hit (1,p) ⟨show 1 ≤ 1 from le_rfl,pp,by change 1+c*p ≤ c*p+1;omega⟩
    obtain ⟨i,i1,ic,eq⟩:=ord.support.mp mem
    change y i=1+v*p at eq
    have at_:=fixed i i1 ic
    have balance : 1+b+v*p=m+i*p := by omega
    have mod_:=congrArg (·%p) balance
    simp only [Nat.add_mul_mod_self_right] at mod_
    rw [Nat.mod_eq_of_lt (by dsimp only [n] at lim;omega : 1+b < p),Nat.mod_eq_of_lt (by omega : m < p)] at mod_
    have all_ (j : ℕ) (j1 : 0 < j) (jc : j < c) : y j+0=1+j*p := by
      have:=fixed j j1 jc;omega
    simpa [shiftedSites,Q,regularSites] using phase_to_set ord all_
  have data:=shifted_data (p:=p) (m:=1) pp (by decide) (by omega : 2 ≤ c) (by decide : 0 < 1)
    (by omega : 1 ≤ p) (rfl : n+1=c*p+2*1)
  have no1 : 1∉Q := by simpa [Q,regularSites,shiftedSites] using data.2.2
  have threshold_ : n < w₂ (p+m) c := penultimate_lower pr m2
  have few : holes (p+m) n < c := by
    by_contra! wrong
    exact (Nat.not_lt_of_ge ((threshold (by omega)).mpr wrong)) threshold_
  have close {S : Finset ℕ} (h : S∈largestFreeSets (p+m) n) : S=U\Q := by
    obtain ⟨fit,free,sz⟩:=mem_largestFreeSets.mp h
    have cnt:=card_sdiff_add_card_eq_card fit
    change (U\S).card+S.card=(Icc 1 n).card at cnt
    simp only [Nat.card_Icc,Nat.add_sub_cancel] at cnt
    unfold holes at few
    have budget : (U\S).card < c := by omega
    have hit:=complement_hits (n:=n) (by omega) free
    have full:=full_budget low (by dsimp only [n];omega) (sdiff_subset (s:=U) (t:=S)) hit budget
      (fun F fb fh fs => small F fb fh fs ▸ no1)
    have same:=small (U\S) sdiff_subset hit full
    rw [←same,Finset.sdiff_sdiff_eq_self fit]
  obtain ⟨A,af,free,sz⟩:=ProgressionProduct.extremizer (k:=p+m) (by omega) n
  have mem : A∈largestFreeSets (p+m) n := mem_largestFreeSets.mpr ⟨af,free,sz⟩
  change largestFreeSets (p+m) n={U\Q}
  ext S;rw [mem_singleton]
  exact ⟨close,fun e => (e.trans (close mem).symm) ▸ mem⟩

#print axioms before_prime_step
#print axioms only_first_residue
end Erdos142OrderedSites
