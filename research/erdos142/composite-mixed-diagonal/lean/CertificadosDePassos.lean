import CoberturaNaPrimeiraPosicao

/-! Kernel-replayable certificates exclude three distances covering the
required steps. For the last distance, an lcm replaces enumeration. -/
namespace Erdos142PrimeRigidity
open Finset Erdos142MissingSites
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def serves (p m d : ℕ) : Bool := decide (d ∣ m ∧ m/d < p)
def stepLCM (ds : List ℕ) := ds.foldr Nat.lcm 1

private theorem list_lcm_dvd {ds : List ℕ} {m : ℕ} (all_ : ∀ d∈ds,d∣m) : stepLCM ds ∣ m := by
  induction ds with
  | nil => exact one_dvd _
  | cons d ds ih =>
    apply Nat.lcm_dvd (all_ d (by simp)) (ih (fun e he => all_ e (by simp [he])))

def lastFits (p : ℕ) (ds : List ℕ) : Bool := ds.all (fun d => decide (stepLCM ds ≤ (p-1)*d))

def searchCover (p : ℕ) : ℕ → List ℕ → Bool
  | 0, ds => ds.isEmpty
  | 1, ds => lastFits p ds
  | _+2, [] => true
  | k+2, d::rest => (List.range (p-1)).any (fun t =>
      searchCover p (k+1) (rest.filter (fun e => !(serves p ((t+1)*d) e))))

theorem search_cover_complete {p k : ℕ} {S : Finset ℕ} {ds : List ℕ}
    (cap : S.card ≤ k) (pos : ∀ d∈ds,0<d)
    (exists_ : ∀ d∈ds,∃ t,0<t ∧ t<p ∧ t*d∈S) : searchCover p k ds=true := by
  induction k generalizing S ds with
  | zero =>
    have zero : S=∅ := card_eq_zero.mp (by omega)
    cases ds with
    | nil => rfl
    | cons d ds =>
      obtain ⟨t,_,_,mem⟩ := exists_ d (by simp);simp [zero] at mem
  | succ k ih =>
    cases k with
    | zero =>
      cases ds with
      | nil => rfl
      | cons d rest =>
        obtain ⟨t,tn,tp,mem⟩ := exists_ d (by simp)
        let m := t*d
        have num : S.card=1 := by have := card_pos.mpr (show S.Nonempty from ⟨_,mem⟩);omega
        obtain ⟨b,single⟩ := card_eq_one.mp num
        have only_ {y : ℕ} (yS : y∈S) : y=m := by
          rw [single,mem_singleton] at yS mem;exact yS.trans mem.symm
        have full (e : ℕ) (he : e∈d::rest) : ∃ z,z<p ∧ z*e=m := by
          obtain ⟨z,_,zp,zS⟩ := exists_ e he;exact ⟨z,zp,only_ zS⟩
        have div := list_lcm_dvd (ds:=d::rest) (m:=m) (fun e he => by
          obtain ⟨z,_,eq⟩ := full e he;rw [←eq];exact dvd_mul_left ..)
        have mm : 0 < m := Nat.mul_pos tn (pos d (by simp))
        have lim := Nat.le_of_dvd mm div
        rw [show (0:ℕ)+1=1 by decide,searchCover]
        unfold lastFits
        apply List.all_eq_true.mpr;intro e he
        obtain ⟨z,zp,eq⟩ := full e he
        exact decide_eq_true ((lim.trans_eq eq.symm).trans (Nat.mul_le_mul_right e (by omega : z ≤ p-1)))
    | succ k =>
      cases ds with
      | nil => rfl
      | cons d ds =>
        obtain ⟨z,zn,zp,mem⟩ := exists_ d (by simp)
        let m := z*d
        let rest := ds.filter (fun e => !(serves p m e))
        have smaller : (S.erase m).card ≤ k+1 := by rw [card_erase_of_mem mem];omega
        have recur := ih (S:=S.erase m) (ds:=rest) smaller (fun e he => pos e (List.mem_cons_of_mem _ (List.mem_filter.mp he).1)) (by
          intro e he
          obtain ⟨em,skip⟩ := List.mem_filter.mp he
          have eh := List.mem_cons_of_mem d em
          obtain ⟨w,wn,wp,ws⟩ := exists_ e eh
          refine ⟨w,wn,wp,mem_erase.mpr ⟨?_,ws⟩⟩
          intro eq
          have pay : serves p m e=true := by
            rw [←eq];apply decide_eq_true
            exact ⟨dvd_mul_left ..,by simpa [Nat.mul_div_cancel _ (pos e eh)] using wp⟩
          simp only [pay,Bool.not_true,Bool.false_eq_true] at skip)
        change (List.range (p-1)).any _=true
        apply List.any_eq_true.mpr
        refine ⟨z-1,List.mem_range.mpr (by omega),?_⟩
        simpa only [show z-1+1=z by omega] using recur

theorem cover_test {p A j b : ℕ} {ds : List ℕ} (cap : p ≤ b) (steps : ∀ d∈ds,d∈Icc 1 A)
    (no : searchCover b j ds=false) : ¬StepCover p A j := by
  rintro ⟨S,s,_,cover⟩
  have yes := search_cover_complete (p:=b) s (fun d hd => (mem_Icc.mp (steps d hd)).1) (fun d hd => by
    obtain ⟨t,tt,m⟩ := cover d (steps d hd);obtain ⟨tn,tp⟩ := mem_Icc.mp tt
    exact ⟨t,tn,by omega,m⟩)
  rw [no] at yes;contradiction

theorem cover_lcm_bound {p A : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ A) (cov : StepCover p A 3) :
    Nat.lcmUpto A ≤ ((p-1)*A)^3 := by
  obtain ⟨S,size,small,cover⟩ := cov
  have d : Nat.lcmUpto A ∣ ∏ m∈S,m := by
    apply Finset.lcm_dvd;intro e he;obtain ⟨t,_,tm⟩ := cover e he
    exact (dvd_mul_left e t).trans (dvd_prod_of_mem id tm)
  have pos := Finset.prod_pos (f:=id) (fun m hm => (mem_Icc.mp (small m hm)).1)
  have grow : 0 < (p-1)*A := Nat.mul_pos (by omega) ha
  calc
    _ ≤ ∏ m∈S,m := Nat.le_of_dvd pos d
    _ ≤ ∏ _m∈S,((p-1)*A) := Finset.prod_le_prod' (fun m hm => (mem_Icc.mp (small m hm)).2)
    _ = ((p-1)*A)^S.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right grow size

private theorem smallA : searchCover 53 3 [1,3,5,7,8,9,10,11,12,13]=false := by decide +kernel
private theorem smallB : searchCover 67 3 [9,10,11,12,13,14,15,16,17]=false := by decide +kernel

theorem no_small_cover {p A : ℕ} (low : 13 ≤ A) (high : p ≤ 53) : ¬StepCover p A 3 := by
  apply cover_test high _ smallA
  intro d hd;simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem no_middle_cover {p A : ℕ} (low : 17 ≤ A) (high : p ≤ 67) : ¬StepCover p A 3 := by
  apply cover_test high _ smallB
  intro d hd;simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem medium_numbers : ∀ q : Fin 256,71 ≤ q.val → q.val.Prime →
    ((q.val-1)*((q.val-1)/3))^3 < Nat.lcmUpto ((q.val-1)/3) := by decide +kernel

theorem no_medium_cover {p : ℕ} (prime : p.Prime) (low : 71 ≤ p) (high : p < 256) :
    ¬StepCover p ((p-1)/3) 3 := by
  intro cov;have number := medium_numbers ⟨p,high⟩ low prime
  have small := cover_lcm_bound prime.two_le (by omega) cov
  change ((p-1)*((p-1)/3))^3 < Nat.lcmUpto ((p-1)/3) at number;omega

#print axioms no_small_cover
#print axioms no_middle_cover
#print axioms no_medium_cover
end Erdos142PrimeRigidity
