import PadroesDosOtimosPequenos
import FechoFinitoDaDiagonal
import FormaDasColoracoesExtremais

/-! Completeness of the finite lists at the last colorable length. A clean
interval of rows supplies a structured set. Every other pair of surplus
positions has a separation certificate using APs and listed complements. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142DomainProof Erdos142MissingSites Erdos142CompositeFinite
open Erdos142PrimeRigidity Erdos142Composite Erdos142Diagonal Erdos142CompositeExtremal
set_option maxHeartbeats 2900000

def Classified (p : ℕ) : Prop := ∀ H : Finset ℕ,H⊆Icc 1 (p*(p+1)+2) →
    hits (p+2) (p*(p+1)+2) H → H.card=p+1 → ∃ l∈known p,H⊆l.toFinset

theorem short_rectangle {p : ℕ} (hp : 1≤p) : (p-1)*(p+2)+4=p*(p+1)+2 := by
  have eqn:=rectangle hp
  omega

theorem classify_by_placements {p A : ℕ} {cases : List (ℕ×ℕ)} (p5 : 5≤p)
    (cover : ∀ a b : Fin p,a.val≤b.val → checkedPlacement p A cases a.val b.val=true)
    (checked : ∀ v∈cases,¬possible (p+2) (p*(p+1)+2) (known p) (family (p+2) (p-1) 4 v.1 v.2))
    (long : ∀ {H : Finset ℕ} {u : ℕ} {c : ℕ → ℕ},u+A≤p-1 →
      H⊆Icc 1 (p*(p+1)+2) → hits (p+2) (p*(p+1)+2) H → H.card=p+1 →
      SingletonRun (p+2) u A H c → ∃ l∈known p,H⊆l.toFinset) : Classified p := by
  intro H fit hit size
  by_contra absent
  have bad (ls : List ℕ) (mem : ls∈known p) : ¬H⊆ls.toFinset := fun sub => absent ⟨ls,mem,sub⟩
  have rect:=short_rectangle (p:=p) (by omega)
  have fitted : H⊆Icc 1 ((p-1)*(p+2)+4) := rect ▸ fit
  have meets : hits (p+2) ((p-1)*(p+2)+4) H := rect ▸ hit
  obtain ⟨a,b,ab,br,quota⟩:=allocate (p:=p+2) (by omega) (by omega) fitted meets (by omega)
  have test:=cover ⟨a,by omega⟩ ⟨b,by omega⟩ ab
  rcases Bool.or_eq_true_iff.mp test with clean | finite
  · obtain ⟨u,_,yes⟩:=List.any_eq_true.mp clean
    obtain ⟨within,ca,cb⟩:=(of_decide_eq_true yes : Clean p A a b u)
    have one (i : ℕ) (hi : i<A) : (rowHoles (p+2) (u+i) H).card=1 := by
      apply unmarked_single (p:=p+2) (by omega) (Nat.le_add_right ((p-1)*(p+2)) 4) meets quota
      all_goals omega
    obtain ⟨c,run⟩:=singleton_run_choice one
    exact absent (long within fit hit size run)
  · have mem : (a,b)∈cases := List.contains_iff_mem.mp finite
    obtain ⟨xs,choice,cov⟩:=family_choice (by omega) (by omega) (by omega) (by omega) fitted meets ab br quota
    exact checked _ mem ⟨xs,choice,separates_of_bad fit hit cov bad⟩

theorem short_slope {p u A s d : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (prime : p.Prime) (p5 : 5≤p)
    (within : u+A≤p-1) (hit : hits (p+2) (p*(p+1)+2) H) (run : SingletonRun (p+2) u A H c)
    (sp : 0<s) (sq : p+2 ≤ s*(s+1)) (long : 2*s+1≤A) (spread : p+2≤4*(A-1))
    (factor : d∣p+2) (d1 : 1<d) (dA : d≤A) : ∀ i,i<A → c i+2*i=c 0 := by
  have room : (u+A)*(p+2)≤p*(p+1)+2 := by
    rw [←short_rectangle (by omega : 1≤p)]
    exact (Nat.mul_le_mul_right (p+2) within).trans (Nat.le_add_right _ _)
  exact composite_trace ((prime.odd_of_ne_two (by omega)).add_even (by decide : Even 2))
    (by omega) room hit run sp sq long spread factor d1 dA

theorem template_finset (p c j : ℕ) : (template p c j).toFinset=pattern p c j := by
  ext x
  simp [template,pattern,lineSites]

theorem listed_long_run {p u A : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (prime : p.Prime)
    (hp : 19≤p) (Ap : 0<A) (half : 2*A≤p) (fit : H⊆Icc 1 (p*(p+1)+2))
    (hit : hits (p+2) (p*(p+1)+2) H) (budget : H.card≤p+1)
    (run : SingletonRun (p+2) u A H c) (slope : ∀ i,i<A → c i+2*i=c 0)
    (noCover : ¬StepCover p A 3) : ∃ l∈known p,H⊆l.toFinset := by
  have seed : Chain H (u*(p+2)+c 0) p A := by
    intro i hi
    have mem:=run_site run hi
    have sl:=slope i hi
    have val : (u+i)*(p+2)+c i=u*(p+2)+c 0+i*p := by
      rw [Nat.add_mul,Nat.mul_add i p 2,Nat.mul_comm i 2];omega
    simpa only [val] using mem
  obtain ⟨a,B,m,_,extent,_,chain,lf,rf⟩:=extend_chain fit prime.pos Ap seed
  have eqn:=short_rectangle (p:=p) (by omega)
  obtain ⟨small,far⟩:=ends_in_rectangle prime (by omega) (by omega) Ap half (by omega) fit hit budget chain lf rf noCover
  obtain ⟨col,box,j,jp,form⟩:=shape_of_long_chain prime hp fit hit budget small far chain lf rf
  exact ⟨template p col j,listed_template box jp,(form.trans (template_finset ..).symm).le⟩

#print axioms classify_by_placements
#print axioms listed_long_run
end Erdos142OptimizerSearch
