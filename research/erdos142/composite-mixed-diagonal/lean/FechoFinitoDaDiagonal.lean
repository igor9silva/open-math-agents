import FamiliasDaDiagonalComposta
import DiagonalCompostaDesdeQuarentaUm
import LimitesDosTracosPequenos

/-! All placements of two surplus marks are covered either by a long
clean run, or by an AP certificate. The two routes have a common
hitting-set formulation, including the five-site tail. -/
namespace Erdos142CompositeFinite
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142MixedPlateau
open Erdos142DomainProof Erdos142Composite Erdos142Diagonal
set_option maxHeartbeats 2700000

theorem rectangle {p : ℕ} (hp : 1 ≤ p) : (p-1)*(p+2)+5=p*(p+1)+3 := by
  have eq:=congrArg (·*(p+2)) (Nat.sub_add_cancel hp)
  simp only [Nat.add_mul,Nat.one_mul] at eq
  nlinarith only [eq]

abbrev Clean (p A a b u : ℕ) : Prop :=
  u+A≤p-1 ∧ (a<u ∨ u+A≤a) ∧ (b<u ∨ u+A≤b)

def checkedPlacement (p A : ℕ) (cases : List (ℕ×ℕ)) (a b : ℕ) : Bool :=
  ([0,a+1,b+1].any (fun u => decide (Clean p A a b u))) || cases.contains (a,b)

theorem diagonal_by_placements {p A : ℕ} {cases : List (ℕ×ℕ)} (prime : p.Prime) (p5 : 5≤p)
    (cover : ∀ a b : Fin p,a.val ≤ b.val → checkedPlacement p A cases a.val b.val=true)
    (checked : ∀ v∈cases,¬survives (p+2) (p*(p+1)+3) (family (p+2) (p-1) 5 v.1 v.2))
    (forbid : ∀ {H : Finset ℕ} {u : ℕ} {c : ℕ → ℕ},u+A ≤ p-1 →
      H⊆Icc 1 (p*(p+1)+3) → hits (p+2) (p*(p+1)+3) H → H.card≤p+1 →
      SingletonRun (p+2) u A H c → False) :
    w₂ (p+2) (p+2)=p*(p+1)+3 := by
  refine le_antisymm ?_ (composite_diagonal_lower prime (by omega))
  have size := Nat.le_mul_of_pos_right p (by omega : 0<p+1)
  apply mixed_le_of_no_hit (by omega) (by omega)
  intro H fit hit few
  obtain ⟨K,HK,Kfit,Ksize⟩:=exists_subsuperset_card_eq fit (by omega : H.card≤p+1)
    (show p+1≤(Icc 1 (p*(p+1)+3)).card by simp;omega)
  have KH : hits (p+2) (p*(p+1)+3) K := by
    intro e good;obtain ⟨i,ik,m⟩ := hit e good;exact ⟨i,ik,HK m⟩
  have eqn:=rectangle (p:=p) (by omega)
  have fitted : K⊆Icc 1 ((p-1)*(p+2)+5) := eqn ▸ Kfit
  have meets : hits (p+2) ((p-1)*(p+2)+5) K := eqn ▸ KH
  obtain ⟨a,b,ab,br,quota⟩:=allocate (p:=p+2) (by omega) (by omega) fitted meets (by omega)
  have test:=cover ⟨a,by omega⟩ ⟨b,by omega⟩ ab
  rcases Bool.or_eq_true_iff.mp test with clean | finite
  · obtain ⟨u,_,yes⟩:=List.any_eq_true.mp clean
    obtain ⟨within,ca,cb⟩ := (of_decide_eq_true yes : Clean p A a b u)
    have one (i : ℕ) (hi : i<A) : (rowHoles (p+2) (u+i) K).card=1 := by
      apply unmarked_single (p:=p+2) (by omega) (Nat.le_add_right ((p-1)*(p+2)) 5) meets quota
      all_goals omega
    obtain ⟨c,run⟩:=singleton_run_choice one
    exact forbid within Kfit KH Ksize.le run
  · have mem : (a,b)∈cases := List.contains_iff_mem.mp finite
    apply checked _ mem
    rw [←eqn]
    exact family_covers (by omega) (by omega) (by omega) (by omega) fitted meets ab br quota

theorem clean_slope {p u A s d : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (prime : p.Prime) (p5 : 5≤p)
    (within : u+A≤p-1) (hit : hits (p+2) (p*(p+1)+3) H) (run : SingletonRun (p+2) u A H c)
    (sp : 0 < s) (sq : p+2 ≤ s*(s+1)) (long : 2*s+1 ≤ A) (spread : p+2 ≤ 4*(A-1))
    (factor : d∣p+2) (d1 : 1<d) (dA : d≤A) : ∀ i,i<A → c i+2*i=c 0 := by
  have room : (u+A)*(p+2) ≤ p*(p+1)+3 := by
    rw [←rectangle (by omega : 1 ≤ p)]
    exact (Nat.mul_le_mul_right (p+2) within).trans (Nat.le_add_right _ _)
  exact composite_trace ((prime.odd_of_ne_two (by omega)).add_even (by decide : Even 2))
    (by omega) room hit run sp sq long spread factor d1 dA

theorem slope_overflows {k u A : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (pos : 0<A) (wide : k≤2*(A-1))
    (run : SingletonRun k u A H c) (slope : ∀ i,i<A → c i+2*i=c 0) : False := by
  have left_ := (run.columns 0 pos).2
  have right_ := (run.columns (A-1) (by omega)).1
  have eq:=slope (A-1) (by omega)
  omega

theorem exclude_run {p u A : ℕ} {H : Finset ℕ} {c : ℕ → ℕ} (prime : p.Prime)
    (p5 : 5≤p) (Ap : 0<A) (half : 2*A≤p) (fit : H⊆Icc 1 (p*(p+1)+3))
    (hit : hits (p+2) (p*(p+1)+3) H) (budget : H.card≤p+1)
    (run : SingletonRun (p+2) u A H c) (slope : ∀ i,i<A → c i+2*i=c 0)
    (noCover : ¬StepCover p A 3) : False := by
  apply no_diagonal_chain prime p5 rfl Ap half fit hit budget _ noCover
  refine ⟨u*(p+2)+c 0,?_⟩
  intro i hi
  have mem:=run_site run hi
  have sl:=slope i hi
  have val : (u+i)*(p+2)+c i=u*(p+2)+c 0+i*p := by
    rw [Nat.add_mul,Nat.mul_add i p 2,Nat.mul_comm i 2];omega
  simpa only [val] using mem

#print axioms diagonal_by_placements
#print axioms clean_slope
#print axioms exclude_run
end Erdos142CompositeFinite
