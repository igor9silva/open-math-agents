import OrcamentoNasDuasBordas

/-! Matchings at different steps give an integer incidence condition on
the same two fringes. Multiplicity counts distinct possible steps. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2700000

def supports (p d : ℕ) (z : ℕ×ℕ) : Prop :=
  z.1<z.2 ∧ z.1%d=z.2%d ∧ z.2≤p*d+z.1
instance (p d : ℕ) (z : ℕ×ℕ) : Decidable (supports p d z) := by unfold supports;infer_instance

def multiplicity (p j S : ℕ) (z : ℕ×ℕ) :=
  ((range (S-j)).filter (fun i => supports p (p-(j+1+i)) z)).card

def outerPairs (p j S : ℕ) (H : Finset ℕ) :=
  leftF ((S-1)*p+j) H ×ˢ rightF (p*(p-S)) H

theorem swap_counts (p j S : ℕ) (Z : Finset (ℕ×ℕ)) :
    (∑ z∈Z,multiplicity p j S z)=
    ∑ i∈range (S-j),(Z.filter (supports p (p-(j+1+i)))).card := by
  classical
  simp only [multiplicity,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

theorem match_one_layer {p j S : ℕ} (off : 0<j) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*(p-1)+j) H)
    (budget : H.card≤p+j-2) (i : ℕ) (hi : i<S-j)
    (step : HitsStep p (p-(j+1+i)) (p*(p-1)+j) H) :
    i+1≤((outerPairs p j S H).filter (supports p (p-(j+1+i)))).card := by
  classical
  let s:=j+1+i
  let d:=p-s
  let b:=j+i
  have sS : s≤S := by dsimp [s];omega
  have dp : 0<d := by dsimp [d];omega
  have rows : p=d+b+1 := by dsimp [d,s,b];omega
  have identity : p*d+(b*p+j)=p*(p-1)+j := by
    rw [show p-1=d+b by omega,Nat.mul_add,Nat.mul_comm p b];omega
  have first : b*p+j≤(S-1)*p+j := by
    have h:=Nat.mul_le_mul_right p (show b≤S-1 by dsimp [s,b] at *;omega)
    omega
  have second : p*(p-S)≤p*d := Nat.mul_le_mul_left p (by dsimp [d];omega)
  have short : b*p+j≤p*d := by omega
  obtain ⟨M,left,_⟩:=offset_matching dp off rows short H
    (identity.symm ▸ unit) (identity.symm ▸ step) budget
  let pair (c : M.keys) := (M.left c,M.right c)
  have inj : Function.Injective pair := fun _ _ eq => M.inj_left (congrArg Prod.fst eq)
  have sub : (univ : Finset M.keys).image pair⊆(outerPairs p j S H).filter (supports p d) := by
    intro z hz
    obtain ⟨c,_,rfl⟩:=mem_image.mp hz
    obtain ⟨xl,yr,_,rem,rem',bound⟩:=M.valid c
    obtain ⟨xh,xx⟩:=mem_filter.mp xl
    obtain ⟨yh,yy⟩:=mem_filter.mp yr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨xh,by dsimp only [pair];omega⟩,
      mem_filter.mpr ⟨yh,by dsimp only [pair];omega⟩⟩,by exact ⟨by dsimp [pair];omega,rem.trans rem'.symm,bound⟩⟩
  have cap:=card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at cap
  have l:=unit_blocks (b:=b) (a:=0) (by omega : 0<p) H unit (by rw [←identity];omega)
  have ls : H.filter (fun x => 0≤x ∧ x<0+b*p)⊆leftF (b*p+j) H := by
    intro x hx;have h:=mem_filter.mp hx;exact mem_filter.mpr ⟨h.1,by omega⟩
  have baseline:=l.trans (card_le_card ls)
  change i+1≤((outerPairs p j S H).filter (supports p d)).card
  dsimp only [b] at left baseline
  omega

theorem collective_on_band {p j S : ℕ} (off : 0<j) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*(p-1)+j) H)
    (band : ∀ i<S-j,HitsStep p (p-(j+1+i)) (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (S-j)*(S-j+1)≤2*∑ z∈outerPairs p j S H,multiplicity p j S z := by
  rw [swap_counts]
  have lower:=sum_le_sum (s:=range (S-j))
    (fun i hi => match_one_layer off sp room H unit budget i (mem_range.mp hi) (band i (mem_range.mp hi)))
  have tri (n : ℕ) : 2*(∑ i∈range n,(i+1))=n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ];nlinarith [ih]
  rw [←tri (S-j)]
  exact Nat.mul_le_mul_left 2 lower

theorem collective_incidence {p j S : ℕ} (off : 0<j) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H : Finset ℕ)
    (all_ : ∀ d,0<d→HitsStep p d (p*(p-1)+j) H) (budget : H.card≤p+j-2) :
    (S-j)*(S-j+1)≤2*∑ z∈outerPairs p j S H,multiplicity p j S z :=
  collective_on_band off sp room H (all_ 1 (by decide)) (fun i hi => all_ _ (by omega)) budget

#print axioms collective_on_band
#print axioms collective_incidence
end Erdos142StepFringes
