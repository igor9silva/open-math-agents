import IncidenciasEntreAsBordas

/-! A pair supports at most two distinct prime directions exceeding p/2.
Consequently the weighted demand from such directions requires many
distinct pairs, even for transversals meeting only the chosen directions. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2400000

def activeDirections (p : ℕ) (D : Finset ℕ) (z : ℕ×ℕ) :=
  D.filter (fun d => supports p d z)

def usedPairs (p : ℕ) (D : Finset ℕ) (Z : Finset (ℕ×ℕ)) :=
  Z.filter (fun z => (activeDirections p D z).Nonempty)

theorem sum_degree_bound (p k : ℕ) (D : Finset ℕ) (Z : Finset (ℕ×ℕ))
    (overlap : ∀ z∈Z,(activeDirections p D z).card≤k) :
    (∑ d∈D,(Z.filter (supports p d)).card)≤k*(usedPairs p D Z).card := by
  classical
  have swap : (∑ d∈D,(Z.filter (supports p d)).card) =
      ∑ z∈Z,(activeDirections p D z).card := by
    simp only [activeDirections,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  calc
    (∑ d∈D,(Z.filter (supports p d)).card) = ∑ z∈Z,(activeDirections p D z).card := swap
    _ ≤ ∑ z∈Z,if (activeDirections p D z).Nonempty then k else 0 := by
      apply sum_le_sum
      intro z hz
      by_cases h : (activeDirections p D z).Nonempty
      · simpa [h] using overlap z hz
      · simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by rw [←sum_filter];simp [usedPairs,Nat.mul_comm]

theorem demand_for_distinct_pairs {p j S k : ℕ} (off : 0<j) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H D : Finset ℕ)
    (range_ : ∀ d∈D,p-S≤d ∧ d+j<p)
    (unit : HitsStep p 1 (p*(p-1)+j) H) (hits : ∀ d∈D,HitsStep p d (p*(p-1)+j) H)
    (budget : H.card≤p+j-2)
    (overlap : ∀ z∈outerPairs p j S H,(activeDirections p D z).card≤k) :
    (∑ d∈D,(p-j-d))≤k*(usedPairs p D (outerPairs p j S H)).card := by
  classical
  let Z:=outerPairs p j S H
  have one (d : ℕ) (hd : d∈D) : p-j-d≤(Z.filter (supports p d)).card := by
    obtain ⟨floor_,top⟩:=range_ d hd
    let i:=p-j-d-1
    have small : i<S-j := by dsimp [i];omega
    have recover : p-(j+1+i)=d := by dsimp [i];omega
    have step : HitsStep p (p-(j+1+i)) (p*(p-1)+j) H := recover.symm ▸ hits d hd
    have layer:=match_one_layer off sp room H unit budget i small step
    rw [recover] at layer
    have eq : i+1=p-j-d := by dsimp [i];omega
    simpa only [eq,Z] using layer
  exact (sum_le_sum one).trans (sum_degree_bound p k D Z overlap)


theorem two_prime_directions {p d e : ℕ} {z : ℕ×ℕ} (pd : d.Prime) (pe : e.Prime)
    (different : d≠e) (large : p<2*e) (first : supports p d z) (second : supports p e z) :
    z.2-z.1=d*e := by
  obtain ⟨lt,eq,cap⟩:=first
  have divd:=(Nat.modEq_iff_dvd' lt.le).mp eq
  have dive:=(Nat.modEq_iff_dvd' lt.le).mp second.2.1
  obtain ⟨q,hq⟩:=divd
  have qpos : 0<q := by
    by_contra! h
    have zq : q=0 := by omega
    rw [zq,Nat.mul_zero] at hq;omega
  have qle : q≤p := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ pd.pos
    rw [←hq,Nat.mul_comm d p];omega
  rw [hq] at dive
  have eqdiv : e∣q := (pe.dvd_or_dvd dive).resolve_left (by
    intro h;rcases (Nat.dvd_prime pd).mp h with one|same
    · exact pe.ne_one one
    · exact different same.symm)
  obtain ⟨k,hk⟩:=eqdiv
  have kl : 1≤k := by
    by_contra! h
    have zk : k=0 := by omega
    rw [zk,Nat.mul_zero] at hk;omega
  have ku : k<2 := by
    by_contra! h
    have h':=Nat.mul_le_mul_left e h
    rw [←hk,Nat.mul_comm e 2] at h';omega
  have ko : k=1 := by omega
  rw [ko,Nat.mul_one] at hk
  rw [hq,hk]

theorem prime_pair_overlap {p : ℕ} (D : Finset ℕ) (prime : ∀ d∈D,d.Prime ∧ p<2*d)
    (z : ℕ×ℕ) : (activeDirections p D z).card≤2 := by
  by_contra! high
  obtain ⟨d,e,f,hd,he,hf,de,df,ef⟩:=two_lt_card_iff.mp high
  obtain ⟨md,sd⟩:=mem_filter.mp hd
  obtain ⟨me,se⟩:=mem_filter.mp he
  obtain ⟨mf,sf⟩:=mem_filter.mp hf
  have eq:=two_prime_directions (prime d md).1 (prime e me).1 de (prime e me).2 sd se
  have divides:=(Nat.modEq_iff_dvd' sf.1.le).mp sf.2.1
  rw [eq] at divides
  rcases (prime f mf).1.dvd_or_dvd divides with fd|fe
  · exact df (((Nat.dvd_prime (prime d md).1).mp fd).resolve_left (prime f mf).1.ne_one).symm
  · exact ef (((Nat.dvd_prime (prime e me).1).mp fe).resolve_left (prime f mf).1.ne_one).symm

theorem distinct_prime_pairs {p j S : ℕ} (off : 0<j) (sp : S<p)
    (room : (S-1)*p+j≤p*(p-S)) (H D : Finset ℕ)
    (range_ : ∀ d∈D,p-S≤d ∧ d+j<p) (prime : ∀ d∈D,d.Prime ∧ p<2*d)
    (unit : HitsStep p 1 (p*(p-1)+j) H) (hits : ∀ d∈D,HitsStep p d (p*(p-1)+j) H)
    (budget : H.card≤p+j-2) :
    (∑ d∈D,(p-j-d))≤2*(usedPairs p D (outerPairs p j S H)).card :=
  demand_for_distinct_pairs off sp room H D range_ unit hits budget
    (fun z _ => prime_pair_overlap D prime z)

#print axioms two_prime_directions
#print axioms distinct_prime_pairs
end Erdos142StepFringes
