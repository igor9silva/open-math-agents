import Sombra30101

/-! Affine transfer and induction on the number of deleted positions. -/
namespace Erdos142DistanceTransfer
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142Moments
  Erdos142Rigidity Erdos142ThirtyShadow
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def Stable (h : ℕ) (D : Finset G) := ∀ A : Finset G, Free A →
  (D \ A).card≤h → (A \ D).card≤h

theorem transfer {h : ℕ} (per_class : ∀ i, Stable h (representative i))
    {D : Finset G} (known : D∈family univ) : Stable h D := by
  obtain ⟨i,_,u,v,hu,rfl⟩ := mem_family.mp known
  let e : G ≃ G := (Equiv.mulLeft₀ u hu).trans (Equiv.addRight v)
  have affine (S : Finset G) : S.map e.toEmbedding=image S u v := map_eq_image _ _
  intro A free loss
  let B := A.map e.symm.toEmbedding
  have back : B.map e.toEmbedding=A := by simp [B,map_map]
  have goodB : Free B := reflects hu (by rwa [←affine,back])
  have count (S T : Finset G) : ((S.map e.toEmbedding) \ (T.map e.toEmbedding)).card=(S \ T).card := by
    rw [←map_sdiff,card_map]
  have spent := count (representative i) B
  have gained := count B (representative i)
  rw [back,affine] at spent gained
  rw [gained]
  exact per_class i B goodB (spent ▸ loss)

theorem loss_at_least_two {D A : Finset G} (known : D∈family univ) (free : Free A)
    (large : 32≤A.card) : 2≤(D \ A).card := by
  have bound := intersection_bound known free (by omega) (fun h => by have := known_size h; omega)
  have total := card_sdiff_add_card_inter D A
  rw [inter_comm D A,known_size known] at total
  omega

theorem next {h : ℕ} {D A : Finset G} (known : D∈family univ) (free : Free A)
    (large : 32≤A.card) (prior : h≤(D \ A).card) (stability : Stable h D) :
    h+1≤(D \ A).card := by
  by_contra! failed
  have extra := stability A free (by omega)
  have gap := card_sub_card_eq D A
  rw [known_size known] at gap
  omega

theorem overlap {D A : Finset G} {h : ℕ} (known : D∈family univ)
    (loss : h≤(D \ A).card) : (A∩D).card≤31-h := by
  have total := card_sdiff_add_card_inter D A
  rw [inter_comm D A,known_size known] at total
  omega

#print axioms transfer
#print axioms next
end Erdos142DistanceTransfer
