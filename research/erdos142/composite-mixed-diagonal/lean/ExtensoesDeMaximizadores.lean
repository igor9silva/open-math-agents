import MalhaDeMaximizadoresEmLacunas

/-! At a unit increase in both endpoint and maximum, every maximizer
on the longer interval contains the new endpoint. Erasing it preserves
optimality. This identifies exactly how many old optima extend. -/
namespace Erdos142OrderedSites
open Finset Erdos142Seven
set_option maxHeartbeats 1500000

theorem erasing_new_endpoint {k n : ℕ} (hk : 1 < k) (rise : r k (n+1)=r k n+1) :
    let restrictions:=(largestFreeSets k (n+1)).image (fun S => S.erase (n+1))
    restrictions⊆largestFreeSets k n ∧ restrictions.card=(largestFreeSets k (n+1)).card := by
  classical
  have included {S : Finset ℕ} (s : S∈largestFreeSets k (n+1)) : n+1∈S := by
    obtain ⟨fit,free,sz⟩:=mem_largestFreeSets.mp s
    by_contra absent
    have fit' : S⊆Icc 1 n := by
      intro x hx
      obtain ⟨x1,cap⟩:=mem_Icc.mp (fit hx)
      have ne : x≠n+1 := fun eq=>absent (eq ▸ hx)
      exact mem_Icc.mpr ⟨x1,by omega⟩
    have max_:=ProgressionProduct.card_le_maxCard fit' free
    change S.card ≤ r k n at max_
    omega
  constructor
  · intro F mem
    obtain ⟨S,s,rfl⟩:=mem_image.mp mem
    obtain ⟨fit,free,sz⟩:=mem_largestFreeSets.mp s
    apply mem_largestFreeSets.mpr
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨ne,h⟩:=mem_erase.mp hx
      have ends:=mem_Icc.mp (fit h)
      exact mem_Icc.mpr ⟨ends.1,by omega⟩
    · apply (free_iff hk _).mpr
      intro a d dp path
      exact (free_iff hk _).mp free a d dp (fun i ik => (mem_erase.mp (path i ik)).2)
    · have size:=card_erase_add_one (included s)
      omega
  · apply card_image_of_injOn
    intro S s T t eq
    calc S=insert (n+1) (S.erase (n+1)) := (insert_erase (included s)).symm
         _=insert (n+1) (T.erase (n+1)) := congrArg (insert (n+1)) eq
         _=T := insert_erase (included t)

theorem one_optimizer_lost {k n : ℕ} (hk : 1 < k) (rise : r k (n+1)=r k n+1)
    (count : (largestFreeSets k n).card=(largestFreeSets k (n+1)).card+1) :
    (largestFreeSets k n\(largestFreeSets k (n+1)).image (fun S => S.erase (n+1))).card=1 := by
  obtain ⟨sub,sz⟩:=erasing_new_endpoint hk rise
  have total:=card_sdiff_add_card_eq_card sub
  omega

#print axioms one_optimizer_lost
end Erdos142OrderedSites
