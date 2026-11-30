import ColoracaoDeBlocos101

namespace Erdos142Packed
open Erdos142Reduction

/-- Twenty-five independently reducible equalities on consecutive nonzero steps. -/
def collision25 (n p : ℕ) (s : Sheet) (start : ℕ) : Prop :=
  ∀ i : Fin 25,collision n p s ((start+i.val:ℕ):G)=0

instance (n p : ℕ) (s : Sheet) (start : ℕ) : Decidable (collision25 n p s start) := by
  unfold collision25;infer_instance

theorem collision_all {n p : ℕ} {s : Sheet} (a : collision25 n p s 1)
    (b : collision25 n p s 26) (c : collision25 n p s 51) (d : collision25 n p s 76) :
    ∀ r : G,r≠0 → collision n p s r=0 := by
  intro r nz
  have bound:=ZMod.val_lt r
  have pos : 0<r.val := by
    by_contra! h
    have z : r.val=0 := by omega
    exact nz (by rw [←ZMod.natCast_zmod_val r,z];rfl)
  have slice (start : ℕ) (ok : collision25 n p s start) (lo : start≤r.val)
      (hi : r.val<start+25) : collision n p s r=0 := by
    have h:=ok ⟨r.val-start,by omega⟩
    simpa only [show start+(r.val-start)=r.val by omega,ZMod.natCast_zmod_val] using h
  by_cases first : r.val<26
  · exact slice 1 a (by omega) (by omega)
  by_cases second : r.val<51
  · exact slice 26 b (by omega) (by omega)
  by_cases third : r.val<76
  · exact slice 51 c (by omega) (by omega)
  exact slice 76 d (by omega) (by change r.val<101;exact bound)

#print axioms collision_all
end Erdos142Packed
