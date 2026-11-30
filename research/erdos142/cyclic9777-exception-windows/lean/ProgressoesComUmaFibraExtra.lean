import UmaExcecaoEmTresCores
import Mathlib.Tactic.LinearCombination

/-! A four-term progression in K × ZMod 3 can have zero step in one
coordinate. This criterion accounts for both possibilities in every field
of characteristic different from two and three. -/
namespace ThreeColourException
namespace FieldProgression
variable {K : Type*} [Field K]

def Line (a b d f : K) : Prop :=
  ∃ q : K, q≠0 ∧ b=a+q ∧ d=a+2*q ∧ f=a+3*q

def LowFree (D : Set K) : Prop :=
  ∀ a q : K, q≠0 → a∈D → a+q∈D → a+2*q∈D → a+3*q∈D → False

def LiftFree (S : K → C → Prop) : Prop :=
  ∀ (a q : K) (v t : C), (q≠0 ∨ t≠0) →
    ¬(S a v ∧ S (a+q) (v+t) ∧ S (a+2*q) (v+2*t) ∧ S (a+3*q) (v+3*t))

private theorem backwards {a b d f : K} : Line a b d f → Line f d b a := by
  rintro ⟨q,nz,rfl,rfl,rfl⟩
  exact ⟨-q,neg_ne_zero.mpr nz,by ring,by ring,by ring⟩

private theorem different (h2 : (2:K)≠0) (h3 : (3:K)≠0) {a b d f : K} :
    Line a b d f → a≠b ∧ a≠d ∧ a≠f ∧ b≠d ∧ b≠f ∧ d≠f := by
  rintro ⟨q,nz,rfl,rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro eq
  · apply nz; linear_combination -eq
  · apply mul_ne_zero h2 nz; linear_combination -eq
  · apply mul_ne_zero h3 nz; linear_combination -eq
  · apply nz; linear_combination -eq
  · apply mul_ne_zero h2 nz; linear_combination -eq
  · apply nz; linear_combination -eq

theorem lift_iff (D : Set K) (hole : K → C) (x : K) (c : C)
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (safe : LowFree D) (outside : x∉D) :
    LiftFree (site D hole x c) ↔
    (∀ q : K, q≠0 → x+q∈D → x+2*q∈D → x+3*q∈D → hole (x+3*q)=c) ∧
    (∀ q : K, q≠0 → x-q∈D → x+q∈D → x+2*q∈D →
      hole (x-q)≠2*c-hole (x+q) ∧ hole (x-q)≠hole (x+2*q) ∧ 2*c-hole (x+q)≠hole (x+2*q)) := by
  let S:=site D hole x c
  have low : ∀ {a b d f : K}, Line a b d f → a∈D → b∈D → d∈D → f∈D → False := by
    rintro a b d f ⟨q,nz,rfl,rfl,rfl⟩
    exact safe a q nz
  have nonvertical : LiftFree S ↔ ∀ a b d f, Line a b d f → Blocks (S a) (S b) (S d) (S f) := by
    constructor
    · rintro accepted a b d f ⟨q,nz,rfl,rfl,rfl⟩ v t
      exact accepted a q v t (Or.inl nz)
    · intro accepted a q v t nz run
      by_cases hq : q=0
      · subst q
        have ht : t≠0 := nz.resolve_left (fun h => h rfl)
        simp only [mul_zero,add_zero] at run
        exact vertical D hole x c outside a v t ht ⟨run.1,run.2.1,run.2.2.1⟩
      exact accepted _ _ _ _ ⟨q,hq,rfl,rfl,rfl⟩ v t run
  rw [show LiftFree (site D hole x c)=LiftFree S from rfl, nonvertical]
  change (∀ a b d f, Line a b d f →
    Blocks (site D hole x c a) (site D hole x c b) (site D hole x c d) (site D hole x c f)) ↔ _
  rw [all_lines_iff D hole x c Line outside backwards (different h2 h3) low]
  constructor
  · rintro ⟨ends,middle⟩
    refine ⟨fun q nz => ends _ _ _ ⟨q,nz,rfl,rfl,rfl⟩,fun q nz => ?_⟩
    exact middle (x-q) (x+q) (x+2*q) ⟨q,nz,by ring,by ring,by ring⟩
  · rintro ⟨ends,middle⟩
    constructor
    · rintro b d f ⟨q,nz,rfl,rfl,rfl⟩
      exact ends q nz
    · rintro a d f ⟨q,nz,xval,rfl,rfl⟩
      have r0 : x-q=a := by rw [xval]; ring
      have r2 : x+q=a+2*q := by rw [xval]; ring
      have r3 : x+2*q=a+3*q := by rw [xval]; ring
      simpa only [r0,r2,r3] using middle q nz

#print axioms lift_iff
end FieldProgression
end ThreeColourException
