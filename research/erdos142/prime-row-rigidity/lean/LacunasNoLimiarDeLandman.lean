import GradeInicialPar

/-! The upper-bound induction in Landman, Robertson and Culver, §3, II(i),
in the form needed for simultaneous prefix optimization. -/
namespace Erdos142MixedThreshold
open Finset Erdos142Seven Erdos142TernaryAssembly
set_option maxHeartbeats 2500000

noncomputable def gaps (A : Set ℕ) (a b : ℕ) : Finset ℕ := by classical exact (Icc a b).filter (·∉A)

theorem in_gap {A : Set ℕ} {a b x : ℕ} : x∈gaps A a b ↔ a≤x ∧ x≤b ∧ x∉A := by
  classical
  simp only [gaps,mem_filter,mem_Icc,and_assoc]

theorem required {m r : ℕ} (hm : 0 < m) {A : Set ℕ} (safe : A.IsAPOfLengthFree (m+1:ℕ))
    (units : ∀ d,0 < d → d≤r → d.Coprime m) (a : ℕ) : r≤(gaps A a (a+r*m)).card := by
  classical
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    by_cases z : r=0
    · simp [z]
    have rp : 0 < r := by omega
    let K := gaps A a (a+r*m)
    let M := (Icc 1 (r-1)).image (fun i : ℕ => a+i*m)
    by_contra! small
    have size : K.card < r := small
    have markers : M⊆K := by
      intro x hx
      obtain ⟨i,limits,eq⟩ := mem_image.mp hx
      obtain ⟨i1,ir⟩ := mem_Icc.mp limits
      change a+i*m=x at eq
      let L := gaps A a x
      let R := gaps A x (a+r*m)
      have endEq : x+(r-i)*m=a+r*m := by
        have e := congrArg (·*m) (show i+(r-i)=r by omega)
        simp only [Nat.add_mul] at e
        omega
      have reach := Nat.mul_le_mul_right m (show i≤r by omega)
      have ll : i≤L.card := by
        dsimp [L]; rw [←eq]
        exact ih i (by omega) (fun d hd di => units d hd (by omega)) a
      have rr : r-i≤R.card := by
        dsimp [R]; rw [←endEq]
        exact ih (r-i) (by omega) (fun d hd di => units d hd (by omega)) x
      by_contra missing
      have dis : Disjoint L R := by
        apply disjoint_left.mpr
        intro y yl yr
        obtain ⟨l,yx,absent⟩ := in_gap.mp yl
        obtain ⟨xy,r',_⟩ := in_gap.mp yr
        have same : y=x := by omega
        exact missing (same ▸ in_gap.mpr ⟨l,r',absent⟩)
      have unionFits : L∪R⊆K := by
        intro y hy
        rcases mem_union.mp hy with left|right
        · obtain ⟨l,v,absent⟩ := in_gap.mp left
          exact in_gap.mpr ⟨l,by omega,absent⟩
        · obtain ⟨v,h',absent⟩ := in_gap.mp right
          exact in_gap.mpr ⟨by omega,h',absent⟩
      have countNew := card_le_card unionFits
      rw [card_union_of_disjoint dis] at countNew
      omega
    have many : M.card=r-1 := by
      dsimp [M]; rw [card_image_of_injOn]
      · simp
      · intro i _ j _ eq
        change a+i*m=a+j*m at eq
        exact Nat.eq_of_mul_eq_mul_right hm (by omega)
    have identical : M=K := eq_of_subset_of_card_le markers (by omega)
    apply (free_iff (show 1 < m+1 by omega) _).mp safe a r rp
    intro i lim
    by_contra absent
    have reach := Nat.mul_le_mul_right r (show i ≤ m by omega)
    rw [Nat.mul_comm m r] at reach
    have mark : a+i*r∈K := in_gap.mpr ⟨by omega,by omega,absent⟩
    rw [←identical] at mark
    obtain ⟨j,ej,eq⟩ := mem_image.mp mark
    obtain ⟨j1,jr⟩ := mem_Icc.mp ej
    change a+j*m=a+i*r at eq
    have div : r∣j*m := ⟨i,by rw [Nat.mul_comm r i]; omega⟩
    have dj := (units r rp le_rfl).dvd_of_dvd_mul_right div
    have bound := Nat.le_of_dvd j1 dj
    omega

#print axioms required
end Erdos142MixedThreshold
