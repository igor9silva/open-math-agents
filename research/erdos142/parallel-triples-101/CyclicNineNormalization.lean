import CyclicNineCore

/-! Relate the certified cases for one balanced orientation to arbitrary
finite subsets and every prescribed nonzero step. -/
namespace ParallelTriples.CyclicNine
open Finset ParallelTriples101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def pull (A : Finset G) (s t : G) := univ.filter fun x => s*x+t ∈ A

@[simp] theorem mem_pull {A : Finset G} {s t x : G} : x ∈ pull A s t ↔ s*x+t ∈ A := by simp [pull]

theorem image_pull (A : Finset G) {s : G} (nz : s≠0) (t : G) :
    (pull A s t).image (fun x => s*x+t) = A := by
  ext x
  constructor
  · intro hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact mem_pull.mp hy
  · intro hx
    have e : s*((x-t)/s)+t=x := by field_simp; ring
    exact mem_image.mpr ⟨(x-t)/s,mem_pull.mpr (by rw [e]; exact hx),e⟩

theorem card_pull (A : Finset G) {s : G} (nz : s≠0) (t : G) : (pull A s t).card=A.card := by
  have inj : Function.Injective (fun x : G => s*x+t) := by
    intro x y eq; exact mul_left_cancel₀ nz (add_right_cancel eq)
  calc (pull A s t).card = ((pull A s t).image (fun x => s*x+t)).card := (card_image_of_injective _ inj).symm
       _ = A.card := congrArg Finset.card (image_pull A nz t)

theorem free_pull {A : Finset G} (safe : Free A) {s : G} (nz : s≠0) (t : G) : Free (pull A s t) := by
  intro a d step
  rintro ⟨h0,h1,h2,h3⟩
  apply safe (s*a+t) (s*d) (mul_ne_zero nz step)
  refine ⟨mem_pull.mp h0,?_,?_,?_⟩
  · convert mem_pull.mp h1 using 1; ring
  · convert mem_pull.mp h2 using 1; ring
  · convert mem_pull.mp h3 using 1; ring

theorem starts_pull (A : Finset G) (s t h : G) :
    starts (pull A s t) h = pull (starts A (s*h)) s t := by
  ext x
  simp only [starts,mem_filter,mem_pull]
  ring_nf

private theorem unit_norm (A : Finset G) (many : 9 ≤ (starts A 1).card) :
    ∃ t : G, Dense (pull A 1 t) := by
  let T := (starts A 1).image (fun x : G => x.val)
  have size : T.card=(starts A 1).card := card_image_of_injective _ (ZMod.val_injective 101)
  have bounded : T ⊆ range 101 := by
    intro j hj
    obtain ⟨x,_mem,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr x.val_lt
  have membership (j : ℕ) : j%101 ∈ T ↔ fits A j := by
    constructor
    · intro mem
      obtain ⟨x,hx,eq⟩ := mem_image.mp mem
      have ex : x=(j:G) := (ZMod.val_injective 101) (by rwa [ZMod.val_natCast])
      subst x
      simpa [fits,starts] using hx
    · intro h
      exact mem_image.mpr ⟨(j:G),by simpa [fits,starts] using h,ZMod.val_natCast 101 j⟩
  obtain ⟨t,ht,valid⟩ := ParallelTriples.CyclicWindows.dense_prefixes 101 9 (by decide) T bounded (size ▸ many)
  refine ⟨(t:G),?_⟩
  intro w hw
  have equal : ((range w).filter fun j => (t+j)%101 ∈ T) = localStarts (pull A 1 (t:G)) w := by
    ext x
    simp only [localStarts,mem_filter,membership,fits,mem_pull,Nat.cast_add,one_mul]
    ring_nf
  rw [←equal]
  exact valid w hw

private theorem at_zero {A : Finset G} (dense : Dense A) : Inside 7 A := by
  have hit : fits A 0 := by
    by_contra missing
    have small : localStarts A 1 = ∅ := by simp [localStarts,missing]
    have := dense 1 (by decide)
    simp [small] at this
  exact enlarge (w:=0) (by intro j hj; simp at hj) hit

private theorem models_statistics {m : ℕ} (hm : m ∈ models) :
    (decode m).card=27 ∧ (starts (decode m) 1).card=9 ∧
    ∃ b : G, decode m=nine.image (fun x => x+b) ∨ decode m=nine.image (fun x => b-x) := by
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨by decide +kernel,by decide +kernel,0,Or.inl (by decide +kernel)⟩
  · refine ⟨by decide +kernel,by decide +kernel,70,Or.inr (by decide +kernel)⟩
  · refine ⟨by decide +kernel,by decide +kernel,65,Or.inr (by decide +kernel)⟩

theorem classify_with (cert : Result 7 0) {A : Finset G} (safe : Free A) {s : G} (nz : s≠0)
    (many : 9 ≤ (starts A s).card) :
    A.card=27 ∧ (starts A s).card=9 ∧ ∃ t : G,
      A=nine.image (fun x => t+s*x) ∨ A=nine.image (fun x => t-s*x) := by
  let B := pull A s 0
  have freeB : Free B := free_pull safe nz 0
  have countB : (starts B 1).card = (starts A s).card := by simp [B,starts_pull,card_pull _ nz]
  obtain ⟨t,dense⟩ := unit_norm B (countB ▸ many)
  let C := pull B 1 t
  have freeC : Free C := free_pull freeB (by decide : (1:G)≠0) t
  obtain ⟨m,hm,model⟩ := cert C freeC dense (at_zero dense) (by intro j hj; simp at hj)
  obtain ⟨size,count,b,orb⟩ := models_statistics hm
  have restoreB : C.image (fun x : G => x+t) = B := by simpa [C] using image_pull B (by decide : (1:G)≠0) t
  have restoreA : B.image (fun x : G => s*x) = A := by simpa [B] using image_pull A nz 0
  refine ⟨?_,?_,?_⟩
  · rw [←card_pull A nz 0,←card_pull B (by decide : (1:G)≠0) t]
    rw [←size,←model]
  · have eq : (starts C 1).card=(starts B 1).card := by simp [C,starts_pull,card_pull _ (by decide : (1:G)≠0)]
    rw [←countB,←eq,model,count]
  · rw [←restoreA,←restoreB,model]
    rcases orb with p | n
    · refine ⟨s*(b+t),Or.inl ?_⟩
      rw [p,image_image,image_image]
      apply image_congr; intro x _; simp only [Function.comp_apply]; ring
    · refine ⟨s*(b+t),Or.inr ?_⟩
      rw [n,image_image,image_image]
      apply image_congr; intro x _; simp only [Function.comp_apply]; ring

#print axioms classify_with
end ParallelTriples.CyclicNine
