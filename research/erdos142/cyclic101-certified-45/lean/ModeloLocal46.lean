import MediaDePolinomiosAfins
import Reducao101

/-! The comparison polynomial uses the first and second incidence moments
and sums all 99 models for a third distinct source point. -/
namespace Erdos142PolyCertificate46
open Erdos142Polynomial
open Finset Erdos142AffineMoments Erdos142AffinePatterns Erdos142AffineDual Erdos142BitSliced Erdos142Reduction
open scoped BigOperators
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2400000

abbrev Label := ℕ × ℕ × ℕ
def mono (w : ℕ) (neg : Bool) (sites : List ℕ) (z : Label) : Mono :=
  ⟨List.ofFn (fun i : Fin 17 => w.testBit i.val),neg,sites,z.1,z.2.1,z.2.2⟩
def third (tag : ℕ→Label) (i : ℕ) := mono 3172 true [i+2,0,1] (tag (i+2))
def tripleModel (tag : ℕ→Label) : ℕ→Expr
  | 0 => .zero
  | n+1 => .plus (tripleModel tag n) (.leaf (third tag n))
def model (tag : ℕ→Label) : Expr := .plus (.plus (.leaf (mono 32269 false [0] (tag 0)))
  (.leaf (mono 67210 false [0,1] (tag 1)))) (tripleModel tag 99)

private theorem third_sum (A : Finset K) (tag : ℕ→Label) (n : ℕ) :
    total (fun p => (tripleModel tag n).value (mark A p)) =
      -3172*(∑ i∈range n, total (incidence A (insert ((i+2:ℕ):K) {0,1}))) := by
  induction n with
  | zero => simp [tripleModel,Expr.value,total]
  | succ n ih =>
    have ww : (third tag n).weight=(-3172:ℤ) := by dsimp [third,mono,Mono.weight]; decide +kernel
    have pts : points (third tag n).sites = insert ((n+2:ℕ):K) {0,1} := by simp [third,mono,points]
    simp only [tripleModel,Expr.value,total_add,mono_incidence,total_scale,ww,pts,ih,sum_range_succ]
    ring

private theorem total_third (A : Finset K) :
    (∑ i∈range 99, total (incidence A (insert ((i+2:ℕ):K) {0,1})))=
      (A.card:ℤ)*(A.card-1:ℤ)*(A.card-2:ℤ) := by
  apply Eq.trans _ (triple_count A)
  apply sum_bij (fun i _ => ((i+2:ℕ):K))
  · intro i hi
    have cap : i+2<101 := by have := mem_range.mp hi; omega
    have val : (((i+2:ℕ):K)).val=i+2 := ZMod.val_natCast_of_lt cap
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    constructor
    · intro eq
      have h := congrArg ZMod.val eq
      rw [val] at h
      change i+2=0 at h
      omega
    · intro eq
      have h := congrArg ZMod.val eq
      rw [val] at h
      change i+2=1 at h
      omega
  · intro i hi j hj eq
    have base := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by have := mem_range.mp hi; omega),
      ZMod.val_natCast_of_lt (by have := mem_range.mp hj; omega)] at base
    omega
  · intro z hz
    have no := (mem_sdiff.mp hz).2
    have lo : 2≤z.val := by
      by_contra! small
      have eq : z.val=0 ∨ z.val=1 := by omega
      rcases eq with h|h
      · exact no (mem_insert_self _ _ |> fun h0 => (show z=(0:K) by rw [←ZMod.natCast_zmod_val z,h]; rfl) ▸ h0)
      · have a : z=(1:K) := by rw [←ZMod.natCast_zmod_val z,h]; rfl
        simp [a] at no
    refine ⟨z.val-2,mem_range.mpr (by have := ZMod.val_lt z; omega),?_⟩
    rw [Nat.sub_add_cancel lo,ZMod.natCast_zmod_val]
  · intro _ _; rfl

theorem model_total (A : Finset K) (tag : ℕ→Label) :
    total (fun p => (model tag).value (mark A p)) =
      32269*(100*(A.card:ℤ))+67210*((A.card:ℤ)*(A.card-1:ℤ))-
      3172*((A.card:ℤ)*(A.card-1:ℤ)*(A.card-2:ℤ)) := by
  have single (p : K×K) : incidence A {0} p=load A {0} p := by
    change _=signs A p 0
    rw [signs_eq]
    simp [incidence,transform]
  have ss := first A ({0}:Finset K)
  rw [←funext single] at ss
  simp only [ZMod.card,card_singleton,Nat.cast_one,mul_one,Nat.cast_ofNat] at ss
  have w₁ : (mono 32269 false [0] (tag 0)).weight=(32269:ℤ) := by dsimp [mono,Mono.weight]; decide +kernel
  have w₂ : (mono 67210 false [0,1] (tag 1)).weight=(67210:ℤ) := by dsimp [mono,Mono.weight]; decide +kernel
  simp only [model,Expr.value,total_add,mono_incidence,total_scale,w₁,w₂,third_sum,total_third]
  change 32269*total (incidence A {0})+67210*total (incidence A {0,1})+_ = _
  rw [ss,pair_count A 0 1 zero_ne_one]
  ring

private theorem clean {A : Finset K} (hA : Free A) (p : K × K) (nz : p.1≠0)
    (s : ℕ × ℕ) (hd : (s.2:K)≠0) :
    ¬(mark A p s.1=true ∧ mark A p (s.1+s.2)=true ∧
      mark A p (s.1+2*s.2)=true ∧ mark A p (s.1+3*s.2)=true) := by
  obtain ⟨a,d⟩ := s
  rintro ⟨h0,h1,h2,h3⟩
  simp only [mark,decide_eq_true_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1 h2 h3
  apply hA (p.1*(a:K)+p.2) (p.1*(d:K)) (mul_ne_zero nz hd)
  exact ⟨h0,by convert h1 using 1 <;> ring,by convert h2 using 1 <;> ring,by convert h3 using 1 <;> ring⟩

theorem excludes (e : Expr) (rep : ℕ→Finset K) (d : ℕ) (tag : ℕ→Label) (rs : Runs)
    (valid : e.valid rep d=true) (modelValid : (model tag).valid rep d=true)
    (balance : ∀ i<d,e.weightAt i=(model tag).weightAt i)
    (fit : e.fits 15=true) (runs : ∀ s∈rs,s.1+3*s.2<15 ∧ (s.2:K)≠0)
    (check : test 15 22 1972527 rs e=true)
    (neg : e.offset=2221851) {A : Finset K} (safe : Free A) : A.card≤45 := by
  by_contra! big
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s:=A) (show 46≤A.card by omega)
  have free : Free T := fun a d nz ⟨h0,h1,h2,h3⟩ => safe a d nz ⟨sub h0,sub h1,sub h2,sub h3⟩
  have each (u v : K) (nz : u≠0) : 0≤74+e.value (mark T (u,v)) := by
    have l := lower 15 22 1972527 rs e fit (fun s h => (runs s h).1) check (mark T (u,v))
      (fun s h => clean free (u,v) nz s (runs s h).2)
    have c : number (List.ofFn (fun i : Fin (22+1) => (1972527:ℕ).testBit i.val))=1972527 := by decide +kernel
    simp only [padded,Expr.value,Expr.offset,Mono.weight,Bool.false_eq_true,if_false,List.all_nil,if_true,
      mul_one,Nat.zero_add,neg,c] at l
    norm_num at l
    omega
  have totalPos : 0≤total (fun p : K×K => 74+e.value (mark T p)) :=
    sum_nonneg (fun u hu => sum_nonneg (fun v _ => each u v (mem_erase.mp hu).1))
  rw [total_add (fun _ : K×K => (74:ℤ)) (fun p => e.value (mark T p)),total_const,
    same_average T rep d e (model tag) valid modelValid balance,model_total,ZMod.card,sz] at totalPos
  norm_num at totalPos

#print axioms model_total
#print axioms excludes
end Erdos142PolyCertificate46
