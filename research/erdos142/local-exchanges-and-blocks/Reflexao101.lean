import ConferenciaReflexao
import Quintas101

/-!
# A free set of 31 residues has trivial affine stabilizer

A reflection-stable set of odd size contains its center. After centering
and scaling, a putative 31-set contains zero and ±1 and needs fifteen
opposite pairs. The checked finite tree proves that at most fourteen fit.
-/
namespace Erdos142Mirror
open Erdos142Reduction Erdos142MirrorCertificate
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def allowed (excluded : ℕ) := (Finset.Icc 1 50).filter (fun j => excluded.testBit j = false)

private theorem allowed_erase (m i : ℕ) : allowed (m ||| 2^i) = (allowed m).erase i := by
  ext j
  by_cases same : i=j
  · subst j
    simp [allowed,Nat.testBit_two_pow]
  · have reverse : j≠i := Ne.symm same
    simp [allowed,Nat.testBit_two_pow,same,reverse]

private theorem check_sound (cert : Tree) {must excluded room : ℕ} {I : Finset ℕ} {B : Finset G}
    (lower : ∀ j, must.testBit j=true → j∈I) (upper : I ⊆ allowed excluded)
    (count : (allowed excluded).card=room)
    (cover : ∀ x : G, x=0 ∨ radius x∈I → x∈B) (free : Free B)
    (pass : check cert must excluded room = true) : I.card ≤ 14 := by
  induction cert generalizing must excluded room with
  | small =>
    have cap : room≤14 := of_decide_eq_true pass
    exact (Finset.card_le_card upper).trans (count ▸ cap)
  | hit a d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
    have mem {x : G} (h : marked must x=true) : x∈B := by
      apply cover x
      simp only [marked,Bool.or_eq_true,beq_iff_eq] at h
      exact h.imp_right (lower _)
    exact False.elim (free a d (by tauto)
      ⟨mem (by tauto),mem (by tauto),mem (by tauto),mem (by tauto)⟩)
  | split i yes no yesIH noIH =>
    simp only [check] at pass
    split at pass
    next fresh =>
      obtain ⟨yl,nl⟩ := Bool.and_eq_true_iff.mp pass
      by_cases inI : i∈I
      · apply yesIH _ upper count yl
        intro j h
        simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        rcases h with old | rfl
        · exact lower _ old
        · exact inI
      · have present : i∈allowed excluded := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨fresh.1,fresh.2.1⟩,fresh.2.2⟩
        apply noIH lower _ _ nl
        · rw [allowed_erase]
          exact Finset.subset_erase.mpr ⟨upper,inI⟩
        · rw [allowed_erase,Finset.card_erase_of_mem present,count]
    next => contradiction

private theorem radius_value : ∀ x : G, (radius x : G)=x ∨ (radius x : G)= -x := by decide +kernel
private theorem flip_side : ∀ x : G, x≠0 → ((-x).val≤50 ↔ ¬x.val≤50) := by decide +kernel
private theorem positive_val : ∀ x : G, x≠0 → 1≤x.val := by decide +kernel

private theorem no_normalized {B : Finset G} (size : B.card=31) (free : Free B)
    (neg : ∀ x∈B, -x∈B) (one : 1∈B) : False := by
  let C := B.erase 0
  let L := C.filter (fun x => x.val≤50)
  let H := C.filter (fun x => ¬x.val≤50)
  have flips {x : G} (hx : x∈C) : -x∈C := by
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr nz,neg x mem⟩
  have equal : L.card=H.card := by
    apply Finset.card_bij (fun x _ => -x)
    · intro x hx
      obtain ⟨hx,lo⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨flips hx,?_⟩
      exact fun low => (flip_side x (Finset.mem_erase.mp hx).1).mp low lo
    · intro x _ y _ eq
      exact neg_injective eq
    · intro y hy
      obtain ⟨hy,hi⟩ := Finset.mem_filter.mp hy
      exact ⟨-y,Finset.mem_filter.mpr
        ⟨flips hy,(flip_side y (Finset.mem_erase.mp hy).1).mpr hi⟩,neg_neg y⟩
  have split : L.card+H.card=C.card := C.card_filter_add_card_filter_not _
  have zero : (0:G)∈B := by
    by_contra no
    have same : C=B := Finset.erase_eq_of_notMem no
    rw [same,size] at split
    omega
  have csize : C.card=30 := by
    rw [show C=B.erase 0 from rfl,Finset.card_erase_of_mem zero,size]
  let I := (Finset.Icc 1 50).filter (fun i : ℕ => (i:G)∈B)
  have many : L.card≤I.card := by
    apply Finset.card_le_card_of_injOn (fun x : G => x.val)
    · intro x hx
      obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hx
      obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨positive_val x nz,lo⟩,
        by simpa only [ZMod.natCast_zmod_val] using mem⟩
    · exact (ZMod.val_injective 101).injOn
  have cover (x : G) (hx : x=0 ∨ radius x∈I) : x∈B := by
    rcases hx with rfl | mem
    · exact zero
    · have mark := (Finset.mem_filter.mp mem).2
      rcases radius_value x with e | e
      · rwa [e] at mark
      · rw [e] at mark
        simpa only [neg_neg] using neg _ mark
  have oneI : 1∈I := Finset.mem_filter.mpr ⟨by decide,by simpa using one⟩
  have lower (j : ℕ) (bit : (2:ℕ).testBit j=true) : j∈I := by
    rw [show (2:ℕ)=2^1 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact bit ▸ oneI
  have upper : I ⊆ allowed 0 := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,by simp⟩
  have bound := check_sound certificate lower upper (by decide : (allowed 0).card=50)
    cover free verified
  omega

/-- No four-term-free 31-set is closed under reflection about any center. -/
theorem no_reflection {A : Finset G} (size : A.card=31) (free : Free A) (b : G) :
    ¬(∀ x∈A, b-x∈A) := by
  intro reflection
  let c := (51:G)*b
  have centre : c+c=b := by
    change 51*b+51*b=b
    rw [←add_mul,show (51:G)+51=1 by decide,one_mul]
  have exists_other : ∃ x∈A, x≠c := by
    by_contra! all
    have sub : A ⊆ {c} := fun x hx => Finset.mem_singleton.mpr (all x hx)
    have le := Finset.card_le_card sub
    rw [size,Finset.card_singleton] at le
    omega
  obtain ⟨x,hx,other⟩ := exists_other
  let s := x-c
  have ns : s≠0 := sub_ne_zero.mpr other
  let e : G ≃ G := (Equiv.mulLeft₀ s ns).trans (Equiv.addLeft c)
  let B := A.map e.symm.toEmbedding
  have mem (y : G) : y∈B ↔ c+s*y∈A := Finset.mem_map_equiv
  apply no_normalized (B:=B) ((Finset.card_map _).trans size)
  · rintro a d nd ⟨h0,h1,h2,h3⟩
    apply free (c+s*a) (s*d) (mul_ne_zero ns nd)
    refine ⟨(mem _).mp h0,?_,?_,?_⟩
    · convert (mem _).mp h1 using 1
      ring
    · convert (mem _).mp h2 using 1
      ring
    · convert (mem _).mp h3 using 1
      ring
  · intro y hy
    apply (mem _).mpr
    rw [show c+s*(-y)=b-(c+s*y) by linear_combination centre]
    exact reflection _ ((mem _).mp hy)
  · apply (mem _).mpr
    simpa [s] using hx

/-- The identity is the only affine permutation preserving a free 31-set.
The numerical upper bound for arbitrary free sets is independent of this theorem. -/
theorem trivial_affine_stabilizer {A : Finset G} {u v : G} (size : A.card=31)
    (free : Free A) (unit : u≠0) (invariant : ∀ x∈A, u*x+v∈A) : u=1 ∧ v=0 := by
  by_contra fail
  have diff : u≠1 ∨ v≠0 := by by_cases h : u=1 <;> simp_all
  obtain ⟨b,stable⟩ := Erdos142Fifths.reflection_of_affine free (by omega) unit invariant diff
  exact no_reflection size free b stable

private def affineImage (A : Finset G) (p : G × G) :=
  A.image (fun x => p.1*x+p.2)

private theorem image_free {A : Finset G} (free : Free A) (p : G × G) (nz : p.1≠0) :
    (affineImage A p).card=A.card ∧ Free (affineImage A p) := by
  have inj : Function.Injective (fun x => p.1*x+p.2) := by
    intro x y eq
    exact mul_left_cancel₀ nz (add_right_cancel eq)
  refine ⟨Finset.card_image_of_injective _ inj,?_⟩
  rintro a d nd ⟨h0,h1,h2,h3⟩
  obtain ⟨x0,m0,e0⟩ := Finset.mem_image.mp h0
  obtain ⟨x1,m1,e1⟩ := Finset.mem_image.mp h1
  obtain ⟨x2,m2,e2⟩ := Finset.mem_image.mp h2
  obtain ⟨x3,m3,e3⟩ := Finset.mem_image.mp h3
  have diff : p.1*(x1-x0)=d := by linear_combination e1-e0
  have step : x1-x0≠0 := by
    intro zero
    rw [zero,mul_zero] at diff
    exact nd diff.symm
  apply free x0 (x1-x0) step
  have eq2 : x0+2*(x1-x0)=x2 := inj (by linear_combination 2*e1-e0-e2)
  have eq3 : x0+3*(x1-x0)=x3 := inj (by linear_combination 3*e1-2*e0-e3)
  exact ⟨m0,by simpa using m1,eq2.symm ▸ m2,eq3.symm ▸ m3⟩

/-- The affine orbit of the checked witness gives 10,100 distinct free 31-sets. -/
theorem family_10100 : ∃ family : Finset (Finset G), family.card=10100 ∧
    ∀ B∈family, B.card=31 ∧ Free B := by
  obtain ⟨A,size,free⟩ := Erdos142Reduction.attained_31
  let maps := ((Finset.univ : Finset G).erase 0) ×ˢ (Finset.univ : Finset G)
  have injective : Set.InjOn (affineImage A) maps := by
    intro p hp q hq same
    have pnz := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    have qnz := (Finset.mem_erase.mp (Finset.mem_product.mp hq).1).1
    let u := p.1/q.1
    let v := (p.2-q.2)/q.1
    have slope : u*q.1=p.1 := div_mul_cancel₀ _ qnz
    have shift : v*q.1=p.2-q.2 := div_mul_cancel₀ _ qnz
    have forward (x : G) : q.1*(u*x+v)+q.2=p.1*x+p.2 := by
      linear_combination x*slope+shift
    have action (x : G) (hx : x∈A) : u*x+v∈A := by
      have mem : p.1*x+p.2 ∈ affineImage A p := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      rw [same] at mem
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp mem
      have val : y=u*x+v := mul_left_cancel₀ qnz (by linear_combination eq-forward x)
      exact val ▸ hy
    obtain ⟨hu,hv⟩ := trivial_affine_stabilizer size free (div_ne_zero pnz qnz) action
    change u=1 at hu
    rw [hu,one_mul] at slope
    rw [hv,zero_mul] at shift
    exact Prod.ext slope.symm (sub_eq_zero.mp shift.symm)
  refine ⟨maps.image (affineImage A),?_,?_⟩
  · rw [Finset.card_image_of_injOn injective]
    change (((Finset.univ : Finset G).erase 0) ×ˢ (Finset.univ : Finset G)).card=10100
    rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  · intro B h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have nz := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    obtain ⟨eq,ok⟩ := image_free free p nz
    exact ⟨eq.trans size,ok⟩

#print axioms family_10100

#print axioms no_reflection
#print axioms trivial_affine_stabilizer
end Erdos142Mirror
