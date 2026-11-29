import EsferaQuadratica

/-! First stage of Rankin's five-term construction. Select one translated
family of radii by averaging the pairs (digit vector, admissible radius).
Along an ordinary progression the radii have vanishing third differences. -/
namespace Erdos142Rankin
open Finset Erdos142Seven
open scoped BigOperators
set_option maxHeartbeats 2600000

private theorem radius_rel {n : ℕ} {a b c d : Vec n}
    (r₀ : ∀ i, a i+c i=b i+b i) (r₁ : ∀ i, b i+d i=c i+c i) :
    Rel (radius a) (radius b) (radius c) (radius d) := by
  have entry (i : Fin n) : (a i)^2+3*(c i)^2=(d i)^2+3*(b i)^2 := by
    have eq₀ : (a i:ℤ)+c i=b i+b i := by exact_mod_cast r₀ i
    have eq₁ : (b i:ℤ)+d i=c i+c i := by exact_mod_cast r₁ i
    have third : (c i:ℤ)=2*b i-a i := by linarith
    have fourth : (d i:ℤ)=3*b i-2*a i := by linarith
    have id : (a i:ℤ)^2+3*(c i:ℤ)^2=(d i:ℤ)^2+3*(b i:ℤ)^2 := by rw [third,fourth]; ring
    exact_mod_cast id
  have out := sum_congr (s₁:=univ) rfl (fun i _ => entry i)
  simpa only [Rel,radius,sum_add_distrib,←mul_sum] using out

def layer (n D : ℕ) (S : Finset ℕ) (z : ℕ) :=
  ((Behrend.box n D) ×ˢ S).filter (fun p => radius p.1+p.2=z)

def point {n : ℕ} (B : ℕ) (p : Vec n × ℕ) := Behrend.map B p.1+1

theorem layer_free {k n D B z : ℕ} {S : Finset ℕ} (hk : 5 ≤ k) (wide : 2*D ≤ B) (free : QuadraticFree S) :
    (((layer n D S z).image (point B) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff (by omega : 1 < k) _).mpr
  intro a d pos run
  have pick (i : Fin 5) : ∃ p∈layer n D S z, point B p=a+i.val*d :=
    mem_image.mp (run i.val (by omega))
  choose v member eq using pick
  have box (i : Fin 5) := (mem_product.mp (mem_filter.mp (member i)).1).1
  have inS (i : Fin 5) := (mem_product.mp (mem_filter.mp (member i)).1).2
  have fiber (i : Fin 5) : radius (v i).1+(v i).2=z := (mem_filter.mp (member i)).2
  have line (i j l : Fin 5) (relation : i.val+l.val=j.val+j.val) :
      ∀ x, (v i).1 x+(v l).1 x=(v j).1 x+(v j).1 x := by
    have a₀ := eq i
    have a₁ := eq j
    have a₂ := eq l
    simp only [point] at a₀ a₁ a₂
    have mult := congrArg (·*d) relation
    simp only [Nat.add_mul] at mult
    have relation' : Behrend.map B (v i).1+1*Behrend.map B (v l).1=
        Behrend.map B (v j).1+1*Behrend.map B (v j).1 := by omega
    simpa only [one_mul] using lift_relation 1 wide (box i) (box j) (box l) (box j) relation'
  have l₀ := line 0 1 2 (by decide)
  have l₁ := line 1 2 3 (by decide)
  have l₂ := line 2 3 4 (by decide)
  have reflectR (i j l m : Fin 5) (r : Rel (radius (v i).1) (radius (v j).1) (radius (v l).1) (radius (v m).1)) :
      Rel (v i).2 (v j).2 (v l).2 (v m).2 := by
    unfold Rel at r ⊢
    have e₀ := fiber i; have e₁ := fiber j; have e₂ := fiber l; have e₃ := fiber m
    omega
  obtain ⟨s₀,s₁⟩ := free _ (inS 0) _ (inS 1) _ (inS 2) _ (inS 3) _ (inS 4)
    (reflectR 0 1 2 3 (radius_rel l₀ l₁)) (reflectR 1 2 3 4 (radius_rel l₁ l₂))
  let R := radius (v 0).1
  have r₀ := fiber 0; have r₁ := fiber 1; have r₂ := fiber 2
  have sphere (i : Fin 5) (same : radius (v i).1=R) : (v i).1∈Behrend.sphere n D R :=
    mem_filter.mpr ⟨box i,same⟩
  have equal : (v 0).1=(v 1).1 := Behrend.threeAPFree_sphere (sphere 0 rfl) (sphere 1 (by dsimp [R]; omega))
    (sphere 2 (by dsimp [R]; omega)) (funext l₀)
  have begin := eq 0; have next := eq 1
  simp only [point,Fin.val_zero,zero_mul,add_zero,Fin.val_one,one_mul] at begin next
  rw [equal] at begin
  omega

theorem large_layer {n D Y : ℕ} {S : Finset ℕ} (Y₀ : 0 < Y) (room : S ⊆ range Y) (fits : n*D^2 ≤ Y) :
    ∃ z, (D:ℝ)^n*S.card/(2*(Y:ℝ)) ≤ (layer n D S z).card := by
  let F (p : Vec n × ℕ) := radius p.1+p.2
  have maps (p : Vec n × ℕ) (mem : p∈(Behrend.box n D) ×ˢ S) : F p∈range (2*Y) := by
    obtain ⟨box,sz⟩ := mem_product.mp mem
    have cap : radius p.1 ≤ Y := (Behrend.sum_sq_le_of_mem_box box).trans
      ((Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.sub_le D 1) 2)).trans fits)
    have last := mem_range.mp (room sz)
    exact mem_range.mpr (by dsimp [F]; omega)
  have positive : 0 < (Y:ℝ) := by exact_mod_cast Y₀
  have prod : (range (2*Y)).card • ((D:ℝ)^n*S.card/(2*(Y:ℝ))) ≤ ((Behrend.box n D) ×ˢ S).card := by
    simp only [card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,card_product,Behrend.card_box,Nat.cast_pow]
    field_simp <;> rfl
  obtain ⟨z,_,size⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps (nonempty_range_iff.mpr (by omega)) prod
  exact ⟨z,size⟩

theorem interval_from_layer {k n D B z : ℕ} {S : Finset ℕ} (hk : 5 ≤ k) (B₀ : 0 < B)
    (wide : 2*D ≤ B) (free : QuadraticFree S) : (layer n D S z).card ≤ r k (B^n) := by
  let T := (layer n D S z).image (point B)
  have sizes {p : Vec n × ℕ} (mem : p∈layer n D S z) : ∀ i, p.1 i < B := fun i =>
    (Behrend.mem_box.mp (mem_product.mp (mem_filter.mp mem).1).1 i).trans_le (by omega)
  have bound : T ⊆ Icc 1 (B^n) := by
    rintro y hy
    obtain ⟨p,mem,rfl⟩ := mem_image.mp hy
    have tmp := map_lt B₀ (sizes mem)
    exact mem_Icc.mpr ⟨by simp [point],by dsimp [point]; omega⟩
  have inj : Set.InjOn (point B) (↑(layer n D S z) : Set (Vec n × ℕ)) := by
    rintro ⟨x,s⟩ h ⟨y,t⟩ g eq
    have first : x=y := Behrend.map_injOn (sizes h) (sizes g) (Nat.add_right_cancel eq)
    have l₀ := (mem_filter.mp h).2; have l₁ := (mem_filter.mp g).2
    change radius x+s=z at l₀; change radius y+t=z at l₁
    subst y
    exact Prod.ext rfl (by omega)
  have count : T.card=(layer n D S z).card := card_image_of_injOn inj
  rw [←count]
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨T,bound,layer_free (n:=n) (z:=z) hk wide free,rfl⟩
  refine ⟨B^n,?_⟩
  rintro x ⟨U,hU,_,rfl⟩
  simpa using card_le_card hU

theorem shell_bound {k n D B Y : ℕ} (hk : 5 ≤ k) (B₀ : 0 < B) (wide : 2*D ≤ B)
    {S : Finset ℕ} (Y₀ : 0 < Y) (room : S ⊆ range Y) (fits : n*D^2 ≤ Y) (free : QuadraticFree S) :
    (D:ℝ)^n*S.card/(2*(Y:ℝ)) ≤ r k (B^n) := by
  obtain ⟨z,large⟩ := large_layer Y₀ room fits
  exact large.trans (by exact_mod_cast interval_from_layer (z:=z) hk B₀ wide free)

#print axioms layer_free
#print axioms shell_bound
end Erdos142Rankin
