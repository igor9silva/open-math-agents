import GradesDePollard

/-! Removing one vertex from every cover edge met by a prime-step grid.
Together with double counting this proves the integral form of Pollard (2). -/
namespace Erdos142PollardGrid
open Finset Erdos142Seven Erdos142Counting
open scoped BigOperators
set_option maxHeartbeats 2000000

def slice (B P : Finset ℕ) (D m : ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  B.filter (fun x => z ∈ hits P D m x)

theorem slice_free_bound {k m n D : ℕ} (hk : 1 < k) {P B : Finset ℕ}
    (pos : ∀ p ∈ P, 0 < p) (small : ∀ p ∈ P, p ≤ D)
    {z : ℕ × ℕ} (hz : z ∈ grids P n D m) {C : Finset ℕ} (sub : C ⊆ slice B P D m z)
    (free : (C : Set ℕ).IsAPOfLengthFree k) : C.card ≤ r k m := by
  obtain ⟨p,b⟩ := z
  have hp : 0 < p := pos _ (mem_product.mp hz).1
  let idx (x : ℕ) := (x+D*m-b)/p
  have project (x : ℕ) (hx : x ∈ C) : idx x ∈ Icc 1 m ∧ b+p*idx x=x+D*m := by
    have hit := (mem_filter.mp (sub hx)).2
    obtain ⟨_,i,hi,eq⟩ := (mem_hits small).mp hit
    have diff : x+D*m-b=p*i := by omega
    have index : idx x=i := by dsimp [idx]; rw [diff,Nat.mul_div_cancel_left _ hp]
    exact index ▸ ⟨hi,eq⟩
  let T := C.image idx
  have inT : T ⊆ Icc 1 m := by
    rintro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (project _ hx).1
  have injection : Set.InjOn idx (C : Set ℕ) := by
    intro x hx t ht same
    have a := (project x hx).2
    have c := (project t ht).2
    rw [same] at a
    omega
  have ord : (T : Set ℕ).IsAPOfLengthFree k := by
    rw [free_iff hk] at free ⊢
    intro i d hd seq
    obtain ⟨x,hx,ex⟩ := mem_image.mp (show i ∈ T by simpa using seq 0 (by omega))
    apply free x (p*d) (Nat.mul_pos hp hd)
    intro j hj
    obtain ⟨t,ht,et⟩ := mem_image.mp (seq j hj)
    have a := (project x hx).2
    have c := (project t ht).2
    rw [ex] at a
    rw [et,Nat.mul_add] at c
    have rearr : p*(j*d)=j*(p*d) := by ring
    rw [rearr] at c
    change x+j*(p*d) ∈ C
    rwa [show x+j*(p*d)=t by omega]
  have count : T.card ≤ r k m := by
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨T,inT,ord,rfl⟩
    exact ⟨(Icc 1 m : Finset ℕ).card,by rintro _ ⟨U,hU,_,rfl⟩; exact card_le_card hU⟩
  simpa only [T,card_image_of_injOn injection] using count

def active (G : Finset (Finset ℕ)) (S : Finset ℕ) := G.filter (fun E => E ⊆ S)

theorem delete_cover {k : ℕ} {B S : Finset ℕ} (inside : S ⊆ B) {G : Finset (Finset ℕ)}
    (nonempty : ∀ E ∈ G, E.Nonempty)
    (cover : ∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A) :
    ∃ C ⊆ S, (C : Set ℕ).IsAPOfLengthFree k ∧ S.card ≤ C.card+(active G S).card := by
  classical
  let pick (E : Finset ℕ) := if h : E.Nonempty then E.min' h else 0
  let removed := (active G S).image pick
  let C := S \ removed
  have inS : C ⊆ S := sdiff_subset
  refine ⟨C,inS,?_,?_⟩
  · intro t sub ap
    have ft : t.Finite := C.finite_toSet.subset sub
    let A := ft.toFinset
    have eq : (A : Set ℕ)=t := ft.coe_toFinset
    have hA : A ⊆ C := by
      intro x hx
      exact sub (show x∈t by rw [←eq]; exact hx)
    have copy : (A : Set ℕ).IsAPOfLength k := eq ▸ ap
    obtain ⟨E,hE,subE⟩ := cover A ((hA.trans inS).trans inside) copy
    have e : pick E ∈ E := by simp only [pick,dif_pos (nonempty E hE)]; exact min'_mem _ _
    have del : pick E ∈ removed := mem_image.mpr ⟨E,mem_filter.mpr ⟨hE,subE.trans (hA.trans inS)⟩,rfl⟩
    exact ((mem_sdiff.mp (hA (subE e))).2 del).elim
  · have exactSize : S.card ≤ C.card+removed.card := card_le_card_sdiff_add_card
    exact exactSize.trans (Nat.add_le_add_left card_image_le _)

private theorem swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (R : α → β → Prop) [DecidableRel R] :
    (∑ u ∈ U, (V.filter (R u)).card) = ∑ v ∈ V, (U.filter (fun u => R u v)).card := by
  simp only [card_eq_sum_ones,sum_filter]
  exact sum_comm

theorem double_count_at {k n D m L : ℕ} (hk : 1 < k) (B P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (small : ∀ p ∈ P, p ≤ D) (subB : B ⊆ Icc 1 n)
    (G : Finset (Finset ℕ)) (edges : ∀ E ∈ G, E ⊆ B ∧ 2 ≤ E.card)
    (cover : ∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A)
    (overlap : ∀ {x y : ℕ}, x<y → y≤n → ((hits P D m x) ∩ (hits P D m y)).card ≤ m*L) :
    B.card*(P.card*m) ≤ P.card*(n+D*m)*r k m + G.card*(m*L) := by
  classical
  let U := grids P n D m
  let S := slice B P D m
  have step (p : ℕ) (hp : p ∈ P) := (pr p hp).pos
  have sizes (z : ℕ × ℕ) (hz : z ∈ U) :
      (S z).card ≤ r k m+(active G (S z)).card := by
    obtain ⟨C,sub,free,trunc⟩ := delete_cover (G:=G) (filter_subset _ B : S z ⊆ B)
      (fun E hE => card_pos.mp (by have := (edges E hE).2; omega)) cover
    exact trunc.trans (Nat.add_le_add_right (slice_free_bound hk step small hz sub free) _)
  have sumS : (∑ z ∈ U, (S z).card)=B.card*(P.card*m) := by
    change (∑ z ∈ U, (B.filter (fun x => z ∈ hits P D m x)).card)=_
    rw [swap]
    calc
      _ = ∑ _x ∈ B, P.card*m := by
        apply sum_congr rfl
        intro x hx
        have eq : U.filter (fun z => z ∈ hits P D m x)=hits P D m x := by
          ext z
          exact mem_filter.trans ⟨And.right,fun hz => ⟨inside small (subB hx) hz,hz⟩⟩
        rw [eq,single small step]
      _ = _ := by simp
  have sumG : (∑ z ∈ U, (active G (S z)).card) ≤ G.card*(m*L) := by
    change (∑ z ∈ U, (G.filter (fun E => E ⊆ S z)).card) ≤ _
    rw [swap]
    calc
      _ ≤ ∑ _E ∈ G, m*L := by
        apply sum_le_sum
        intro E hE
        obtain ⟨within,two⟩ := edges E hE
        obtain ⟨x,hx,y,hy,different⟩ := one_lt_card.mp two
        have sub : U.filter (fun z => E ⊆ S z) ⊆ hits P D m x ∩ hits P D m y := by
          intro z hz
          have e := (mem_filter.mp hz).2
          exact mem_inter.mpr ⟨(mem_filter.mp (e hx)).2,(mem_filter.mp (e hy)).2⟩
        apply (card_le_card sub).trans
        rcases lt_or_gt_of_ne different with xy|yx
        · exact overlap xy (mem_Icc.mp (subB (within hy))).2
        · rw [inter_comm]; exact overlap yx (mem_Icc.mp (subB (within hx))).2
      _ = _ := by simp
  have all := sum_le_sum sizes
  rw [sumS,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have count : U.card=P.card*(n+D*m) := by simp [U,grids]
  rw [count] at all
  exact all.trans (Nat.add_le_add_left sumG _)

theorem double_count {k n D m : ℕ} (hk : 1 < k) (B P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (small : ∀ p ∈ P, p ≤ D) (subB : B ⊆ Icc 1 n)
    (G : Finset (Finset ℕ)) (edges : ∀ E ∈ G, E ⊆ B ∧ 2 ≤ E.card)
    (cover : ∀ A ⊆ B, (A : Set ℕ).IsAPOfLength k → ∃ E ∈ G, E ⊆ A) :
    B.card*(P.card*m) ≤ P.card*(n+D*m)*r k m + G.card*(m*Nat.log 2 n) :=
  double_count_at hk B P pr small subB G edges cover (fun xy yn => pair pr small xy yn)

#print axioms slice_free_bound
#print axioms delete_cover
#print axioms double_count
end Erdos142PollardGrid
