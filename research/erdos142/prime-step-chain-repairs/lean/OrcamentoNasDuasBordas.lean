import EmparelhamentoDasBordas

/-! Specialize the ordered matching to an affordable p-term transversal
at offset j. The prefix test allows a separate cutoff for every residue. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 2300000

theorem unit_blocks {p b a N : ℕ} (hp : 0<p) (H : Finset ℕ) (unit : HitsStep p 1 N H)
    (inside : a+b*p≤N) : b≤(H.filter (fun x => a≤x ∧ x<a+b*p)).card := by
  classical
  have pick (i : Fin b) : ∃ x∈H,a+i.val*p≤x ∧ x<a+(i.val+1)*p := by
    have next:=Nat.mul_le_mul_right p (show i.val+1≤b by omega)
    rw [Nat.add_mul,Nat.one_mul] at next ⊢
    obtain ⟨n,hn,hnH⟩:=unit (a+i.val*p) (by simp only [Nat.mul_one];omega)
    simp only [Nat.mul_one] at hnH
    exact ⟨_,hnH,by omega,by omega⟩
  choose f ok using pick
  have strict {i j : Fin b} (before : i.val<j.val) : f i<f j := by
    have ord:=Nat.mul_le_mul_right p (show i.val+1≤j.val by omega)
    have l:=(ok i).2.2
    have r:=(ok j).2.1
    omega
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := strict h;omega
    · exact Fin.ext h
    · have := strict h;omega
  have in_ : (univ : Finset (Fin b)).image f⊆H.filter (fun x => a≤x ∧ x<a+b*p) := by
    intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    have h:=ok i
    have next:=Nat.mul_le_mul_right p (show i.val+1≤b by omega)
    exact mem_filter.mpr ⟨h.1,by omega,by omega⟩
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card in_

theorem offset_matching {p d b j : ℕ} (hd : 0<d) (offset : 0<j)
    (rows : p=d+b+1) (near : b*p+j≤p*d) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*d+(b*p+j)) H) (step : HitsStep p d (p*d+(b*p+j)) H)
    (budget : H.card≤p+j-2) :
    ∃ M : EndMatching p d (b*p+j) H,
      (leftF (b*p+j) H).card≤M.keys.card+(j-1) ∧
      (rightF (p*d) H).card≤M.keys.card+(j-1) := by
  have hp : 0<p := by omega
  have front:=unit_blocks (p:=p) (a:=0) (b:=b) hp H unit (by omega)
  have back:=unit_blocks (p:=p) (a:=p*d) (b:=b) hp H unit (by omega)
  apply bounded_matching (b:=b) (e:=j-1) hp hd near H step (by omega)
  · apply front.trans (card_le_card ?_)
    intro x hx
    have h:=mem_filter.mp hx
    exact mem_filter.mpr ⟨h.1,by omega⟩
  · apply back.trans (card_le_card ?_)
    intro x hx
    have h:=mem_filter.mp hx
    exact mem_filter.mpr ⟨h.1,h.2.1⟩

theorem prefix_defect {p d b j : ℕ} (hd : 0<d) (offset : 0<j)
    (rows : p=d+b+1) (near : b*p+j≤p*d) (H : Finset ℕ)
    (unit : HitsStep p 1 (p*d+(b*p+j)) H) (step : HitsStep p d (p*d+(b*p+j)) H)
    (budget : H.card≤p+j-2) (cuts : ℕ→ℕ) :
    ((leftF (b*p+j) H).filter (fun x => x<cuts (x%d))).card≤
      ((rightF (p*d) H).filter (fun y => y-p*d<cuts (y%d))).card+(j-1) := by
  obtain ⟨M,left,_⟩:=offset_matching hd offset rows near H unit step budget
  have bound:=M.filter_bound (fun x => x<cuts (x%d)) (fun y => y-p*d<cuts (y%d))
    (by
      intro i h
      obtain ⟨_,_,_,xl,yr,ordered⟩:=M.valid i
      rw [xl] at h
      rw [yr]
      omega)
  omega

#print axioms offset_matching
#print axioms prefix_defect
end Erdos142StepFringes
