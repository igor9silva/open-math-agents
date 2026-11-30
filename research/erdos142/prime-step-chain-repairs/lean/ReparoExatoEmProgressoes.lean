import ReparoExatoPorCadeias

/-! Transfer the exact repair cost to positive-step progressions in a
bounded interval. The origin is the first site of the first left window,
so every interior restored run admits these coordinates. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 2200000

def site (a d t : ℕ) := a+(t-1)*d
def actualSites (p a d h : ℕ) (J : Finset ℕ) := (repairSites p h J).image (site a d)

def StepRepairs (p a d N : ℕ) (J H : Finset ℕ) : Prop :=
  ∀ j ∈ J, site a d ((j+1)*p) ∉ H ∧
    (∀ s : ℕ, 1 ≤ s → s + (p-1)*d ≤ N →
      (∃ i < p, s+i*d = site a d ((j+1)*p)) → ∃ i < p, s+i*d ∈ H)

theorem site_add (a d i t : ℕ) (pos : 0<t) : site a d (t+i)=site a d t+i*d := by
  unfold site
  rw [show t+i-1=t-1+i by omega,Nat.add_mul,Nat.add_assoc]

theorem site_mono (a d : ℕ) : Monotone (site a d) := by
  intro i j le
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right le _)) _

theorem decode_site (a d t : ℕ) (hd : 0<d) (ht : 0<t) :
    (site a d t-a)/d+1=t := by simp [site,Nat.mul_div_cancel _ hd];omega

theorem lift_covers {p a d N h : ℕ} (hd : 0<d) (h0 : 0<h) (hp : h<p)
    (J : Finset ℕ) : StepRepairs p a d N J (actualSites p a d h J) := by
  have old:=covers h0 hp J
  intro j hj
  let c := (j+1)*p
  have pc : p≤c := by dsimp [c];rw [Nat.add_mul,Nat.one_mul];omega
  have cp : 0<c := by omega
  constructor
  · intro hmem
    obtain ⟨t,ht,eq⟩:=mem_image.mp hmem
    have ht0 : 0<t := by
      obtain ⟨k,_,rfl⟩:=mem_image.mp ht
      omega
    have same := congrArg (fun y => (y-a)/d+1) eq
    change (site a d t-a)/d+1=(site a d c-a)/d+1 at same
    rw [decode_site _ _ _ hd ht0,decode_site _ _ _ hd cp] at same
    have member : c∈repairSites p h J := same ▸ ht
    exact (old j hj).1 member
  · intro s _ _ present
    obtain ⟨i,ip,atSite⟩:=present
    let k:=c-i
    have kp : 0<k := by dsimp [k];omega
    have ki : k+i=c := by dsimp [k];omega
    have start : s=site a d k := by
      have shifted:=site_add a d i k kp
      rw [ki] at shifted
      change s+i*d=site a d c at atSite
      omega
    obtain ⟨t,ht,tk,th⟩:=(old j hj).2 k (by change k≤c;omega) (by change c<k+p;omega)
    have tk' : k+(t-k)=t := by omega
    refine ⟨t-k,by omega,?_⟩
    rw [start,←site_add _ _ _ _ kp,tk']
    exact mem_image_of_mem _ ht

theorem lift_lower {p a d N : ℕ} (hp : 2≤p) (ha : 1≤a) (hd : 0<d)
    {J H : Finset ℕ} (room : ∀ j∈J,site a d ((j+2)*p-1)≤N)
    (hit : StepRepairs p a d N J H) : J.card+(ends J).card≤H.card := by
  let T := (Icc 1 N).filter (fun y => site a d y∈H)
  have normalized : Repairs p J T := by
    intro j hj
    let c := (j+1)*p
    obtain ⟨absent,cover⟩:=hit j hj
    constructor
    · intro member
      exact absent (mem_filter.mp member).2
    · intro s lo hi
      change s≤c at lo
      change c<s+p at hi
      have pc : p≤c := by dsimp [c];rw [Nat.add_mul,Nat.one_mul];omega
      have sp : 0<s := by omega
      have shift : (j+2)*p=c+p := by dsimp [c];ring
      have last : site a d s+(p-1)*d≤N := by
        rw [←site_add _ _ _ _ sp]
        exact (site_mono _ _ (show s+(p-1)≤(j+2)*p-1 by rw [shift];omega)).trans (room j hj)
      have center : site a d s+(c-s)*d=site a d c := by
        rw [←site_add _ _ _ _ sp,show s+(c-s)=c by omega]
      obtain ⟨i,ip,present⟩:=cover (site a d s) (by unfold site;omega) last ⟨c-s,by omega,center⟩
      rw [←site_add _ _ _ _ sp] at present
      have final : site a d (s+i) ≤ N := by
        rw [site_add _ _ _ _ sp]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (show i≤p-1 by omega)) _).trans last
      have small : s+i ≤ site a d (s+i) := by
        have m := Nat.mul_le_mul_left (s+i-1) (show 1≤d by omega)
        simp only [Nat.mul_one] at m
        unfold site;omega
      exact ⟨s+i,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,small.trans final⟩,present⟩,by omega,by omega⟩
  have subs : T⊆H.image (fun y => (y-a)/d+1) := by
    intro y hy
    obtain ⟨inside,present⟩:=mem_filter.mp hy
    exact mem_image.mpr ⟨site a d y,present,decode_site _ _ _ hd (mem_Icc.mp inside).1⟩
  exact (lower hp normalized).trans ((card_le_card subs).trans card_image_le)

theorem exact_step_cost {p a d N h : ℕ} (ha : 1≤a) (hd : 0<d) (h0 : 0<h) (hp : h<p)
    (J : Finset ℕ) (room : ∀ j∈J,site a d ((j+2)*p-1)≤N) :
    let Y := actualSites p a d h J
    Y⊆Icc 1 N ∧ StepRepairs p a d N J Y ∧ Y.card=J.card+(ends J).card ∧
    (∀ H,StepRepairs p a d N J H → Y.card≤H.card) := by
  dsimp only
  have pp : 2≤p := by omega
  have repairs:=lift_covers (a:=a) (N:=N) hd h0 hp J
  have upper : (actualSites p a d h J).card≤(repairSites p h J).card := card_image_le
  rw [(exact_cost h0 hp J).2.1] at upper
  have eq:=le_antisymm upper (lift_lower pp ha hd room repairs)
  refine ⟨?_,repairs,eq,fun H yes => eq ▸ lift_lower pp ha hd room yes⟩
  intro y hy
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hy
  obtain ⟨k,hk,rfl⟩:=mem_image.mp ht
  refine mem_Icc.mpr ⟨by unfold site;omega,?_⟩
  rcases mem_union.mp hk with hj|hj
  · exact (site_mono _ _ (show k*p+h≤(k+2)*p-1 by rw [Nat.add_mul];omega)).trans (room k hj)
  · obtain ⟨j,hprev,rfl⟩:=mem_image.mp hj
    exact (site_mono _ _ (show (j+1)*p+h≤(j+2)*p-1 by rw [show (j+2)*p=(j+1)*p+p by ring];omega)).trans (room j hprev)

theorem single_residue {p a d h : ℕ} (h0 : 0<h) (J : Finset ℕ) {z : ℕ}
    (hz : z∈actualSites p a d h J) : z%p = (a+(h-1)*d)%p := by
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hz
  obtain ⟨k,_,rfl⟩:=mem_image.mp ht
  unfold site
  rw [show k*p+h-1=k*p+(h-1) by omega,Nat.add_mul]
  have eq : a+(k*p*d+(h-1)*d)=(k*d)*p+(a+(h-1)*d) := by ring
  rw [eq,Nat.mul_comm (k*d) p,Nat.mul_add_mod]

#print axioms exact_step_cost
#print axioms single_residue
end Erdos142ChainRepair
