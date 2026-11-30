import CertificaCortesDePeriodo
import QuatroCortesDeDuploPeriodo

/-! Every affine placement of the sixteen parents can be translated
so that its retained minimum is zero. A page covers one parent and
one nonzero scale, all its possible origins, and periods 28 through 100. -/
namespace Erdos142CutPages
open Finset Erdos142Reduction Erdos142CyclicWords Erdos142CutCertificate
open Erdos142Periodic Erdos142Transfer
open Erdos142Classes (representative)
open Erdos142SharedDigits (word ordinary)
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000

def parent (i : Fin 16) : ℕ := (#[
  45600453371974824420743,45600480393572588643719,48003571451185970553667,
  315321466712901527016657,315321467836602410603729,315321467838797138891985,
  530178056180120394023351,615863243307656581595975,615863531538032733274951,
  653642175029876254950215,653642175205797041128263,755678803227285964309783,
  1021090272117862775742535,1385453130961608346479685,1630430616197750168229635,
  1630430616198857967802115] : Array ℕ)[i.val]!

private theorem baseCorrect : ∀ i : Fin 16,
    (digits 101 (parent i)).image (fun x : ℕ => (x:G))=representative i ∧
    (digits 101 (parent i)).card=31 := by decide +kernel

def active (w : ℕ) := (List.range 101).filter (fun x => w.testBit x)
def site (u z x : ℕ) := (u*(101+x-z))%101
private def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| encode xs
def cut (w u z : ℕ) := encode ((active w).map (site u z))

private theorem encoded (xs : List ℕ) (j : ℕ) : (encode xs).testBit j=true ↔ j∈xs := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    simp only [encode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem active_mem {x w : ℕ} : x∈active w ↔ x∈digits 101 w := by simp [active,digits]

theorem digits_cut (w u z : ℕ) :
    digits 101 (cut w u z)=(digits 101 w).image (site u z) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩:=List.mem_map.mp ((encoded _ _).mp (mem_filter.mp h).2)
    exact mem_image.mpr ⟨y,active_mem.mp hy,eq⟩
  · intro h
    obtain ⟨y,hy,rfl⟩:=mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      (encoded _ _).mpr (List.mem_map.mpr ⟨y,active_mem.mpr hy,rfl⟩)⟩

private theorem site_cast (u z x : ℕ) (small : z<101) :
    ((site u z x : ℕ):G)=(u:G)*((x:G)-(z:G)) := by
  simp only [site,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub (show z≤101+x by omega),Nat.cast_add]
  norm_num
  exact Or.inl (by decide)

theorem normalize (i : Fin 16) (u v : G) (S : Finset ℕ) (fits : S⊆range 101) (anchor : 0∈S)
    (subset_ : S.image (fun x : ℕ => (x:G))⊆Erdos142Moments.image (representative i) u v) :
    ∃ z∈active (parent i),S⊆digits 101 (cut (parent i) u.val z) := by
  have recover {y : ℕ} (h : y∈S) :
      ∃x∈digits 101 (parent i),u*(x:G)+v=(y:G) := by
    obtain ⟨a,ha,e⟩:=mem_image.mp (subset_ (mem_image_of_mem _ h))
    rw [←(baseCorrect i).1] at ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact ⟨x,hx,e⟩
  obtain ⟨z,hz,zero⟩:=recover anchor
  refine ⟨z,active_mem.mpr hz,?_⟩
  rw [digits_cut]
  intro y hy
  obtain ⟨x,hx,eq⟩:=recover hy
  refine mem_image.mpr ⟨x,hx,?_⟩
  have cast_ : ((site u.val z x : ℕ):G)=(y:G) := by
    rw [site_cast _ _ _ (mem_range.mp (mem_filter.mp hz).1),ZMod.natCast_zmod_val]
    change u*(z:G)+v=0 at zero
    linear_combination eq-zero
  have same := congrArg ZMod.val cast_
  rwa [ZMod.val_natCast_of_lt (show site u.val z x<101 from Nat.mod_lt _ (by decide)),
    ZMod.val_natCast_of_lt (mem_range.mp (fits hy))] at same

def exceptions (m : ℕ) : List ℕ := if m=99 then List.ofFn word else []

def originPage (root u z : ℕ) : Bool :=
  let w := cut root u z
  (List.range 73).all (fun offset =>
    let m:=28+offset
    check m (exceptions m) (choose m) 3 w)

def page (i : Fin 16) (u : ℕ) : Bool :=
  (active (parent i)).all (originPage (parent i) u)

private theorem ordinaryDigits : ∀i : Fin 4,digits 101 (word i)=ordinary i := by decide +kernel

theorem classify_cut (i : Fin 16) (u z m : ℕ) (S : Finset ℕ)
    (checked : originPage (parent i) u z=true) (short : m<101) (fits : S⊆range m) (anchor : 0∈S)
    (large : 28≤S.card) (free : CyclicFree 4 m (Lift (S:Set ℕ)))
    (sub : S⊆digits 101 (cut (parent i) u z)) :
    m=99 ∧ ∃j : Fin 4,S=ordinary j := by
  have lo : 28≤m := by simpa using large.trans (card_le_card fits)
  have tested := List.all_eq_true.mp checked (m-28) (List.mem_range.mpr (show m-28<73 by omega))
  change check (28+(m-28)) _ _ 3 _=true at tested
  rw [show 28+(m-28)=m by omega] at tested
  have cap : (digits 101 (cut (parent i) u z)).card≤S.card+3 := by
    rw [digits_cut]
    have h := card_image_le (s:=digits 101 (parent i)) (f:=site u z)
    rw [(baseCorrect i).2] at h
    omega
  obtain ⟨w,hw,hS⟩:=sound m _ _ 3 _ S sub anchor fits (good_of_cyclic free) cap tested
  by_cases same : m=99
  · simp only [exceptions,same,if_pos,List.mem_ofFn] at hw
    obtain ⟨j,rfl⟩:=hw
    exact ⟨same,j,hS.trans (ordinaryDigits j)⟩
  · simp [exceptions,same] at hw

theorem classify (i : Fin 16) (u v : G) (m : ℕ) (S : Finset ℕ)
    (checked : page i u.val=true) (short : m<101) (fits : S⊆range m) (anchor : 0∈S)
    (large : 28≤S.card) (free : CyclicFree 4 m (Lift (S:Set ℕ)))
    (contained : S.image (fun x : ℕ => (x:G))⊆Erdos142Moments.image (representative i) u v) :
    m=99 ∧ ∃j : Fin 4,S=ordinary j := by
  have relaxed : S⊆range 101 := fits.trans (range_mono (by omega))
  obtain ⟨z,hz,sub⟩:=normalize i u v S relaxed anchor contained
  exact classify_cut i u.val z m S (List.all_eq_true.mp checked z hz) short fits anchor large free sub

#print axioms normalize
#print axioms classify
end Erdos142CutPages
