import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Sort

/-!
# Local exchanges in a four-progression-free subset of [1,147]

Bit i represents the integer i (bit zero is unused). The seed mask is the
60-point witness of Connor Anderson, discussed in Left to Solve note 182124.
Source of the seed:
https://github.com/connoranderson/open-math-agents/blob/144a81c914075b925a8d033987651b5767414d35/research/erdos-142/finite-progression-free-bounds.lean#L160

The new theorems are `exact_insertion_cost`, `attainable_triples_iff`,
`exact_profile_through_five`, and `ten_deletions_witness`. The mask certificate
for the known lower bound also links the calculation to the catalogue's
`Set.IsAPOfLengthFree.maxCard`.

Tested with Lean 4.33.1 and google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Every finite certificate in
this file is checked by kernel reduction. No external search oracle is assumed.
-/

namespace Erdos142Local

def seedMask : ℕ := 219788976763960750840486293008625178652052942

def members (mask : ℕ) : Finset ℕ :=
  (Finset.Icc 1 147).filter (fun i => mask.testBit i)

abbrev seed := members seedMask

def starts (mask d : ℕ) : ℕ :=
  mask &&& (mask >>> d) &&& (mask >>> (2*d)) &&& (mask >>> (3*d))

def safe (mask : ℕ) : Bool :=
  (List.range 48).all fun j => starts mask (j+1) == 0

structure Run where
  start : ℕ
  step : ℕ
  deriving Repr, DecidableEq

def Run.points (r : Run) : List ℕ :=
  [r.start, r.start+r.step, r.start+2*r.step, r.start+3*r.step]

private theorem run_isAP (r : Run) (hd : 0 < r.step) :
    ((r.points.toFinset : Finset ℕ) : Set ℕ).IsAPOfLength 4 := by
  rcases r with ⟨a, d⟩
  change 0 < d at hd
  refine ⟨a, d, ?_, ?_⟩
  · have hn : (Run.points ⟨a,d⟩).Nodup := by
      simp [Run.points]
      omega
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hn]
    rfl
  · ext z
    simp only [Finset.mem_coe, List.mem_toFinset]
    constructor
    · intro hz
      simp only [Run.points, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨2, by decide, by simp⟩
      · exact ⟨3, by decide, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      interval_cases i <;> simp [Run.points]

theorem safe_sound (mask : ℕ) (hs : safe mask = true) :
    ((members mask : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  rintro t hsub ⟨a, d, hc, ht⟩
  have hm (i : ℕ) (hi : i < 4) : a + i*d ∈ members mask := by
    apply hsub
    rw [ht]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  by_cases hd : d = 0
  · subst d
    have heq : t = {a} := by
      ext z
      rw [ht]
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by decide, by simp⟩
    simpa [heq] using hc.ge
  · have h₀ := Finset.mem_filter.mp (hm 0 (by decide))
    have h₁ := Finset.mem_filter.mp (hm 1 (by decide))
    have h₂ := Finset.mem_filter.mp (hm 2 (by decide))
    have h₃ := Finset.mem_filter.mp (hm 3 (by decide))
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp h₀.1).1
    have he := (Finset.mem_Icc.mp h₃.1).2
    have hindex : d-1 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have hz := List.all_eq_true.mp hs (d-1) hindex
    have hz' : starts mask d = 0 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using hz
    have hb : (starts mask d).testBit a = true := by
      simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      exact ⟨⟨⟨by simpa using h₀.2, by simpa [Nat.add_comm] using h₁.2⟩,
          by simpa [Nat.add_comm] using h₂.2⟩, by simpa [Nat.add_comm] using h₃.2⟩
    simp [hz'] at hb

theorem seed_lower_bound : 60 ≤ Set.IsAPOfLengthFree.maxCard 4 147 := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 147).card, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA
  · exact ⟨seed, Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩

/-- To insert the prescribed points, the removed old points must hit every
listed progression after its prescribed points are omitted. -/
def blockers (prescribed : List ℕ) (runs : List Run) : List (List ℕ) :=
  runs.map fun r => r.points.filter fun i => !prescribed.contains i

def inSeed (i : ℕ) : Bool := decide (1 ≤ i ∧ i ≤ 147) && seedMask.testBit i

private theorem inSeed_iff (i : ℕ) : inSeed i = true ↔ i ∈ seed := by
  simp [inSeed, members]

def validRuns (prescribed : List ℕ) (runs : List Run) : Bool :=
  runs.all fun r => 0 < r.step && r.points.all
    (fun i => prescribed.contains i || inSeed i)

def Hits (D : Finset ℕ) (edges : List (List ℕ)) : Prop :=
  ∀ e ∈ edges, ∃ a ∈ e, a ∈ D

theorem hits_of_free {T : Finset ℕ} {X : List ℕ} {runs : List Run}
    (hT : (T : Set ℕ).IsAPOfLengthFree 4) (hX : ∀ x ∈ X, x ∈ T)
    (hv : validRuns X runs = true) : Hits (seed \ T) (blockers X runs) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have hrow := List.all_eq_true.mp hv r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hd, allowed⟩ := hrow
  have hmiss : ∃ a ∈ r.points, a ∉ T := by
    by_contra! hall
    have hbad := hT (↑r.points.toFinset) (fun y hy => hall y (List.mem_toFinset.mp hy))
      (run_isAP r (by simpa using hd))
    exact (by decide : ¬ ((4 : ℕ∞) ≤ 1)) hbad
  obtain ⟨a, ha, haT⟩ := hmiss
  have haX : a ∉ X := fun h => haT (hX a h)
  have haseed : a ∈ seed := (inSeed_iff a).mp (by simpa [haX] using List.all_eq_true.mp allowed a ha)
  exact ⟨a, List.mem_filter.mpr ⟨ha, by simp [haX]⟩, Finset.mem_sdiff.mpr ⟨haseed, haT⟩⟩

/-- A bounded transversal check. For a nonempty family some point of the first
edge must be deleted. Whichever point it is, recurse on the unhit edges. -/
def needs : ℕ → List (List ℕ) → Bool
  | 0, _ => true
  | _+1, [] => false
  | b+1, e :: es => e.all fun a => needs b (es.filter fun f => !f.contains a)

theorem needs_sound {b : ℕ} {es : List (List ℕ)} {D : Finset ℕ}
    (hc : needs b es = true) (hh : Hits D es) : b ≤ D.card := by
  induction b generalizing es D with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨a, ha, hD⟩ := hh e (by simp)
      have hrec := List.all_eq_true.mp hc a ha
      have hhit : Hits (D.erase a) (es.filter fun f => !f.contains a) := by
        intro f hf
        obtain ⟨hfmem, hfnot⟩ := List.mem_filter.mp hf
        obtain ⟨y, hy, hyD⟩ := hh f (by simp [hfmem])
        have ha' : a ∉ f := by simpa using hfnot
        exact ⟨y, hy, Finset.mem_erase.mpr ⟨fun heq => ha' (heq ▸ hy), hyD⟩⟩
      have bound := ih hrec hhit
      have card := Finset.card_erase_add_one hD
      omega

/-! ## Certificates for the 87 individual points -/


structure Site where
  point : ℕ
  cost : ℕ
  model : ℕ
  runs : List Run

private def site4 : Site := ⟨4, 3, 219788976763960750840486293008625178643664284, [⟨1,1⟩, ⟨2,2⟩, ⟨4,2⟩, ⟨1,3⟩, ⟨4,19⟩]⟩

private def site5 : Site := ⟨5, 3, 219788976763960750840486293008625041213097326, [⟨5,1⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨5,6⟩, ⟨5,32⟩]⟩

private def site9 : Site := ⟨9, 3, 219788976763960750840486293008620780605411022, [⟨6,1⟩, ⟨7,1⟩, ⟨8,1⟩, ⟨1,8⟩, ⟨9,8⟩, ⟨9,33⟩]⟩

private def site12 : Site := ⟨12, 4, 219788976763960750840486293008625161467993482, [⟨6,2⟩, ⟨2,5⟩, ⟨7,5⟩, ⟨2,10⟩, ⟨12,10⟩, ⟨1,11⟩, ⟨12,22⟩]⟩

private def site13 : Site := ⟨13, 4, 219788976763960750840486293008343566236265926, [⟨13,4⟩, ⟨3,10⟩, ⟨1,12⟩, ⟨13,24⟩, ⟨13,35⟩]⟩

private def site14 : Site := ⟨14, 6, 219788976763960750840486293008343565967969474, [⟨8,3⟩, ⟨2,4⟩, ⟨7,7⟩, ⟨3,11⟩, ⟨14,14⟩, ⟨14,23⟩, ⟨14,34⟩]⟩

private def site15 : Site := ⟨15, 3, 219788976763960750840486293008625178584976836, [⟨3,4⟩, ⟨1,7⟩, ⟨15,11⟩]⟩

private def site16 : Site := ⟨16, 5, 219788976763960750840486293008625088457802190, [⟨1,5⟩, ⟨6,5⟩, ⟨11,5⟩, ⟨10,6⟩, ⟨16,6⟩, ⟨7,9⟩, ⟨6,10⟩, ⟨16,16⟩, ⟨16,20⟩]⟩

private def site18 : Site := ⟨18, 5, 219788976763960750840486293008343566161151438, [⟨18,5⟩, ⟨11,7⟩, ⟨2,8⟩, ⟨10,8⟩, ⟨18,8⟩, ⟨3,15⟩, ⟨18,19⟩, ⟨18,30⟩]⟩

private def site19 : Site := ⟨19, 4, 219788976763960750840486291783646079737269710, [⟨17,2⟩, ⟨19,2⟩, ⟨19,3⟩, ⟨1,9⟩, ⟨10,9⟩, ⟨19,37⟩, ⟨19,41⟩]⟩

private def site20 : Site := ⟨20, 2, 219788976763960750840486293008625178644712846, [⟨20,1⟩, ⟨17,3⟩, ⟨6,14⟩]⟩

private def site24 : Site := ⟨24, 4, 219788976763960750840486291855703673785159110, [⟨21,1⟩, ⟨22,1⟩, ⟨23,1⟩, ⟨22,2⟩, ⟨24,4⟩, ⟨3,7⟩, ⟨24,12⟩, ⟨6,18⟩, ⟨24,18⟩]⟩

private def site27 : Site := ⟨27, 6, 219788976763960750840486144281751080174357902, [⟨25,1⟩, ⟨21,2⟩, ⟨17,5⟩, ⟨22,5⟩, ⟨27,5⟩, ⟨7,10⟩, ⟨6,21⟩, ⟨27,33⟩, ⟨27,40⟩]⟩

private def site29 : Site := ⟨29, 4, 219788976763960750840486293008625179146979786, [⟨23,3⟩, ⟨17,4⟩, ⟨21,4⟩, ⟨25,4⟩, ⟨11,6⟩, ⟨10,19⟩, ⟨2,27⟩]⟩

private def site30 : Site := ⟨30, 4, 219788976763636232286827866281841954650197454, [⟨26,2⟩, ⟨28,2⟩, ⟨30,2⟩, ⟨22,4⟩, ⟨30,6⟩, ⟨30,26⟩, ⟨30,39⟩]⟩

private def site31 : Site := ⟨31, 5, 219788976763960750840486219221648868775169422, [⟨31,1⟩, ⟨22,3⟩, ⟨25,3⟩, ⟨28,3⟩, ⟨21,5⟩, ⟨1,10⟩, ⟨6,25⟩, ⟨31,35⟩]⟩

private def site35 : Site := ⟨35, 6, 219788976763960750840486293008625195825629326, [⟨32,1⟩, ⟨33,1⟩, ⟨34,1⟩, ⟨21,7⟩, ⟨8,9⟩, ⟨22,13⟩, ⟨10,25⟩, ⟨6,29⟩]⟩

private def site38 : Site := ⟨38, 4, 219788976763960750840476848275659709936176588, [⟨32,2⟩, ⟨23,5⟩, ⟨3,35⟩, ⟨38,35⟩, ⟨1,37⟩]⟩

private def site39 : Site := ⟨39, 5, 219788976763960750840448514076762762651897290, [⟨33,3⟩, ⟨6,11⟩, ⟨22,17⟩, ⟨17,22⟩, ⟨3,36⟩, ⟨39,36⟩, ⟨2,37⟩]⟩

private def site40 : Site := ⟨40, 3, 219788976763960750840486293008344802918534602, [⟨28,4⟩, ⟨22,6⟩, ⟨32,8⟩, ⟨40,8⟩, ⟨2,38⟩]⟩

private def site41 : Site := ⟨41, 5, 219788976763960750840486290702784368461481350, [⟨17,8⟩, ⟨11,15⟩, ⟨3,19⟩, ⟨1,20⟩, ⟨21,20⟩, ⟨41,20⟩, ⟨6,35⟩]⟩

private def site43 : Site := ⟨43, 7, 219788976763960750840448514004713423541241932, [⟨10,11⟩, ⟨43,13⟩, ⟨7,18⟩, ⟨1,21⟩, ⟨22,21⟩, ⟨11,32⟩, ⟨43,32⟩, ⟨8,35⟩, ⟨1,42⟩]⟩

private def site44 : Site := ⟨44, 5, 219788976763960750840410735144916856514675014, [⟨11,11⟩, ⟨28,16⟩, ⟨44,32⟩, ⟨10,34⟩, ⟨7,37⟩, ⟨3,41⟩]⟩

private def site45 : Site := ⟨45, 6, 219788976763960750840184061553756688472870350, [⟨23,11⟩, ⟨34,11⟩, ⟨45,11⟩, ⟨7,19⟩, ⟨26,19⟩, ⟨1,22⟩, ⟨21,24⟩, ⟨17,28⟩, ⟨45,33⟩]⟩

private def site46 : Site := ⟨46, 5, 219788976763960750840486292936637953022755278, [⟨26,10⟩, ⟨36,10⟩, ⟨46,10⟩, ⟨10,12⟩, ⟨10,18⟩, ⟨28,18⟩, ⟨6,20⟩, ⟨11,35⟩, ⟨10,36⟩]⟩

private def site47 : Site := ⟨47, 6, 219788976763960750840486293008765885807201732, [⟨32,5⟩, ⟨8,13⟩, ⟨21,13⟩, ⟨34,13⟩, ⟨33,14⟩, ⟨2,15⟩, ⟨28,19⟩, ⟨3,22⟩, ⟨1,46⟩]⟩

private def site49 : Site := ⟨49, 7, 219788976763960750840146280316578500641294796, [⟨25,12⟩, ⟨37,12⟩, ⟨49,12⟩, ⟨10,13⟩, ⟨1,16⟩, ⟨32,17⟩, ⟨1,24⟩, ⟨23,26⟩, ⟨49,26⟩, ⟨49,29⟩, ⟨17,32⟩]⟩

private def site50 : Site := ⟨50, 5, 219788976763960750838068441370521734310006094, [⟨26,8⟩, ⟨8,14⟩, ⟨22,14⟩, ⟨36,14⟩, ⟨34,16⟩, ⟨50,31⟩, ⟨17,33⟩, ⟨7,43⟩]⟩

private def site51 : Site := ⟨51, 6, 219788976763960750825903550371877714598694350, [⟨51,5⟩, ⟨33,9⟩, ⟨42,9⟩, ⟨51,9⟩, ⟨6,15⟩, ⟨21,15⟩, ⟨36,15⟩, ⟨1,25⟩, ⟨26,25⟩, ⟨51,25⟩, ⟨21,30⟩, ⟨51,31⟩, ⟨51,32⟩]⟩

private def site52 : Site := ⟨52, 3, 219788976763960750835650589662612667538476494, [⟨48,4⟩, ⟨52,4⟩, ⟨22,10⟩, ⟨7,15⟩, ⟨22,15⟩, ⟨37,15⟩, ⟨22,30⟩, ⟨52,30⟩]⟩

private def site53 : Site := ⟨53, 6, 219788976753576157118580344186298103207431622, [⟨42,11⟩, ⟨21,16⟩, ⟨37,16⟩, ⟨53,16⟩, ⟨33,20⟩, ⟨53,20⟩, ⟨3,25⟩, ⟨53,29⟩, ⟨23,30⟩, ⟨53,30⟩]⟩

private def site54 : Site := ⟨54, 5, 219788976763960750801800666798685570514160078, [⟨36,6⟩, ⟨42,6⟩, ⟨48,6⟩, ⟨42,12⟩, ⟨10,22⟩, ⟨25,29⟩, ⟨23,31⟩, ⟨54,31⟩]⟩

private def site55 : Site := ⟨55, 6, 219788976763960750825979180903435412032196046, [⟨55,6⟩, ⟨55,9⟩, ⟨32,23⟩, ⟨1,27⟩, ⟨55,28⟩, ⟨25,30⟩, ⟨17,38⟩]⟩

private def site57 : Site := ⟨57, 3, 219788976763960740936965978869416688263237070, [⟨48,9⟩, ⟨57,12⟩, ⟨57,18⟩, ⟨7,25⟩, ⟨32,25⟩]⟩

private def site58 : Site := ⟨58, 5, 219788976763960750801800664763344403401148878, [⟨58,3⟩, ⟨58,9⟩, ⟨10,16⟩, ⟨10,24⟩, ⟨8,25⟩, ⟨33,25⟩, ⟨58,27⟩, ⟨23,35⟩]⟩

private def site59 : Site := ⟨59, 6, 219788976763960750792129260800496365819923918, [⟨59,8⟩, ⟨26,11⟩, ⟨8,17⟩, ⟨25,17⟩, ⟨42,17⟩, ⟨59,24⟩, ⟨7,26⟩, ⟨33,26⟩, ⟨59,26⟩, ⟨25,34⟩, ⟨17,42⟩]⟩

private def site62 : Site := ⟨62, 5, 219788976763960750801725112375995644545994190, [⟨60,2⟩, ⟨62,7⟩, ⟨34,14⟩, ⟨2,20⟩, ⟨22,20⟩, ⟨62,23⟩, ⟨23,39⟩]⟩

private def site63 : Site := ⟨63, 4, 219788976763960740936965397653144648984694222, [⟨60,3⟩, ⟨63,6⟩, ⟨63,10⟩, ⟨33,15⟩, ⟨48,15⟩, ⟨63,15⟩, ⟨3,30⟩, ⟨25,38⟩]⟩

private def site65 : Site := ⟨65, 2, 219788976763960750840486309149526243147910606, [⟨64,1⟩, ⟨61,4⟩]⟩

private def site68 : Site := ⟨68, 6, 219788976763960740936956752975645521431629006, [⟨66,1⟩, ⟨56,4⟩, ⟨68,5⟩, ⟨61,7⟩, ⟨8,20⟩, ⟨68,25⟩]⟩

private def site70 : Site := ⟨70, 5, 219788976763960740936966993296507024626027982, [⟨61,3⟩, ⟨64,3⟩, ⟨67,3⟩, ⟨64,6⟩, ⟨28,14⟩, ⟨70,23⟩, ⟨33,37⟩]⟩

private def site71 : Site := ⟨71, 5, 219788976763960740936967657379293687028256202, [⟨67,2⟩, ⟨69,2⟩, ⟨56,5⟩, ⟨61,5⟩, ⟨66,5⟩, ⟨64,7⟩, ⟨60,11⟩, ⟨71,22⟩, ⟨2,23⟩]⟩

private def site72 : Site := ⟨72, 5, 219788976763960750840453162655987115162209742, [⟨66,3⟩, ⟨69,3⟩, ⟨72,3⟩, ⟨60,6⟩, ⟨48,8⟩, ⟨36,12⟩, ⟨2,35⟩, ⟨37,35⟩, ⟨36,36⟩]⟩

private def site74 : Site := ⟨74, 3, 219788976763960740936975422305627214142639566, [⟨73,1⟩, ⟨60,7⟩, ⟨74,19⟩]⟩

private def site77 : Site := ⟨77, 4, 219788976763960750801913413280731159794421198, [⟨75,1⟩, ⟨69,4⟩, ⟨73,4⟩, ⟨61,8⟩, ⟨69,8⟩, ⟨77,8⟩, ⟨7,35⟩, ⟨42,35⟩]⟩

private def site79 : Site := ⟨79, 3, 219788976763960750802395684957798620358379982, [⟨79,2⟩, ⟨73,3⟩, ⟨76,3⟩, ⟨61,6⟩, ⟨67,6⟩, ⟨10,23⟩]⟩

private def site80 : Site := ⟨80, 4, 219788976763960750836859515549499816142834894, [⟨80,1⟩, ⟨76,2⟩, ⟨32,16⟩, ⟨23,19⟩, ⟨8,24⟩, ⟨48,32⟩]⟩

private def site84 : Site := ⟨84, 6, 219788976763960750854955473960284509939305934, [⟨81,1⟩, ⟨82,1⟩, ⟨75,3⟩, ⟨66,9⟩, ⟨67,17⟩, ⟨61,23⟩, ⟨36,24⟩, ⟨28,28⟩, ⟨56,28⟩]⟩

private def site86 : Site := ⟨86, 5, 219788976763958215616657068180513758285794766, [⟨56,10⟩, ⟨86,15⟩, ⟨42,22⟩, ⟨64,22⟩, ⟨11,25⟩, ⟨36,25⟩, ⟨61,25⟩, ⟨8,26⟩, ⟨34,26⟩, ⟨26,30⟩]⟩

private def site87 : Site := ⟨87, 6, 219788976763798491715972284724946623510220238, [⟨81,2⟩, ⟨69,6⟩, ⟨75,6⟩, ⟨60,9⟩, ⟨73,14⟩, ⟨67,20⟩, ⟨87,20⟩, ⟨61,26⟩, ⟨6,27⟩, ⟨25,31⟩]⟩

private def site88 : Site := ⟨88, 6, 219788976763960751149668459173747643847412942, [⟨73,5⟩, ⟨78,5⟩, ⟨69,19⟩, ⟨64,24⟩, ⟨7,27⟩, ⟨34,27⟩, ⟨61,27⟩, ⟨32,28⟩, ⟨60,28⟩, ⟨8,40⟩]⟩

private def site89 : Site := ⟨89, 4, 219788976763960751457038459787106959107427662, [⟨81,4⟩, ⟨56,11⟩, ⟨60,29⟩, ⟨7,41⟩]⟩

private def site90 : Site := ⟨90, 6, 219788976763636233524767149178657681401056710, [⟨69,7⟩, ⟨56,17⟩, ⟨90,18⟩, ⟨48,21⟩, ⟨67,23⟩, ⟨64,26⟩, ⟨3,29⟩]⟩

private def site91 : Site := ⟨91, 4, 219788976763960753313948353919459806712827342, [⟨67,8⟩, ⟨64,9⟩, ⟨81,10⟩, ⟨67,24⟩, ⟨10,27⟩, ⟨37,27⟩, ⟨21,35⟩]⟩

private def site92 : Site := ⟨92, 5, 219788976763960755792236930477282739512937678, [⟨60,16⟩, ⟨73,19⟩, ⟨17,25⟩, ⟨66,26⟩, ⟨8,28⟩]⟩

private def site94 : Site := ⟨94, 6, 219788976722422395779172742610682097707388362, [⟨94,7⟩, ⟨67,9⟩, ⟨76,18⟩, ⟨37,19⟩, ⟨56,19⟩, ⟨73,21⟩, ⟨28,33⟩, ⟨26,34⟩, ⟨2,46⟩]⟩

private def site95 : Site := ⟨95, 8, 219788976761362106724099087266072357310172364, [⟨95,6⟩, ⟨56,13⟩, ⟨69,13⟩, ⟨95,16⟩, ⟨61,17⟩, ⟨8,29⟩, ⟨2,31⟩, ⟨33,31⟩, ⟨25,35⟩, ⟨1,47⟩]⟩

private def site96 : Site := ⟨96, 8, 219788636471209315371936652910666574672825806, [⟨85,11⟩, ⟨66,15⟩, ⟨81,15⟩, ⟨96,16⟩, ⟨96,17⟩, ⟨42,18⟩, ⟨36,20⟩, ⟨56,20⟩, ⟨76,20⟩, ⟨6,30⟩, ⟨36,30⟩, ⟨32,32⟩, ⟨26,35⟩]⟩

private def site97 : Site := ⟨97, 5, 219788976758768612438200343443390449729015246, [⟨61,12⟩, ⟨69,14⟩, ⟨67,15⟩, ⟨82,15⟩, ⟨97,15⟩, ⟨76,21⟩, ⟨7,30⟩, ⟨37,30⟩]⟩

private def site98 : Site := ⟨98, 6, 219788636476401849956138040616093533828419022, [⟨98,10⟩, ⟨98,14⟩, ⟨83,15⟩, ⟨98,15⟩, ⟨64,17⟩, ⟨23,25⟩, ⟨2,32⟩, ⟨34,32⟩, ⟨22,38⟩]⟩

private def site99 : Site := ⟨99, 3, 219788976722423009758822159867413822770908622, [⟨85,14⟩, ⟨67,16⟩, ⟨83,16⟩, ⟨99,16⟩, ⟨23,38⟩]⟩

private def site100 : Site := ⟨100, 5, 219092078476507936474392182089135672879353294, [⟨100,13⟩, ⟨85,15⟩, ⟨64,18⟩, ⟨82,18⟩, ⟨34,22⟩, ⟨1,33⟩, ⟨28,36⟩, ⟨22,39⟩]⟩

private def site102 : Site := ⟨102, 5, 219788976680889071706329963869743219833179590, [⟨102,14⟩, ⟨21,27⟩, ⟨3,33⟩, ⟨32,35⟩, ⟨26,38⟩]⟩

private def site103 : Site := ⟨103, 4, 219788976712047923459930397825566449661513166, [⟨103,4⟩, ⟨103,5⟩, ⟨73,10⟩, ⟨83,10⟩, ⟨103,12⟩, ⟨25,39⟩]⟩

private def site104 : Site := ⟨104, 6, 219788976639365908640418378315858679854925262, [⟨104,4⟩, ⟨82,11⟩, ⟨93,11⟩, ⟨104,11⟩, ⟨104,12⟩, ⟨60,22⟩, ⟨11,31⟩, ⟨34,35⟩, ⟨28,38⟩]⟩

private def site105 : Site := ⟨105, 3, 219788976431694316713464035521867940165193166, [⟨69,12⟩, ⟨105,13⟩, ⟨61,22⟩]⟩

private def site106 : Site := ⟨106, 6, 219788976348658131796114670889079451838189006, [⟨101,5⟩, ⟨106,10⟩, ⟨106,12⟩, ⟨64,21⟩, ⟨37,23⟩, ⟨56,25⟩, ⟨32,37⟩]⟩

private def site109 : Site := ⟨109, 4, 219788976429706640533621138194306343867911628, [⟨107,2⟩, ⟨109,2⟩, ⟨109,3⟩, ⟨85,8⟩, ⟨109,9⟩, ⟨37,24⟩, ⟨1,36⟩]⟩

private def site110 : Site := ⟨110, 5, 219788976754874221434530030303592550079008206, [⟨110,1⟩, ⟨107,3⟩, ⟨76,17⟩, ⟨93,17⟩, ⟨56,27⟩, ⟨8,34⟩, ⟨42,34⟩, ⟨36,37⟩]⟩

private def site114 : Site := ⟨114, 6, 219788976769150512397820664106013612560223630, [⟨111,1⟩, ⟨112,1⟩, ⟨113,1⟩, ⟨112,2⟩, ⟨101,13⟩, ⟨56,29⟩, ⟨48,33⟩, ⟨6,36⟩]⟩

private def site117 : Site := ⟨117, 3, 219788806747392414976089834110243015963577806, [⟨115,1⟩, ⟨111,2⟩, ⟨107,10⟩, ⟨117,10⟩, ⟨69,16⟩]⟩

private def site119 : Site := ⟨119, 2, 219788977428409954154914559638334137375526350, [⟨107,4⟩, ⟨101,6⟩, ⟨107,12⟩, ⟨83,18⟩]⟩

private def site120 : Site := ⟨120, 5, 219788637810497307128444498745606839606578630, [⟨108,4⟩, ⟨112,8⟩, ⟨120,8⟩, ⟨82,19⟩, ⟨66,27⟩, ⟨3,39⟩]⟩

private def site121 : Site := ⟨121, 3, 219788894346630180015966888885253951535058382, [⟨112,3⟩, ⟨111,5⟩, ⟨116,5⟩, ⟨121,5⟩, ⟨112,9⟩, ⟨101,10⟩, ⟨61,20⟩]⟩

private def site122 : Site := ⟨122, 5, 219788981738178606015650704682037668638492106, [⟨118,4⟩, ⟨101,7⟩, ⟨113,9⟩, ⟨11,37⟩, ⟨2,40⟩]⟩

private def site123 : Site := ⟨123, 4, 219784903998997072140879829031827829724155342, [⟨108,5⟩, ⟨113,5⟩, ⟨116,7⟩, ⟨123,7⟩, ⟨107,8⟩, ⟨115,8⟩, ⟨123,8⟩, ⟨78,15⟩]⟩

private def site124 : Site := ⟨124, 3, 219787636902140999644984174516204758771043788, [⟨124,2⟩, ⟨112,6⟩, ⟨118,6⟩, ⟨124,6⟩, ⟨78,23⟩, ⟨1,41⟩]⟩

private def site125 : Site := ⟨125, 2, 219614709656801365229885112287794184356761038, [⟨125,1⟩, ⟨125,6⟩, ⟨101,12⟩]⟩

private def site129 : Site := ⟨129, 4, 219789317046162867297399772277995839810571726, [⟨126,1⟩, ⟨127,1⟩, ⟨128,1⟩, ⟨107,11⟩, ⟨101,14⟩, ⟨75,18⟩, ⟨93,18⟩]⟩

private def site132 : Site := ⟨132, 3, 219532999353444474881345969460184631014985166, [⟨126,2⟩, ⟨128,4⟩, ⟨132,4⟩, ⟨127,5⟩, ⟨132,5⟩]⟩

private def site133 : Site := ⟨133, 4, 219712668443178730390045186519942727901253070, [⟨127,3⟩, ⟨130,3⟩, ⟨133,3⟩, ⟨126,7⟩, ⟨73,20⟩, ⟨37,32⟩]⟩

private def site134 : Site := ⟨134, 3, 219636529931273171462625732886486387385306574, [⟨128,3⟩, ⟨131,3⟩, ⟨134,3⟩, ⟨118,8⟩, ⟨56,26⟩]⟩

private def site135 : Site := ⟨135, 2, 219135634619472548990636613762356175096122830, [⟨127,4⟩, ⟨131,4⟩, ⟨135,4⟩, ⟨33,34⟩]⟩

private def site138 : Site := ⟨138, 4, 218656517046523349080421755588309098023751110, [⟨136,1⟩, ⟨137,1⟩, ⟨136,2⟩, ⟨138,2⟩, ⟨108,10⟩, ⟨48,30⟩, ⟨3,45⟩]⟩

private def site141 : Site := ⟨141, 5, 216304400256098610740005471184867616176082382, [⟨139,1⟩, ⟨140,1⟩, ⟨141,1⟩, ⟨137,2⟩, ⟨126,5⟩, ⟨42,33⟩, ⟨21,40⟩]⟩

private def site145 : Site := ⟨145, 2, 258815280529082342391944831759808046217432526, [⟨142,1⟩, ⟨136,3⟩, ⟨118,9⟩]⟩

private def site146 : Site := ⟨146, 3, 307598160900098329723725941650690160814327246, [⟨140,2⟩, ⟨137,3⟩, ⟨116,10⟩, ⟨101,15⟩, ⟨11,45⟩]⟩

/-- An explicit model and a family of obstructing progressions for each outsider. -/
def sites : List Site := [
  site4, site5, site9, site12, site13, site14, site15, site16, site18, site19, site20, site24, site27, site29, site30, site31, site35, site38, site39, site40, site41, site43, site44, site45, site46, site47, site49, site50, site51, site52, site53, site54, site55, site57, site58, site59, site62, site63, site65, site68, site70, site71, site72, site74, site77, site79, site80, site84, site86, site87, site88, site89, site90, site91, site92, site94, site95, site96, site97, site98, site99, site100, site102, site103, site104, site105, site106, site109, site110, site114, site117, site119, site120, site121, site122, site123, site124, site125, site129, site132, site133, site134, site135, site138, site141, site145, site146]


set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def Site.check (c : Site) : Bool :=
  validRuns [c.point] c.runs && needs c.cost (blockers [c.point] c.runs) &&
  safe c.model && decide (members c.model \ seed = {c.point}) &&
  decide ((seed \ members c.model).card = c.cost)

private theorem site_cons {x : Site} {xs : List Site} (hx : Site.check x = true)
    (hs : xs.all Site.check = true) : (x::xs).all Site.check = true := by simp [hx,hs]

private theorem ok4 : Site.check site4 = true := by decide +kernel
private theorem ok5 : Site.check site5 = true := by decide +kernel
private theorem ok9 : Site.check site9 = true := by decide +kernel
private theorem ok12 : Site.check site12 = true := by decide +kernel
private theorem ok13 : Site.check site13 = true := by decide +kernel
private theorem ok14 : Site.check site14 = true := by decide +kernel
private theorem ok15 : Site.check site15 = true := by decide +kernel
private theorem ok16 : Site.check site16 = true := by decide +kernel
private theorem ok18 : Site.check site18 = true := by decide +kernel
private theorem ok19 : Site.check site19 = true := by decide +kernel
private theorem ok20 : Site.check site20 = true := by decide +kernel
private theorem ok24 : Site.check site24 = true := by decide +kernel
private theorem ok27 : Site.check site27 = true := by decide +kernel
private theorem ok29 : Site.check site29 = true := by decide +kernel
private theorem ok30 : Site.check site30 = true := by decide +kernel
private theorem ok31 : Site.check site31 = true := by decide +kernel
private theorem ok35 : Site.check site35 = true := by decide +kernel
private theorem ok38 : Site.check site38 = true := by decide +kernel
private theorem ok39 : Site.check site39 = true := by decide +kernel
private theorem ok40 : Site.check site40 = true := by decide +kernel
private theorem ok41 : Site.check site41 = true := by decide +kernel
private theorem ok43 : Site.check site43 = true := by decide +kernel
private theorem ok44 : Site.check site44 = true := by decide +kernel
private theorem ok45 : Site.check site45 = true := by decide +kernel
private theorem ok46 : Site.check site46 = true := by decide +kernel
private theorem ok47 : Site.check site47 = true := by decide +kernel
private theorem ok49 : Site.check site49 = true := by decide +kernel
private theorem ok50 : Site.check site50 = true := by decide +kernel
private theorem ok51 : Site.check site51 = true := by decide +kernel
private theorem ok52 : Site.check site52 = true := by decide +kernel
private theorem ok53 : Site.check site53 = true := by decide +kernel
private theorem ok54 : Site.check site54 = true := by decide +kernel
private theorem ok55 : Site.check site55 = true := by decide +kernel
private theorem ok57 : Site.check site57 = true := by decide +kernel
private theorem ok58 : Site.check site58 = true := by decide +kernel
private theorem ok59 : Site.check site59 = true := by decide +kernel
private theorem ok62 : Site.check site62 = true := by decide +kernel
private theorem ok63 : Site.check site63 = true := by decide +kernel
private theorem ok65 : Site.check site65 = true := by decide +kernel
private theorem ok68 : Site.check site68 = true := by decide +kernel
private theorem ok70 : Site.check site70 = true := by decide +kernel
private theorem ok71 : Site.check site71 = true := by decide +kernel
private theorem ok72 : Site.check site72 = true := by decide +kernel
private theorem ok74 : Site.check site74 = true := by decide +kernel
private theorem ok77 : Site.check site77 = true := by decide +kernel
private theorem ok79 : Site.check site79 = true := by decide +kernel
private theorem ok80 : Site.check site80 = true := by decide +kernel
private theorem ok84 : Site.check site84 = true := by decide +kernel
private theorem ok86 : Site.check site86 = true := by decide +kernel
private theorem ok87 : Site.check site87 = true := by decide +kernel
private theorem ok88 : Site.check site88 = true := by decide +kernel
private theorem ok89 : Site.check site89 = true := by decide +kernel
private theorem ok90 : Site.check site90 = true := by decide +kernel
private theorem ok91 : Site.check site91 = true := by decide +kernel
private theorem ok92 : Site.check site92 = true := by decide +kernel
private theorem ok94 : Site.check site94 = true := by decide +kernel
private theorem ok95 : Site.check site95 = true := by decide +kernel
private theorem ok96 : Site.check site96 = true := by decide +kernel
private theorem ok97 : Site.check site97 = true := by decide +kernel
private theorem ok98 : Site.check site98 = true := by decide +kernel
private theorem ok99 : Site.check site99 = true := by decide +kernel
private theorem ok100 : Site.check site100 = true := by decide +kernel
private theorem ok102 : Site.check site102 = true := by decide +kernel
private theorem ok103 : Site.check site103 = true := by decide +kernel
private theorem ok104 : Site.check site104 = true := by decide +kernel
private theorem ok105 : Site.check site105 = true := by decide +kernel
private theorem ok106 : Site.check site106 = true := by decide +kernel
private theorem ok109 : Site.check site109 = true := by decide +kernel
private theorem ok110 : Site.check site110 = true := by decide +kernel
private theorem ok114 : Site.check site114 = true := by decide +kernel
private theorem ok117 : Site.check site117 = true := by decide +kernel
private theorem ok119 : Site.check site119 = true := by decide +kernel
private theorem ok120 : Site.check site120 = true := by decide +kernel
private theorem ok121 : Site.check site121 = true := by decide +kernel
private theorem ok122 : Site.check site122 = true := by decide +kernel
private theorem ok123 : Site.check site123 = true := by decide +kernel
private theorem ok124 : Site.check site124 = true := by decide +kernel
private theorem ok125 : Site.check site125 = true := by decide +kernel
private theorem ok129 : Site.check site129 = true := by decide +kernel
private theorem ok132 : Site.check site132 = true := by decide +kernel
private theorem ok133 : Site.check site133 = true := by decide +kernel
private theorem ok134 : Site.check site134 = true := by decide +kernel
private theorem ok135 : Site.check site135 = true := by decide +kernel
private theorem ok138 : Site.check site138 = true := by decide +kernel
private theorem ok141 : Site.check site141 = true := by decide +kernel
private theorem ok145 : Site.check site145 = true := by decide +kernel
private theorem ok146 : Site.check site146 = true := by decide +kernel

private theorem sites_checked : sites.all Site.check = true :=
  (site_cons ok4 (site_cons ok5 (site_cons ok9 (site_cons ok12 (site_cons ok13 (site_cons ok14 (site_cons ok15 (site_cons ok16 (site_cons ok18 (site_cons ok19 (site_cons ok20 (site_cons ok24 (site_cons ok27 (site_cons ok29 (site_cons ok30 (site_cons ok31 (site_cons ok35 (site_cons ok38 (site_cons ok39 (site_cons ok40 (site_cons ok41 (site_cons ok43 (site_cons ok44 (site_cons ok45 (site_cons ok46 (site_cons ok47 (site_cons ok49 (site_cons ok50 (site_cons ok51 (site_cons ok52 (site_cons ok53 (site_cons ok54 (site_cons ok55 (site_cons ok57 (site_cons ok58 (site_cons ok59 (site_cons ok62 (site_cons ok63 (site_cons ok65 (site_cons ok68 (site_cons ok70 (site_cons ok71 (site_cons ok72 (site_cons ok74 (site_cons ok77 (site_cons ok79 (site_cons ok80 (site_cons ok84 (site_cons ok86 (site_cons ok87 (site_cons ok88 (site_cons ok89 (site_cons ok90 (site_cons ok91 (site_cons ok92 (site_cons ok94 (site_cons ok95 (site_cons ok96 (site_cons ok97 (site_cons ok98 (site_cons ok99 (site_cons ok100 (site_cons ok102 (site_cons ok103 (site_cons ok104 (site_cons ok105 (site_cons ok106 (site_cons ok109 (site_cons ok110 (site_cons ok114 (site_cons ok117 (site_cons ok119 (site_cons ok120 (site_cons ok121 (site_cons ok122 (site_cons ok123 (site_cons ok124 (site_cons ok125 (site_cons ok129 (site_cons ok132 (site_cons ok133 (site_cons ok134 (site_cons ok135 (site_cons ok138 (site_cons ok141 (site_cons ok145 (site_cons ok146 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def cost (x : ℕ) : ℕ :=
  ((sites.find? (fun c => c.point == x)).map Site.cost).getD 0

/-- A point omitted by the original witness has precisely the listed insertion
cost. The lower bound allows arbitrary additional insertions as well. -/
theorem exact_insertion_cost {x : ℕ} (hx : x ∈ Finset.Icc 1 147) (hxM : x ∉ seed) :
    (∀ T : Finset ℕ, (T : Set ℕ).IsAPOfLengthFree 4 → x ∈ T → cost x ≤ (seed \ T).card) ∧
    ∃ T ⊆ Finset.Icc 1 147, (T : Set ℕ).IsAPOfLengthFree 4 ∧
      T \ seed = {x} ∧ (seed \ T).card = cost x := by
  have range_check : ∀ u : Fin 148, 1 ≤ u.val → inSeed u.val = false →
      (sites.find? (fun c => c.point == u.val)).isSome = true := by decide +kernel
  have hx' := Finset.mem_Icc.mp hx
  have hxfalse : inSeed x = false := by
    cases h : inSeed x
    · rfl
    · exact False.elim (hxM ((inSeed_iff x).mp h))
  have hfound := range_check ⟨x, by omega⟩ hx'.1 hxfalse
  cases he : sites.find? (fun c => c.point == x) with
  | none => simp [he] at hfound
  | some c =>
    have hc := List.mem_of_find?_eq_some he
    have hcx : c.point = x := by simpa using List.find?_some he
    have hcost : cost x = c.cost := by simp [cost, he]
    have hrow := List.all_eq_true.mp sites_checked c hc
    simp only [Site.check, Bool.and_eq_true, decide_eq_true_eq] at hrow
    obtain ⟨⟨⟨⟨hv, hneed⟩, hs⟩, hdiff⟩, hsize⟩ := hrow
    rw [hcost, ← hcx]
    constructor
    · intro T hT hxT
      exact needs_sound hneed (hits_of_free hT (by simpa using hxT) hv)
    · exact ⟨members c.model, Finset.filter_subset _ _, safe_sound _ hs, hdiff, hsize⟩


/-! ## Sound pruning for simultaneous insertions -/


/-- A greedy set of disjoint blockers is a quick lower certificate. -/
def packs : ℕ → List (List ℕ) → Bool
  | 0, _ => true
  | _+1, [] => false
  | b+1, e :: es => packs b (es.filter fun f => e.all fun a => !f.contains a)

private theorem packs_sound {b : ℕ} {es : List (List ℕ)} {D : Finset ℕ}
    (hc : packs b es = true) (hh : Hits D es) : b ≤ D.card := by
  induction b generalizing es D with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨a, ha, hD⟩ := hh e (by simp)
      have hhit : Hits (D.erase a) (es.filter fun f => e.all fun z => !f.contains z) := by
        intro f hf
        obtain ⟨hfmem, hdisj⟩ := List.mem_filter.mp hf
        obtain ⟨y, hy, hyD⟩ := hh f (by simp [hfmem])
        have ha' : a ∉ f := by simpa using List.all_eq_true.mp hdisj a ha
        exact ⟨y, hy, Finset.mem_erase.mpr ⟨fun heq => ha' (heq ▸ hy), hyD⟩⟩
      have bound := ih hc hhit
      have card := Finset.card_erase_add_one hD
      omega

/-- Decode a short list of progressions. Each 13-bit field stores start + 148*step. -/
private def decodeRuns : ℕ → ℕ → List Run
  | 0, _ => []
  | fuel+1, n =>
    if n = 0 then [] else
      let field := n % 8192
      ⟨field % 148, field / 148⟩ :: decodeRuns fuel (n / 8192)

private def blocked (r : ℕ) (X : List ℕ) (code : ℕ) : Bool :=
  let runs := decodeRuns 16 code
  let es := blockers X runs
  validRuns X runs && (packs (r+1) es || needs (r+1) es)

private theorem blocked_sound {r code : ℕ} {X : List ℕ} {T : Finset ℕ}
    (ht : (T : Set ℕ).IsAPOfLengthFree 4) (hX : ∀ x ∈ X, x ∈ T)
    (hd : (seed \ T).card ≤ r) : blocked r X code = false := by
  cases he : blocked r X code
  · rfl
  · change (_ && (_ || _)) = true at he
    simp only [Bool.and_eq_true, Bool.or_eq_true] at he
    obtain ⟨hv, hp | hn⟩ := he
    · have := packs_sound hp (hits_of_free ht hX hv)
      omega
    · have := needs_sound hn (hits_of_free ht hX hv)
      omega

/-- Each nonzero hint proposes progressions for one possible insertion. A bad
or missing hint cannot remove a feasible branch. -/
private def prune (r : ℕ) (chosen : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | xs, [] => xs
  | x::xs, k::ks =>
    let remaining := prune r chosen xs ks
    if k != 0 && blocked r (x::chosen) k then remaining else x::remaining

private theorem prune_sound {r : ℕ} {chosen : List ℕ} {T : Finset ℕ}
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ r)
    (hc : ∀ z ∈ chosen, z ∈ T) (options hints : List ℕ) {z : ℕ}
    (ho : z ∈ options) (hz : z ∈ T) : z ∈ prune r chosen options hints := by
  induction options generalizing hints with
  | nil => cases ho
  | cons x xs ih =>
    cases hints with
    | nil => exact ho
    | cons k ks =>
      rcases List.mem_cons.mp ho with h | h
      · subst x
        have hz' : ∀ a ∈ z::chosen, a ∈ T := by simpa using And.intro hz hc
        simp [prune, blocked_sound (code := k) hf hz' hd]
      · have htail := ih ks h
        simp only [prune]
        split <;> simp [htail]

private theorem join_pruning {r : ℕ} {X a b u v ga gb : List ℕ}
    (hlen : a.length = u.length) (ha : prune r X a u = ga) (hb : prune r X b v = gb) :
    prune r X (a ++ b) (u ++ v) = ga ++ gb := by
  rw [← ha, ← hb]
  clear ha hb
  induction a generalizing u with
  | nil =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst u
    rfl
  | cons x xs ih =>
    cases u with
    | nil => simp at hlen
    | cons k ks =>
      have hl : xs.length = ks.length := by simpa using hlen
      simp only [List.cons_append, prune]
      rw [ih hl]
      split <;> rfl

private inductive Guide where
  | node (hints : List ℕ) (children : List (ℕ × Guide))

private def sweep (r : ℕ) (accept : List ℕ → Bool) :
    ℕ → Guide → List ℕ → List ℕ → Bool
  | 0, _, _, chosen => accept chosen
  | n+1, .node hints children, options, chosen =>
    let good := prune r chosen options hints
    good.all fun x => sweep r accept n ((children.lookup x).getD (.node [] []))
      (good.filter (x < ·)) (x::chosen)

private theorem node_checked {r n : ℕ} {accept : List ℕ → Bool}
    {chosen options hints good : List ℕ} {kids : List (ℕ × Guide)}
    (hp : prune r chosen options hints = good)
    (hc : good.all (fun x => sweep r accept n ((kids.lookup x).getD (.node [] []))
      (good.filter (x < ·)) (x::chosen)) = true) :
    sweep r accept (n+1) (.node hints kids) options chosen = true := by
  simpa only [sweep, hp] using hc

private theorem check_cons {f : ℕ → Bool} {x : ℕ} {xs : List ℕ}
    (hx : f x = true) (hs : xs.all f = true) : (x::xs).all f = true := by
  simp [hx, hs]

private theorem sweep_sound {r : ℕ} {accept : List ℕ → Bool} {T : Finset ℕ}
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ r)
    (ys options chosen : List ℕ) (g : Guide) (hinc : ys.Pairwise (· < ·))
    (ho : ∀ x ∈ ys, x ∈ options) (ht : ∀ x ∈ ys, x ∈ T)
    (hc : ∀ x ∈ chosen, x ∈ T) (h : sweep r accept ys.length g options chosen = true) :
    accept (ys.reverse ++ chosen) = true := by
  induction ys generalizing options chosen g with
  | nil => simpa [sweep] using h
  | cons x xs ih =>
    rcases g with ⟨hints, kids⟩
    let good := prune r chosen options hints
    have allowed (z) (hz : z ∈ x::xs) : z ∈ good :=
      prune_sound hf hd hc options hints (ho z hz) (ht z hz)
    have hnext := List.all_eq_true.mp h x (allowed x (by simp))
    have hsorted := List.pairwise_cons.mp hinc
    have htail : ∀ z ∈ xs, z ∈ good.filter (x < ·) := by
      intro z hz
      exact List.mem_filter.mpr ⟨allowed z (by simp [hz]), by simpa using hsorted.1 z hz⟩
    have hmem : ∀ a ∈ x::chosen, a ∈ T := by simpa using And.intro (ht x (by simp)) hc
    have hsub := ih _ _ _ hsorted.2 htail (fun z hz => ht z (by simp [hz])) hmem hnext
    simpa using hsub

private def outside : List ℕ := (List.range 148).filter fun i => 0 < i && !inSeed i

private theorem outside_of_mem {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    {i : ℕ} (hi : i ∈ T \ seed) : i ∈ outside := by
  obtain ⟨hiT, hiM⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (hT hiT)
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨by omega, ?_⟩
  cases h : inSeed i
  · rfl
  · exact False.elim (hiM (by simpa [inSeed, members] using h))


private def tripleOK (z : List ℕ) : Bool := z == [125,117,99] || z == [145,125,99]


/-! ## Finite certificates for the four nontrivial searches and the empty search -/

private def start1 : List ℕ := []

private def guide1 : ℕ → Guide

  | _ => .node [] []

private def test1 (x : ℕ) : Bool := sweep 1 (fun _ => false) 0 (guide1 x) (start1.filter (x < ·)) [x]

private theorem verified1 : start1.all test1 = true :=
  rfl
private def start2 : List ℕ := [20,65,119,125,135,145]

private def hints2_20_0 : List ℕ := [14244102312,66387689640,18337743016,339923419304,97324875944]

private theorem v2_20_0 : prune 2 [20] [65,119,125,135,145] hints2_20_0 = [] := by decide +kernel

private def g2_20 : Guide := .node (hints2_20_0) []

private theorem p2_20 : sweep 2 (fun _ => false) 1 g2_20 [65,119,125,135,145] [20] = true := by
  apply node_checked (good := []) v2_20_0
  exact rfl

private def hints2_65_0 : List ℕ := [43823827625,18326069460,48256622804,97313202388]

private theorem v2_65_0 : prune 2 [65] [119,125,135,145] hints2_65_0 = [] := by decide +kernel

private def g2_65 : Guide := .node (hints2_65_0) []

private theorem p2_65 : sweep 2 (fun _ => false) 1 g2_65 [119,125,135,145] [65] = true := by
  apply node_checked (good := []) v2_65_0
  exact rfl

private def hints2_119_0 : List ℕ := [18328970211,126407484687,97315958603]

private theorem v2_119_0 : prune 2 [119] [125,135,145] hints2_119_0 = [] := by decide +kernel

private def g2_119 : Guide := .node (hints2_119_0) []

private theorem p2_119 : sweep 2 (fun _ => false) 1 g2_119 [125,135,145] [119] = true := by
  apply node_checked (good := []) v2_119_0
  exact rfl

private def hints2_125_0 : List ℕ := [18362213217,38938517777]

private theorem v2_125_0 : prune 2 [125] [135,145] hints2_125_0 = [] := by decide +kernel

private def g2_125 : Guide := .node (hints2_125_0) []

private theorem p2_125 : sweep 2 (fun _ => false) 1 g2_125 [135,145] [125] = true := by
  apply node_checked (good := []) v2_125_0
  exact rfl

private def hints2_135_0 : List ℕ := [97349346150]

private theorem v2_135_0 : prune 2 [135] [145] hints2_135_0 = [] := by decide +kernel

private def g2_135 : Guide := .node (hints2_135_0) []

private theorem p2_135 : sweep 2 (fun _ => false) 1 g2_135 [145] [135] = true := by
  apply node_checked (good := []) v2_135_0
  exact rfl

private def guide2 : ℕ → Guide
  | 20 => g2_20
  | 65 => g2_65
  | 119 => g2_119
  | 125 => g2_125
  | 135 => g2_135
  | 145 => .node [] []
  | _ => .node [] []

private def test2 (x : ℕ) : Bool := sweep 2 (fun _ => false) 1 (guide2 x) (start2.filter (x < ·)) [x]

private theorem verified2 : start2.all test2 = true :=
  (check_cons p2_20 (check_cons p2_65 (check_cons p2_119 (check_cons p2_125 (check_cons p2_135 (check_cons rfl rfl))))))
private def start3 : List ℕ := [4,5,9,15,20,40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146]

private def hints3_4_0 : List ℕ := [2606452243103894,1548192434045077,1548132505790048,0,500297924523220]

private theorem v3_4_0 : prune 3 [4] [5,9,15,20,40] hints3_4_0 = [20] := by decide +kernel

private def hints3_4_1 : List ℕ := [1224326331411940,758852004184213,116737213563029,121685015888021,284412736798869]

private theorem v3_4_1 : prune 3 [4] [52,57,65,74,79] hints3_4_1 = [] := by decide +kernel

private def hints3_4_2 : List ℕ := [1338844387836053,1014488457642133,1339943899463829,543897480954005,305853213540501]

private theorem v3_4_2 : prune 3 [4] [99,105,117,119,121] hints3_4_2 = [] := by decide +kernel

private def hints3_4_3 : List ℕ := [549944794906773,150272318210197,232185934479509,2146435678437525,2784702178361493]

private theorem v3_4_3 : prune 3 [4] [124,125,132,134,135] hints3_4_3 = [] := by decide +kernel

private def hints3_4_4 : List ℕ := [797334911156373,3667610015465621]

private theorem v3_4_4 : prune 3 [4] [145,146] hints3_4_4 = [] := by decide +kernel

private def g3_4 : Guide := .node (hints3_4_0 ++ hints3_4_1 ++ hints3_4_2 ++ hints3_4_3 ++ hints3_4_4) []

private theorem p3_4 : sweep 3 (fun _ => false) 2 g3_4 [5,9,15,20,40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [4] = true := by
  apply node_checked (good := [20]) (join_pruning (by decide) v3_4_0 (join_pruning (by decide) v3_4_1 (join_pruning (by decide) v3_4_2 (join_pruning (by decide) v3_4_3 v3_4_4))))
  exact (check_cons rfl rfl)

private def hints3_5_0 : List ℕ := [2606471841300779,7399905189304672553,1142403859202345,668564142407977,351944522055977]

private theorem v3_5_0 : prune 3 [5] [9,15,20,40,52] hints3_5_0 = [] := by decide +kernel

private def hints3_5_1 : List ℕ := [1007795020742953,359004777201961,602547206734121,1876896281605481,1338973573595433]

private theorem v3_5_1 : prune 3 [5] [57,65,74,79,99] hints3_5_1 = [] := by decide +kernel

private def hints3_5_2 : List ℕ := [1823663854174505,224068783030569,384597480685865,305982399299881,550073980666153]

private theorem v3_5_2 : prune 3 [5] [105,117,119,121,124] hints3_5_2 = [] := by decide +kernel

private def hints3_5_3 : List ℕ := [150401503969577,232315120238889,2146564864196905,395614340235561,797464096915753]

private theorem v3_5_3 : prune 3 [5] [125,132,134,135,145] hints3_5_3 = [] := by decide +kernel

private def hints3_5_4 : List ℕ := [877728445743401]

private theorem v3_5_4 : prune 3 [5] [146] hints3_5_4 = [] := by decide +kernel

private def g3_5 : Guide := .node (hints3_5_0 ++ hints3_5_1 ++ hints3_5_2 ++ hints3_5_3 ++ hints3_5_4) []

private theorem p3_5 : sweep 3 (fun _ => false) 2 g3_5 [9,15,20,40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_5_0 (join_pruning (by decide) v3_5_1 (join_pruning (by decide) v3_5_2 (join_pruning (by decide) v3_5_3 v3_5_4))))
  exact rfl

private def hints3_9_0 : List ℕ := [903328327484283,2690034722734234,668564148461722,351944528109722,758742548434409]

private theorem v3_9_0 : prune 3 [9] [15,20,40,52,57] hints3_9_0 = [] := by decide +kernel

private def hints3_9_1 : List ℕ := [116627757813817,602547212787866,521947386749082,1338983780196506,2690079022915738]

private theorem v3_9_1 : prune 3 [9] [65,74,79,99,105] hints3_9_1 = [] := by decide +kernel

private def hints3_9_2 : List ℕ := [2690118751363226,544036873314458,2690157942939802,550084187267226,150411710570650]

private theorem v3_9_2 : prune 3 [9] [117,119,121,124,125] hints3_9_2 = [] := by decide +kernel

private def hints3_9_3 : List ℕ := [232325326839962,314788698923162,2690295113457818,797474303516826,2690402890293402]

private theorem v3_9_3 : prune 3 [9] [132,134,135,145,146] hints3_9_3 = [] := by decide +kernel

private def g3_9 : Guide := .node (hints3_9_0 ++ hints3_9_1 ++ hints3_9_2 ++ hints3_9_3) []

private theorem p3_9 : sweep 3 (fun _ => false) 2 g3_9 [15,20,40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_9_0 (join_pruning (by decide) v3_9_1 (join_pruning (by decide) v3_9_2 v3_9_3)))
  exact rfl

private def hints3_15_0 : List ℕ := [253507026969326,903290418209363,354153012503123,903318398987315,116658500903507]

private theorem v3_15_0 : prune 3 [15] [20,40,52,57,65] hints3_15_0 = [] := by decide +kernel

private def hints3_15_1 : List ℕ := [121606303228499,1876976616972883,1338765675176531,1014409744982611,1339865186804307]

private theorem v3_15_1 : prune 3 [15] [74,79,99,105,117] hints3_15_1 = [] := by decide +kernel

private def hints3_15_2 : List ℕ := [543818768294483,1660922582114899,549866082247251,150193605550675,232107221819987]

private theorem v3_15_2 : prune 3 [15] [119,121,124,125,132] hints3_15_2 = [] := by decide +kernel

private def hints3_15_3 : List ℕ := [2146356965778003,2784623465701971,797256198496851,1276093512393299]

private theorem v3_15_3 : prune 3 [15] [134,135,145,146] hints3_15_3 = [] := by decide +kernel

private def g3_15 : Guide := .node (hints3_15_0 ++ hints3_15_1 ++ hints3_15_2 ++ hints3_15_3) []

private theorem p3_15 : sweep 3 (fun _ => false) 2 g3_15 [20,40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_15_0 (join_pruning (by decide) v3_15_1 (join_pruning (by decide) v3_15_2 v3_15_3)))
  exact rfl

private def hints3_20_0 : List ℕ := [3093065666232488,1240842107076776,1007951196438696,359004790571176,602547220103336]

private theorem v3_20_0 : prune 3 [20] [40,52,57,65,74] hints3_20_0 = [] := by decide +kernel

private def hints3_20_1 : List ℕ := [521947394064552,1185986717663400,1823663867543720,223914177577128,1510226146869416]

private theorem v3_20_1 : prune 3 [20] [79,99,105,117,119] hints3_20_1 = [] := by decide +kernel

private def hints3_20_2 : List ℕ := [305866985423016,550163114606760,1031910000410792,476666627604648,314722335572136]

private theorem v3_20_2 : prune 3 [20] [121,124,125,132,134] hints3_20_2 = [] := by decide +kernel

private def hints3_20_3 : List ℕ := [395614353604776,159526510903464,877857979220136]

private theorem v3_20_3 : prune 3 [20] [135,145,146] hints3_20_3 = [] := by decide +kernel

private def g3_20 : Guide := .node (hints3_20_0 ++ hints3_20_1 ++ hints3_20_2 ++ hints3_20_3) []

private theorem p3_20 : sweep 3 (fun _ => false) 2 g3_20 [40,52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_20_0 (join_pruning (by decide) v3_20_1 (join_pruning (by decide) v3_20_2 v3_20_3)))
  exact rfl

private def hints3_40_0 : List ℕ := [3093007831557900,1007784018692570,359004783510414,121577646707630,521947384501901]

private theorem v3_40_0 : prune 3 [40] [52,57,65,74,79] hints3_40_0 = [] := by decide +kernel

private def hints3_40_1 : List ℕ := [3093089628980110,3093050034750350,223914170516366,3092992589562766,3093128954774414]

private theorem v3_40_1 : prune 3 [40] [99,105,117,119,121] hints3_40_1 = [] := by decide +kernel

private def hints3_40_2 : List ℕ := [3093333502591886,150460901622670,232374517891982,314837889975182,3093266125292430]

private theorem v3_40_2 : prune 3 [40] [124,125,132,134,135] hints3_40_2 = [] := by decide +kernel

private def hints3_40_3 : List ℕ := [797523494568846,319785692300174]

private theorem v3_40_3 : prune 3 [40] [145,146] hints3_40_3 = [] := by decide +kernel

private def g3_40 : Guide := .node (hints3_40_0 ++ hints3_40_1 ++ hints3_40_2 ++ hints3_40_3) []

private theorem p3_40 : sweep 3 (fun _ => false) 2 g3_40 [52,57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [40] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_40_0 (join_pruning (by decide) v3_40_1 (join_pruning (by decide) v3_40_2 v3_40_3)))
  exact rfl

private def hints3_52_0 : List ℕ := [2051811713222835,359004778793139,1586610115184819,285936737503411,1185986705885363]

private theorem v3_52_0 : prune 3 [52] [57,65,74,79,99] hints3_52_0 = [] := by decide +kernel

private def hints3_52_1 : List ℕ := [1823663855765683,223914165799091,2469569491896499,305866973644979,550163102828723]

private theorem v3_52_1 : prune 3 [52] [105,117,119,121,124] hints3_52_1 = [] := by decide +kernel

private def hints3_52_2 : List ℕ := [1031909988632755,2469531441170611,314503293466559,395614341826739,2469600429082803]

private theorem v3_52_2 : prune 3 [52] [125,132,134,135,145] hints3_52_2 = [] := by decide +kernel

private def hints3_52_3 : List ℕ := [2469658880903347]

private theorem v3_52_3 : prune 3 [52] [146] hints3_52_3 = [] := by decide +kernel

private def g3_52 : Guide := .node (hints3_52_0 ++ hints3_52_1 ++ hints3_52_2 ++ hints3_52_3) []

private theorem p3_52 : sweep 3 (fun _ => false) 2 g3_52 [57,65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [52] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_52_0 (join_pruning (by decide) v3_52_1 (join_pruning (by decide) v3_52_2 v3_52_3)))
  exact rfl

private def hints3_57_0 : List ℕ := [2037959039328905,1586844060419428,2038037420092758,1007951190723656,1823788818533889]

private theorem v3_57_0 : prune 3 [57] [65,74,79,99,105] hints3_57_0 = [] := by decide +kernel

private def hints3_57_1 : List ℕ := [223873657169252,543831540852068,305787273438564,1008109720921444,150206378108260]

private theorem v3_57_1 : prune 3 [57] [117,119,121,124,125] hints3_57_1 = [] := by decide +kernel

private def hints3_57_2 : List ℕ := [232119975317165,314583366460772,2784636238259556,797268971054436,3667544075363684]

private theorem v3_57_2 : prune 3 [57] [132,134,135,145,146] hints3_57_2 = [] := by decide +kernel

private def g3_57 : Guide := .node (hints3_57_0 ++ hints3_57_1 ++ hints3_57_2) []

private theorem p3_57 : sweep 3 (fun _ => false) 2 g3_57 [65,74,79,99,105,117,119,121,124,125,132,134,135,145,146] [57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_57_0 (join_pruning (by decide) v3_57_1 v3_57_2))
  exact rfl

private def hints3_65_0 : List ℕ := [1586639102707052,359004801517657,1185867114383876,1115677161595092,872489795297492]

private theorem v3_65_0 : prune 3 [65] [74,79,99,105,117] hints3_65_0 = [] := by decide +kernel

private def hints3_65_1 : List ℕ := [384323137735337,305708056350805,550163102933204,1031909988737236,476666615931092]

private theorem v3_65_1 : prune 3 [65] [119,121,124,125,132] hints3_65_1 = [] := by decide +kernel

private def hints3_65_2 : List ℕ := [314722323898580,0,159526499229908,877857967546580]

private theorem v3_65_2 : prune 3 [65] [134,135,145,146] hints3_65_2 = [135] := by decide +kernel

private def g3_65 : Guide := .node (hints3_65_0 ++ hints3_65_1 ++ hints3_65_2) []

private theorem p3_65 : sweep 3 (fun _ => false) 2 g3_65 [74,79,99,105,117,119,121,124,125,132,134,135,145,146] [65] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v3_65_0 (join_pruning (by decide) v3_65_1 v3_65_2))
  exact (check_cons rfl rfl)

private def hints3_74_0 : List ℕ := [285936737501988,1586740041679069,1586817887961309,223914169532637,1586661658525917]

private theorem v3_74_0 : prune 3 [74] [79,99,105,117,119] hints3_74_0 = [] := by decide +kernel

private def hints3_74_1 : List ℕ := [467879519125725,550163106562269,1586613608579293,1586623607800029,1586857280864477]

private theorem v3_74_1 : prune 3 [74] [121,124,125,132,134] hints3_74_1 = [] := by decide +kernel

private def hints3_74_2 : List ℕ := [399866161856733,797339615297757,1587042971091165]

private theorem v3_74_2 : prune 3 [74] [135,145,146] hints3_74_2 = [] := by decide +kernel

private def g3_74 : Guide := .node (hints3_74_0 ++ hints3_74_1 ++ hints3_74_2) []

private theorem p3_74 : sweep 3 (fun _ => false) 2 g3_74 [79,99,105,117,119,121,124,125,132,134,135,145,146] [74] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_74_0 (join_pruning (by decide) v3_74_1 v3_74_2))
  exact rfl

private def hints3_79_0 : List ℕ := [1347486404226390,1014334381010262,223785520639318,543743404322134,285936737503335]

private theorem v3_79_0 : prune 3 [79] [99,105,117,119,121] hints3_79_0 = [] := by decide +kernel

private def hints3_79_1 : List ℕ := [286280314694998,150118241578326,232031857847638,314495229930838,395309334572374]

private theorem v3_79_1 : prune 3 [79] [124,125,132,134,135] hints3_79_1 = [] := by decide +kernel

private def hints3_79_2 : List ℕ := [797180834524502,1276018148420950]

private theorem v3_79_2 : prune 3 [79] [145,146] hints3_79_2 = [] := by decide +kernel

private def g3_79 : Guide := .node (hints3_79_0 ++ hints3_79_1 ++ hints3_79_2) []

private theorem p3_79 : sweep 3 (fun _ => false) 2 g3_79 [99,105,117,119,121,124,125,132,134,135,145,146] [79] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_79_0 (join_pruning (by decide) v3_79_1 v3_79_2))
  exact rfl

private def hints3_99_0 : List ℕ := [3104615854793685,3104634511074711,1035569178978691,1185880420150221,3104538207565749]

private theorem v3_99_0 : prune 3 [99] [105,117,119,121,124] hints3_99_0 = [] := by decide +kernel

private def hints3_99_1 : List ℕ := [0,232141727232821,3104615854796608,3104635582526409,319237353482627]

private theorem v3_99_1 : prune 3 [99] [125,132,134,135,145] hints3_99_1 = [125] := by decide +kernel

private def hints3_99_2 : List ℕ := [877555052739087]

private theorem v3_99_2 : prune 3 [99] [146] hints3_99_2 = [] := by decide +kernel

private def g3_99 : Guide := .node (hints3_99_0 ++ hints3_99_1 ++ hints3_99_2) []

private theorem p3_99 : sweep 3 (fun _ => false) 2 g3_99 [105,117,119,121,124,125,132,134,135,145,146] [99] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v3_99_0 (join_pruning (by decide) v3_99_1 v3_99_2))
  exact (check_cons rfl rfl)

private def hints3_105_0 : List ℕ := [1823567367939905,1823606420448373,1823597148866357,1914316867942325,1115580536891189]

private theorem v3_105_0 : prune 3 [105] [117,119,121,124,125] hints3_105_0 = [] := by decide +kernel

private def hints3_105_1 : List ℕ := [1115482893494069,314682957629237,397696095037237,1115493496694581,1823987733018571]

private theorem v3_105_1 : prune 3 [105] [132,134,135,145,146] hints3_105_1 = [] := by decide +kernel

private def g3_105 : Guide := .node (hints3_105_0 ++ hints3_105_1) []

private theorem p3_105 : sweep 3 (fun _ => false) 2 g3_105 [117,119,121,124,125,132,134,135,145,146] [105] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_105_0 v3_105_1)
  exact rfl

private def hints3_117_0 : List ℕ := [872626023104921,872519925165005,549783147165621,556920963524997,872490799917445]

private theorem v3_117_0 : prune 3 [117] [119,121,124,125,132] hints3_117_0 = [] := by decide +kernel

private def hints3_117_1 : List ℕ := [872489821931909,872489831441824,159526497216901,872569585728015]

private theorem v3_117_1 : prune 3 [117] [134,135,145,146] hints3_117_1 = [] := by decide +kernel

private def g3_117 : Guide := .node (hints3_117_0 ++ hints3_117_1) []

private theorem p3_117 : sweep 3 (fun _ => false) 2 g3_117 [119,121,124,125,132,134,135,145,146] [117] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_117_0 v3_117_1)
  exact rfl

private def hints3_119_0 : List ℕ := [793904846171085,1914316858554293,1510197547197417,398081396098013,715820464058176]

private theorem v3_119_0 : prune 3 [119] [121,124,125,132,134] hints3_119_0 = [] := by decide +kernel

private def hints3_119_1 : List ℕ := [3256497851969643799,159526501986123,877457242711467]

private theorem v3_119_1 : prune 3 [119] [135,145,146] hints3_119_1 = [] := by decide +kernel

private def g3_119 : Guide := .node (hints3_119_0 ++ hints3_119_1) []

private theorem p3_119 : sweep 3 (fun _ => false) 2 g3_119 [121,124,125,132,134,135,145,146] [119] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_119_0 v3_119_1)
  exact rfl

private def hints3_121_0 : List ℕ := [1661219602080303,556959753669581,395881300200397,467879534897136,306004148398197]

private theorem v3_121_0 : prune 3 [121] [124,125,132,134,135] hints3_121_0 = [] := by decide +kernel

private def hints3_121_1 : List ℕ := [318915486256077,319465242073615]

private theorem v3_121_1 : prune 3 [121] [145,146] hints3_121_1 = [] := by decide +kernel

private def g3_121 : Guide := .node (hints3_121_0 ++ hints3_121_1) []

private theorem p3_121 : sweep 3 (fun _ => false) 2 g3_121 [124,125,132,134,135,145,146] [121] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_121_0 v3_121_1)
  exact rfl

private def hints3_124_0 : List ℕ := [1031958821249296,550163103450380,314527466395573,395341580548021,1914288675297205]

private theorem v3_124_0 : prune 3 [124] [125,132,134,135,145] hints3_124_0 = [] := by decide +kernel

private def hints3_124_1 : List ℕ := [877477442484149]

private theorem v3_124_1 : prune 3 [124] [146] hints3_124_1 = [] := by decide +kernel

private def g3_124 : Guide := .node (hints3_124_0 ++ hints3_124_1) []

private theorem p3_124 : sweep 3 (fun _ => false) 2 g3_124 [125,132,134,135,145,146] [124] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v3_124_0 v3_124_1)
  exact rfl

private def hints3_125_0 : List ℕ := [398149174830203,1032153660335519,556921001681761,0,239761518377487]

private theorem v3_125_0 : prune 3 [125] [132,134,135,145,146] hints3_125_0 = [145] := by decide +kernel

private def g3_125 : Guide := .node (hints3_125_0) []

private theorem p3_125 : sweep 3 (fun _ => false) 2 g3_125 [132,134,135,145,146] [125] = true := by
  apply node_checked (good := [145]) v3_125_0
  exact (check_cons rfl rfl)

private def hints3_132_0 : List ℕ := [715820689260968,398071463990217,0,398081396103695]

private theorem v3_132_0 : prune 3 [132] [134,135,145,146] hints3_132_0 = [145] := by decide +kernel

private def g3_132 : Guide := .node (hints3_132_0) []

private theorem p3_132 : sweep 3 (fun _ => false) 2 g3_132 [134,135,145,146] [132] = true := by
  apply node_checked (good := [145]) v3_132_0
  exact (check_cons rfl rfl)

private def hints3_134_0 : List ℕ := [395536464683290,159467584180032,715937861338104]

private theorem v3_134_0 : prune 3 [134] [135,145,146] hints3_134_0 = [] := by decide +kernel

private def g3_134 : Guide := .node (hints3_134_0) []

private theorem p3_134 : sweep 3 (fun _ => false) 2 g3_134 [135,145,146] [134] = true := by
  apply node_checked (good := []) v3_134_0
  exact rfl

private def hints3_135_0 : List ℕ := [397570802787174,319456392223247]

private theorem v3_135_0 : prune 3 [135] [145,146] hints3_135_0 = [] := by decide +kernel

private def g3_135 : Guide := .node (hints3_135_0) []

private theorem p3_135 : sweep 3 (fun _ => false) 2 g3_135 [145,146] [135] = true := by
  apply node_checked (good := []) v3_135_0
  exact rfl

private def hints3_145_0 : List ℕ := [319515288264996]

private theorem v3_145_0 : prune 3 [145] [146] hints3_145_0 = [] := by decide +kernel

private def g3_145 : Guide := .node (hints3_145_0) []

private theorem p3_145 : sweep 3 (fun _ => false) 2 g3_145 [146] [145] = true := by
  apply node_checked (good := []) v3_145_0
  exact rfl

private def guide3 : ℕ → Guide
  | 4 => g3_4
  | 5 => g3_5
  | 9 => g3_9
  | 15 => g3_15
  | 20 => g3_20
  | 40 => g3_40
  | 52 => g3_52
  | 57 => g3_57
  | 65 => g3_65
  | 74 => g3_74
  | 79 => g3_79
  | 99 => g3_99
  | 105 => g3_105
  | 117 => g3_117
  | 119 => g3_119
  | 121 => g3_121
  | 124 => g3_124
  | 125 => g3_125
  | 132 => g3_132
  | 134 => g3_134
  | 135 => g3_135
  | 145 => g3_145
  | 146 => .node [] []
  | _ => .node [] []

private def test3 (x : ℕ) : Bool := sweep 3 (fun _ => false) 2 (guide3 x) (start3.filter (x < ·)) [x]

private theorem verified3 : start3.all test3 = true :=
  (check_cons p3_4 (check_cons p3_5 (check_cons p3_9 (check_cons p3_15 (check_cons p3_20 (check_cons p3_40 (check_cons p3_52 (check_cons p3_57 (check_cons p3_65 (check_cons p3_74 (check_cons p3_79 (check_cons p3_99 (check_cons p3_105 (check_cons p3_117 (check_cons p3_119 (check_cons p3_121 (check_cons p3_124 (check_cons p3_125 (check_cons p3_132 (check_cons p3_134 (check_cons p3_135 (check_cons p3_145 (check_cons rfl rfl)))))))))))))))))))))))
private def start4 : List ℕ := [4,5,9,12,13,15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146]

private def hints4_4_9_0 : List ℕ := [22036768846685356181,12709495209085583509,12682792419697274937]

private theorem v4_4_9_0 : prune 4 [9,4] [20,29,65] hints4_4_9_0 = [] := by decide +kernel

private def g4_4_9 : Guide := .node (hints4_4_9_0) []

private theorem p4_4_9 : sweep 4 tripleOK 1 g4_4_9 [20,29,65] [9,4] = true := by
  apply node_checked (good := []) v4_4_9_0
  exact rfl

private def hints4_4_20_0 : List ℕ := [9358814856833795382,2940967116182225045]

private theorem v4_4_20_0 : prune 4 [20,4] [29,65] hints4_4_20_0 = [] := by decide +kernel

private def g4_4_20 : Guide := .node (hints4_4_20_0) []

private theorem p4_4_20 : sweep 4 tripleOK 1 g4_4_20 [29,65] [20,4] = true := by
  apply node_checked (good := []) v4_4_20_0
  exact rfl

private def hints4_4_29_0 : List ℕ := [2761200822188684525]

private theorem v4_4_29_0 : prune 4 [29,4] [65] hints4_4_29_0 = [] := by decide +kernel

private def g4_4_29 : Guide := .node (hints4_4_29_0) []

private theorem p4_4_29 : sweep 4 tripleOK 1 g4_4_29 [65] [29,4] = true := by
  apply node_checked (good := []) v4_4_29_0
  exact rfl

private def hints4_4_0 : List ℕ := [21353113975669629079,0,14719311744751485077,23388741017908978112,851105729985471202907563616]

private theorem v4_4_0 : prune 4 [4] [5,9,12,13,15] hints4_4_0 = [9] := by decide +kernel

private def hints4_4_1 : List ℕ := [24747534510350237845,0,12106014459297104021,0,4134481499432070924]

private theorem v4_4_1 : prune 4 [4] [19,20,24,29,30] hints4_4_1 = [20,29] := by decide +kernel

private def hints4_4_2 : List ℕ := [23499963226732724373,5476877444807046356,2883528087848529380,16695602670666612885,10146887226376945813]

private theorem v4_4_2 : prune 4 [4] [38,40,52,57,63] hints4_4_2 = [] := by decide +kernel

private def hints4_4_3 : List ℕ := [0,4936066876613951637,2977002138219413653,1689134273000734869,1676658495469041148]

private theorem v4_4_3 : prune 4 [4] [65,74,77,79,80] hints4_4_3 = [65] := by decide +kernel

private def hints4_4_4 : List ℕ := [3031848526991949973,5634770781937696917,9715603240625995925,3130855700782481557,9138818132392378517]

private theorem v4_4_4 : prune 4 [4] [89,91,99,103,105] hints4_4_4 = [] := by decide +kernel

private def hints4_4_5 : List ℕ := [1815648478939152533,1834304992239255701,12371772644681678997,3832869136105832597,3842834009988366485]

private theorem v4_4_5 : prune 4 [4] [109,117,119,121,123] hints4_4_5 = [] := by decide +kernel

private def hints4_4_6 : List ℕ := [15682083847298973845,8453406772892631189,1235492268054773909,3904853062864699541,13662041843295420565]

private theorem v4_4_6 : prune 4 [4] [124,125,129,132,133] hints4_4_6 = [] := by decide +kernel

private def hints4_4_7 : List ℕ := [2578205422534361237,3240872834257748117,1281489787246968981,1306841226848600213,7191412615298777237]

private theorem v4_4_7 : prune 4 [4] [134,135,138,145,146] hints4_4_7 = [] := by decide +kernel

private def g4_4 : Guide := .node (hints4_4_0 ++ hints4_4_1 ++ hints4_4_2 ++ hints4_4_3 ++ hints4_4_4 ++ hints4_4_5 ++ hints4_4_6 ++ hints4_4_7) [(9,g4_4_9), (20,g4_4_20), (29,g4_4_29)]

private theorem p4_4 : sweep 4 tripleOK 2 g4_4 [5,9,12,13,15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [4] = true := by
  apply node_checked (good := [9,20,29,65]) (join_pruning (by decide) v4_4_0 (join_pruning (by decide) v4_4_1 (join_pruning (by decide) v4_4_2 (join_pruning (by decide) v4_4_3 (join_pruning (by decide) v4_4_4 (join_pruning (by decide) v4_4_5 (join_pruning (by decide) v4_4_6 v4_4_7)))))))
  exact (check_cons p4_4_9 (check_cons p4_4_20 (check_cons p4_4_29 (check_cons rfl rfl))))

private def hints4_5_15_0 : List ℕ := [2940967215168995625,12371772565964177705,3240872755540246825]

private theorem v4_5_15_0 : prune 4 [15,5] [65,119,135] hints4_5_15_0 = [] := by decide +kernel

private def g4_5_15 : Guide := .node (hints4_5_15_0) []

private theorem p4_5_15 : sweep 4 tripleOK 1 g4_5_15 [65,119,135] [15,5] = true := by
  apply node_checked (good := []) v4_5_15_0
  exact rfl

private def hints4_5_65_0 : List ℕ := [2940967134838467241,3238447136856588585]

private theorem v4_5_65_0 : prune 4 [65,5] [119,135] hints4_5_65_0 = [] := by decide +kernel

private def g4_5_65 : Guide := .node (hints4_5_65_0) []

private theorem p4_5_65 : sweep 4 tripleOK 1 g4_5_65 [119,135] [65,5] = true := by
  apply node_checked (good := []) v4_5_65_0
  exact rfl

private def hints4_5_119_0 : List ℕ := [8483062641468974351]

private theorem v4_5_119_0 : prune 4 [119,5] [135] hints4_5_119_0 = [] := by decide +kernel

private def g4_5_119 : Guide := .node (hints4_5_119_0) []

private theorem p4_5_119 : sweep 4 tripleOK 1 g4_5_119 [135] [119,5] = true := by
  apply node_checked (good := []) v4_5_119_0
  exact rfl

private def hints4_5_0 : List ℕ := [22038719448565137707,14718578380293652777,23389152785016013097,0,21351820391314080041]

private theorem v4_5_0 : prune 4 [5] [9,12,13,15,19] hints4_5_0 = [15] := by decide +kernel

private def hints4_5_1 : List ℕ := [21352708237222723881,12024949666005631273,12709414925277577513,21352070530813378857,21351746204478193961]

private theorem v4_5_1 : prune 4 [5] [20,24,29,30,38] hints4_5_1 = [] := by decide +kernel

private def hints4_5_2 : List ℕ := [21352234397505929513,10164976303497265449,16808441604367434025,6950292858707886377,0]

private theorem v4_5_2 : prune 4 [5] [40,52,57,63,65] hints4_5_2 = [65] := by decide +kernel

private def hints4_5_3 : List ℕ := [21352168380570255657,5679402533676106025,4275792942656206185,1676658665592439081,3031848367943921717]

private theorem v4_5_3 : prune 4 [5] [74,77,79,80,89] hints4_5_3 = [] := by decide +kernel

private def hints4_5_4 : List ℕ := [7030807031690281257,9715603369811755305,3132608237559857449,9139627307788910889,2490712386386247977]

private theorem v4_5_4 : prune 4 [5] [91,99,103,105,109] hints4_5_4 = [] := by decide +kernel

private def hints4_5_5 : List ℕ := [7147436677420007721,0,3832869265291591977,3842834139174125865,4506206426975150233]

private theorem v4_5_5 : prune 4 [5] [117,119,121,123,124] hints4_5_5 = [119] := by decide +kernel

private def hints4_5_6 : List ℕ := [4562296824030282025,1235492397240533289,3904853192050458921,2573223116926337321,2578205551720120617]

private theorem v4_5_6 : prune 4 [5] [125,129,132,133,134] hints4_5_6 = [] := by decide +kernel

private def hints4_5_7 : List ℕ := [0,1281489916432728361,1306841356034359593,2617469111948001577]

private theorem v4_5_7 : prune 4 [5] [135,138,145,146] hints4_5_7 = [135] := by decide +kernel

private def g4_5 : Guide := .node (hints4_5_0 ++ hints4_5_1 ++ hints4_5_2 ++ hints4_5_3 ++ hints4_5_4 ++ hints4_5_5 ++ hints4_5_6 ++ hints4_5_7) [(15,g4_5_15), (65,g4_5_65), (119,g4_5_119)]

private theorem p4_5 : sweep 4 tripleOK 2 g4_5 [9,12,13,15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [5] = true := by
  apply node_checked (good := [15,65,119,135]) (join_pruning (by decide) v4_5_0 (join_pruning (by decide) v4_5_1 (join_pruning (by decide) v4_5_2 (join_pruning (by decide) v4_5_3 (join_pruning (by decide) v4_5_4 (join_pruning (by decide) v4_5_5 (join_pruning (by decide) v4_5_6 v4_5_7)))))))
  exact (check_cons p4_5_15 (check_cons p4_5_65 (check_cons p4_5_119 (check_cons rfl rfl))))

private def hints4_9_0 : List ℕ := [6720266246053667263,22037089992332484911,22037016305051321211,24749969997056909466,22037255448830476443]

private theorem v4_9_0 : prune 4 [9] [12,13,15,19,20] hints4_9_0 = [] := by decide +kernel

private def hints4_9_1 : List ℕ := [12106014459303157914,18006942762279133338,17465464052398694554,23342337239782006938,22036781540872298650]

private theorem v4_9_1 : prune 4 [9] [24,29,30,38,40] hints4_9_1 = [] := by decide +kernel

private def hints4_9_2 : List ℕ := [10164976303503319194,16808192551895125481,6950292858713940122,2940967184430747705,12997991071804039322]

private theorem v4_9_2 : prune 4 [9] [52,57,63,65,74] hints4_9_2 = [] := by decide +kernel

private def hints4_9_3 : List ℕ := [5679402533682159770,2342393753619407002,1676658665598492826,22036483075407618202,7030807031696335002]

private theorem v4_9_3 : prune 4 [9] [77,79,80,89,91] hints4_9_3 = [] := by decide +kernel

private def hints4_9_4 : List ℕ := [9715603380018356378,3132691800449622170,14941130043010850970,1817640845891084442,1835655167091155098]

private theorem v4_9_4 : prune 4 [9] [99,103,105,109,117] hints4_9_4 = [] := by decide +kernel

private def hints4_9_5 : List ℕ := [12371772784074039450,2506691550760935578,5814616389017936026,15682083986691334298,8453406912284991642]

private theorem v4_9_5 : prune 4 [9] [119,121,123,124,125] hints4_9_5 = [] := by decide +kernel

private def hints4_9_6 : List ℕ := [7813896314954195098,3904853202257059994,13662107945332383898,5864001503535308954,3240778427192844442]

private theorem v4_9_6 : prune 4 [9] [129,132,133,134,135] hints4_9_6 = [] := by decide +kernel

private def hints4_9_7 : List ℕ := [1281712696526643354,1306841366240960666,7190435408173605018]

private theorem v4_9_7 : prune 4 [9] [138,145,146] hints4_9_7 = [] := by decide +kernel

private def g4_9 : Guide := .node (hints4_9_0 ++ hints4_9_1 ++ hints4_9_2 ++ hints4_9_3 ++ hints4_9_4 ++ hints4_9_5 ++ hints4_9_6 ++ hints4_9_7) []

private theorem p4_9 : sweep 4 tripleOK 2 g4_9 [12,13,15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_9_0 (join_pruning (by decide) v4_9_1 (join_pruning (by decide) v4_9_2 (join_pruning (by decide) v4_9_3 (join_pruning (by decide) v4_9_4 (join_pruning (by decide) v4_9_5 (join_pruning (by decide) v4_9_6 v4_9_7)))))))
  exact rfl

private def hints4_12_0 : List ℕ := [6720347659646582942,7400309839450759470,6719543866915406872,14717855991020766380,14717856540776580860]

private theorem v4_12_0 : prune 4 [12] [13,15,19,20,24] hints4_12_0 = [] := by decide +kernel

private def hints4_12_1 : List ℕ := [14718100613906612526,1450567019116004663,23342337239778378030,5512746901832515886,2883129604075995438]

private theorem v4_12_1 : prune 4 [12] [29,30,38,40,52] hints4_12_1 = [] := by decide +kernel

private def hints4_12_2 : List ℕ := [6215787830772023598,2270634557195469102,955583466003284270,996115862649618734,1005123061904359726]

private theorem v4_12_2 : prune 4 [12] [57,63,65,74,77] hints4_12_2 = [] := by decide +kernel

private def hints4_12_3 : List ℕ := [4274736391375339822,1676159406382563630,7584882117492654382,6287845424809951534,10967085437647896878]

private theorem v4_12_3 : prune 4 [12] [79,80,89,91,99] hints4_12_3 = [] := by decide +kernel

private def hints4_12_4 : List ℕ := [6994910566307119406,8309961657499304238,16164239407633449262,10976092636902637870,4454880376470159662]

private theorem v4_12_4 : prune 4 [12] [103,105,109,117,119] hints4_12_4 = [] := by decide +kernel

private def hints4_12_5 : List ℕ := [13606194819287007534,10350092288698138926,4504419972371235118,1230303043272884526,12336179724368527662]

private theorem v4_12_5 : prune 4 [12] [121,123,124,125,129] hints4_12_5 = [] := by decide +kernel

private def hints4_12_6 : List ℕ := [1901339387751088430,21496501366440116526,17582873290255155502,22811552457632301358,30008304662170353966]

private theorem v4_12_6 : prune 4 [12] [132,133,134,135,138] hints4_12_6 = [] := by decide +kernel

private def hints4_12_7 : List ℕ := [6531039804687958318,30044333459189317934]

private theorem v4_12_7 : prune 4 [12] [145,146] hints4_12_7 = [] := by decide +kernel

private def g4_12 : Guide := .node (hints4_12_0 ++ hints4_12_1 ++ hints4_12_2 ++ hints4_12_3 ++ hints4_12_4 ++ hints4_12_5 ++ hints4_12_6 ++ hints4_12_7) []

private theorem p4_12 : sweep 4 tripleOK 2 g4_12 [13,15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [12] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_12_0 (join_pruning (by decide) v4_12_1 (join_pruning (by decide) v4_12_2 (join_pruning (by decide) v4_12_3 (join_pruning (by decide) v4_12_4 (join_pruning (by decide) v4_12_5 (join_pruning (by decide) v4_12_6 v4_12_7)))))))
  exact rfl

private def hints4_13_0 : List ℕ := [23389152843942437171,23389152775485465465,0,12025587962500949007,16057530784705979267]

private theorem v4_13_0 : prune 4 [13] [15,19,20,24,29] hints4_13_0 = [20] := by decide +kernel

private def hints4_13_1 : List ℕ := [16055837446938051165,24668175060608574045,16056001235726721629,20230521519332745821,16057370709000282717]

private theorem v4_13_1 : prune 4 [13] [30,38,40,52,57] hints4_13_1 = [] := by decide +kernel

private def hints4_13_2 : List ℕ := [10216123868187812445,23387551869720683101,16055935218791047773,16055696075146224221,23387478801656668765]

private theorem v4_13_2 : prune 4 [13] [63,65,74,77,79] hints4_13_2 = [] := by decide +kernel

private def hints4_13_3 : List ℕ := [16055537419658289757,23389152857434972765,7030807031698776669,10968225071651076329,3130855751056712285]

private theorem v4_13_3 : prune 4 [13] [80,89,91,99,103] hints4_13_3 = [] := by decide +kernel

private def hints4_13_4 : List ℕ := [23388207403666858589,1815648647593419357,23387416854806487645,23387736812690170461,3835418404089061981]

private theorem v4_13_4 : prune 4 [13] [105,109,117,119,121] hints4_13_4 = [] := by decide +kernel

private def hints4_13_5 : List ℕ := [23388456443050549853,4505559914142851677,1232337819468915293,23388698885364474461,1903374163947119197]

private theorem v4_13_5 : prune 4 [13] [123,124,125,129,132] hints4_13_5 = [] := by decide +kernel

private def hints4_13_6 : List ℕ := [23388860513573757533,23389339350887653981,3240943253276156509,1281489837521199709,2614942905071657565]

private theorem v4_13_6 : prune 4 [13] [133,134,135,138,145] hints4_13_6 = [] := by decide +kernel

private def hints4_13_7 : List ℕ := [23390860525224682077]

private theorem v4_13_7 : prune 4 [13] [146] hints4_13_7 = [] := by decide +kernel

private def g4_13 : Guide := .node (hints4_13_0 ++ hints4_13_1 ++ hints4_13_2 ++ hints4_13_3 ++ hints4_13_4 ++ hints4_13_5 ++ hints4_13_6 ++ hints4_13_7) []

private theorem p4_13 : sweep 4 tripleOK 2 g4_13 [15,19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [13] = true := by
  apply node_checked (good := [20]) (join_pruning (by decide) v4_13_0 (join_pruning (by decide) v4_13_1 (join_pruning (by decide) v4_13_2 (join_pruning (by decide) v4_13_3 (join_pruning (by decide) v4_13_4 (join_pruning (by decide) v4_13_5 (join_pruning (by decide) v4_13_6 v4_13_7)))))))
  exact (check_cons rfl rfl)

private def hints4_15_0 : List ℕ := [24748017794297553495,9358733532702860014,2774311448301167930,12709414925278798868,17465464052397482579]

private theorem v4_15_0 : prune 4 [15] [19,20,24,29,30] hints4_15_0 = [] := by decide +kernel

private def hints4_15_1 : List ℕ := [7399594558889239123,25338154794004619859,20230523679160771155,8256001435369106483,6949331412231234131]

private theorem v4_15_1 : prune 4 [15] [38,40,52,57,63] hints4_15_1 = [] := by decide +kernel

private def hints4_15_2 : List ℕ := [2940967215173837395,4936066797901292115,2977002059506754131,4275793022991573587,1676897729382556243]

private theorem v4_15_2 : prune 4 [15] [65,74,77,79,80] hints4_15_2 = [] := by decide +kernel

private def hints4_15_3 : List ℕ := [3031848448279290451,5634770703225037395,9715603161913336403,3130855622069822035,14939454373732917843]

private theorem v4_15_3 : prune 4 [15] [89,91,99,103,105] hints4_15_3 = [] := by decide +kernel

private def hints4_15_4 : List ℕ := [1815648400226493011,1834304913526596179,12371772565969019475,2505662315400110675,3842833931275706963]

private theorem v4_15_4 : prune 4 [15] [109,117,119,121,123] hints4_15_4 = [] := by decide +kernel

private def hints4_15_5 : List ℕ := [15682083768586314323,8453406694179971667,1235492189342114387,3904852984152040019,2573222906880434771]

private theorem v4_15_5 : prune 4 [15] [124,125,129,132,133] hints4_15_5 = [] := by decide +kernel

private def hints4_15_6 : List ℕ := [2578205343821701715,3240872755545088595,1279895416674034259,1306841148135940691,2617867477014651475]

private theorem v4_15_6 : prune 4 [15] [134,135,138,145,146] hints4_15_6 = [] := by decide +kernel

private def g4_15 : Guide := .node (hints4_15_0 ++ hints4_15_1 ++ hints4_15_2 ++ hints4_15_3 ++ hints4_15_4 ++ hints4_15_5 ++ hints4_15_6) []

private theorem p4_15 : sweep 4 tripleOK 2 g4_15 [19,20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_15_0 (join_pruning (by decide) v4_15_1 (join_pruning (by decide) v4_15_2 (join_pruning (by decide) v4_15_3 (join_pruning (by decide) v4_15_4 (join_pruning (by decide) v4_15_5 v4_15_6))))))
  exact rfl

private def hints4_19_0 : List ℕ := [24748422434442027175,24748747841764402191,27415608896696787843,17465464071995695417,24750129358806884665]

private theorem v4_19_0 : prune 4 [19] [20,24,29,30,38] hints4_19_0 = [] := by decide +kernel

private def hints4_19_1 : List ℕ := [5477109992413127711,2883528157173330727,8257136154393354553,6950292858715152697,24747638957185343801]

private theorem v4_19_1 : prune 4 [19] [40,52,57,63,65] hints4_19_1 = [] := by decide +kernel

private def hints4_19_2 : List ℕ := [24747882499614875961,5679402533683372345,24747565889121329465,27413615679885451577,27359737834960757049]

private theorem v4_19_2 : prune 4 [19] [74,77,79,80,89] hints4_19_2 = [] := by decide +kernel

private def hints4_19_3 : List ℕ := [7030806856543412537,24748465939112436025,3796916670394966329,27415234595665649977,2490712386393514297]

private theorem v4_19_3 : prune 4 [19] [91,99,103,105,109] hints4_19_3 = [] := by decide +kernel

private def hints4_19_4 : List ℕ := [24747503866572349753,12374409131504083257,3832869149871612217,5814616214871646521,27416432247289012537]

private theorem v4_19_4 : prune 4 [19] [117,119,121,123,124] hints4_19_4 = [] := by decide +kernel

private def hints4_19_5 : List ℕ := [8456277427103375673,7813896170402914617,27413807124764336441,2573223116933603641,27413725654133678393]

private theorem v4_19_5 : prune 4 [19] [125,129,132,133,134] hints4_19_5 = [] := by decide +kernel

private def hints4_19_6 : List ℕ := [3241109380194017593,1279895753562956089,27414208446508474681,2617469241475375417]

private theorem v4_19_6 : prune 4 [19] [135,138,145,146] hints4_19_6 = [] := by decide +kernel

private def g4_19 : Guide := .node (hints4_19_0 ++ hints4_19_1 ++ hints4_19_2 ++ hints4_19_3 ++ hints4_19_4 ++ hints4_19_5 ++ hints4_19_6) []

private theorem p4_19 : sweep 4 tripleOK 2 g4_19 [20,24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [19] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_19_0 (join_pruning (by decide) v4_19_1 (join_pruning (by decide) v4_19_2 (join_pruning (by decide) v4_19_3 (join_pruning (by decide) v4_19_4 (join_pruning (by decide) v4_19_5 v4_19_6))))))
  exact rfl

private def hints4_20_29_0 : List ℕ := [5476877465546261814,9358815105136592182,9358815186472535350,16033957106893325622,10967407526101517622]

private theorem v4_20_29_0 : prune 4 [29,20] [40,57,65,80,99] hints4_20_29_0 = [] := by decide +kernel

private def hints4_20_29_1 : List ℕ := [4455202464923780406,9358815146744087862,22811874546085922102,6531361893141579062]

private theorem v4_20_29_1 : prune 4 [29,20] [119,125,135,145] hints4_20_29_1 = [] := by decide +kernel

private def g4_20_29 : Guide := .node (hints4_20_29_0 ++ hints4_20_29_1) []

private theorem p4_20_29 : sweep 4 tripleOK 1 g4_20_29 [40,57,65,80,99,119,125,135,145] [29,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_20_29_0 v4_20_29_1)
  exact rfl

private def hints4_20_40_0 : List ℕ := [25338259287605103066,2940967244362776744,1676481495571958692,25338590298450526376,25337795351543644328]

private theorem v4_20_40_0 : prune 4 [40,20] [57,65,80,99,119] hints4_20_40_0 = [] := by decide +kernel

private def hints4_20_40_1 : List ℕ := [1232575763938377896,25340036156241051816,6533312525353451688]

private theorem v4_20_40_1 : prune 4 [40,20] [125,135,145] hints4_20_40_1 = [] := by decide +kernel

private def g4_20_40 : Guide := .node (hints4_20_40_0 ++ hints4_20_40_1) []

private theorem p4_20_40 : sweep 4 tripleOK 1 g4_20_40 [57,65,80,99,119,125,135,145] [40,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_20_40_0 v4_20_40_1)
  exact rfl

private def hints4_20_57_0 : List ℕ := [955905524868260489,1676097963313925463,8257136201225800776,4455067982665859240,1230490649468584104]

private theorem v4_20_57_0 : prune 4 [57,20] [65,80,99,119,125] hints4_20_57_0 = [] := by decide +kernel

private def hints4_20_57_1 : List ℕ := [22811740063828000936,6531227410883657896]

private theorem v4_20_57_1 : prune 4 [57,20] [135,145] hints4_20_57_1 = [] := by decide +kernel

private def g4_20_57 : Guide := .node (hints4_20_57_0 ++ hints4_20_57_1) []

private theorem p4_20_57 : sweep 4 tripleOK 1 g4_20_57 [65,80,99,119,125,135,145] [57,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_20_57_0 v4_20_57_1)
  exact rfl

private def hints4_20_65_0 : List ℕ := [2940967343830057128,9714623401013086724,2940967244359076521,1229841703062716584,3238447136869957800]

private theorem v4_20_65_0 : prune 4 [65,20] [80,99,119,125,135] hints4_20_65_0 = [] := by decide +kernel

private def hints4_20_65_1 : List ℕ := [6530578464477790376]

private theorem v4_20_65_1 : prune 4 [65,20] [145] hints4_20_65_1 = [] := by decide +kernel

private def g4_20_65 : Guide := .node (hints4_20_65_0 ++ hints4_20_65_1) []

private theorem p4_20_65 : sweep 4 tripleOK 1 g4_20_65 [80,99,119,125,135,145] [65,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_20_65_0 v4_20_65_1)
  exact rfl

private def hints4_20_80_0 : List ℕ := [16033957077318208294,4454264779556765864,1229687446359490728,22810936860718907560,6530424207774564520]

private theorem v4_20_80_0 : prune 4 [80,20] [99,119,125,135,145] hints4_20_80_0 = [] := by decide +kernel

private def g4_20_80 : Guide := .node (hints4_20_80_0) []

private theorem p4_20_80 : sweep 4 tripleOK 1 g4_20_80 [99,119,125,135,145] [80,20] = true := by
  apply node_checked (good := []) v4_20_80_0
  exact rfl

private def hints4_20_99_0 : List ℕ := [8481464085056307368,4563332409243975848,11039508849899061416,2613273770592551080]

private theorem v4_20_99_0 : prune 4 [99,20] [119,125,135,145] hints4_20_99_0 = [] := by decide +kernel

private def g4_20_99 : Guide := .node (hints4_20_99_0) []

private theorem p4_20_99 : sweep 4 tripleOK 1 g4_20_99 [119,125,135,145] [99,20] = true := by
  apply node_checked (good := []) v4_20_99_0
  exact rfl

private def hints4_20_119_0 : List ℕ := [1230625102135944163,8483062750989583631,6530763307640753995]

private theorem v4_20_119_0 : prune 4 [119,20] [125,135,145] hints4_20_119_0 = [] := by decide +kernel

private def g4_20_119 : Guide := .node (hints4_20_119_0) []

private theorem p4_20_119 : sweep 4 tripleOK 1 g4_20_119 [125,135,145] [119,20] = true := by
  apply node_checked (good := []) v4_20_119_0
  exact rfl

private def hints4_20_125_0 : List ℕ := [1232267350923084641,2613119693875298472]

private theorem v4_20_125_0 : prune 4 [125,20] [135,145] hints4_20_125_0 = [] := by decide +kernel

private def g4_20_125 : Guide := .node (hints4_20_125_0) []

private theorem p4_20_125 : sweep 4 tripleOK 1 g4_20_125 [135,145] [125,20] = true := by
  apply node_checked (good := []) v4_20_125_0
  exact rfl

private def hints4_20_135_0 : List ℕ := [6533004112338158438]

private theorem v4_20_135_0 : prune 4 [135,20] [145] hints4_20_135_0 = [] := by decide +kernel

private def g4_20_135 : Guide := .node (hints4_20_135_0) []

private theorem p4_20_135 : sweep 4 tripleOK 1 g4_20_135 [145] [135,20] = true := by
  apply node_checked (good := []) v4_20_135_0
  exact rfl

private def hints4_20_0 : List ℕ := [12106818260684276028,0,1172087451798006166565003432,23343299272538669964,0]

private theorem v4_20_0 : prune 4 [20] [24,29,30,38,40] hints4_20_0 = [29,40] := by decide +kernel

private def hints4_20_1 : List ℕ := [20230523708362875341,0,25443276893936926888,0,12997991071811354792]

private theorem v4_20_1 : prune 4 [20] [52,57,63,65,74] hints4_20_1 = [57,65] := by decide +kernel

private def hints4_20_2 : List ℕ := [5679402533689475240,2342393753626722472,0,19600035677007495336,7030807031703650472]

private theorem v4_20_2 : prune 4 [20] [77,79,80,89,91] hints4_20_2 = [80] := by decide +kernel

private def hints4_20_3 : List ℕ := [0,3796916670401069224,9139627307802280104,1815648647598293160,7147436522814554280]

private theorem v4_20_3 : prune 4 [20] [99,103,105,109,117] hints4_20_3 = [99] := by decide +kernel

private def hints4_20_4 : List ℕ := [0,3832869149877715112,5814616214877749416,15682084065618673832,0]

private theorem v4_20_4 : prune 4 [20] [119,121,123,124,125] hints4_20_4 = [119,125] := by decide +kernel

private def hints4_20_5 : List ℕ := [7813896170409017512,3261082796843843752,2573223116939706536,5864001437171957928,0]

private theorem v4_20_5 : prune 4 [20] [129,132,133,134,135] hints4_20_5 = [135] := by decide +kernel

private def hints4_20_6 : List ℕ := [1954718475515838632,0,2617469241481478312]

private theorem v4_20_6 : prune 4 [20] [138,145,146] hints4_20_6 = [145] := by decide +kernel

private def g4_20 : Guide := .node (hints4_20_0 ++ hints4_20_1 ++ hints4_20_2 ++ hints4_20_3 ++ hints4_20_4 ++ hints4_20_5 ++ hints4_20_6) [(29,g4_20_29), (40,g4_20_40), (57,g4_20_57), (65,g4_20_65), (80,g4_20_80), (99,g4_20_99), (119,g4_20_119), (125,g4_20_125), (135,g4_20_135)]

private theorem p4_20 : sweep 4 tripleOK 2 g4_20 [24,29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [20] = true := by
  apply node_checked (good := [29,40,57,65,80,99,119,125,135,145]) (join_pruning (by decide) v4_20_0 (join_pruning (by decide) v4_20_1 (join_pruning (by decide) v4_20_2 (join_pruning (by decide) v4_20_3 (join_pruning (by decide) v4_20_4 (join_pruning (by decide) v4_20_5 v4_20_6))))))
  exact (check_cons p4_20_29 (check_cons p4_20_40 (check_cons p4_20_57 (check_cons p4_20_65 (check_cons p4_20_80 (check_cons p4_20_99 (check_cons p4_20_119 (check_cons p4_20_125 (check_cons p4_20_135 (check_cons rfl rfl))))))))))

private def hints4_24_0 : List ℕ := [12024950245756838927,17465052333408911680,24667683048471733263,12024703983557346488,10166092248338736143]

private theorem v4_24_0 : prune 4 [24] [29,30,38,40,52] hints4_24_0 = [] := by decide +kernel

private def hints4_24_1 : List ℕ := [6216435375134811151,10148077849829254159,956231010366071823,996763407012406287,1005770606267147279]

private theorem v4_24_1 : prune 4 [24] [57,63,65,74,77] hints4_24_1 = [] := by decide +kernel

private def hints4_24_2 : List ℕ := [4275383935738127375,1676806950745351183,7585529661855441935,6288492969172739087,10967732982010684431]

private theorem v4_24_2 : prune 4 [24] [79,80,89,91,99] hints4_24_2 = [] := by decide +kernel

private def hints4_24_3 : List ℕ := [6995558110669906959,8310609201862091791,24001150303620899855,10976740181265425423,4455527920832947215]

private theorem v4_24_3 : prune 4 [24] [103,105,109,117,119] hints4_24_3 = [] := by decide +kernel

private def hints4_24_4 : List ℕ := [13606842363649795087,10350739833060926479,4505067516734022671,1230950587635672079,12336827268731315215]

private theorem v4_24_4 : prune 4 [24] [121,123,124,125,129] hints4_24_4 = [] := by decide +kernel

private def hints4_24_5 : List ℕ := [1901986932113875983,21497148910802904079,17583520834617943055,22812200001995088911,20213623017002312719]

private theorem v4_24_5 : prune 4 [24] [132,133,134,135,138] hints4_24_5 = [] := by decide +kernel

private def hints4_24_6 : List ℕ := [6531687349050745871,30044981003552105487]

private theorem v4_24_6 : prune 4 [24] [145,146] hints4_24_6 = [] := by decide +kernel

private def g4_24 : Guide := .node (hints4_24_0 ++ hints4_24_1 ++ hints4_24_2 ++ hints4_24_3 ++ hints4_24_4 ++ hints4_24_5 ++ hints4_24_6) []

private theorem p4_24 : sweep 4 tripleOK 2 g4_24 [29,30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [24] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_24_0 (join_pruning (by decide) v4_24_1 (join_pruning (by decide) v4_24_2 (join_pruning (by decide) v4_24_3 (join_pruning (by decide) v4_24_4 (join_pruning (by decide) v4_24_5 v4_24_6))))))
  exact rfl

private def hints4_29_0 : List ℕ := [18005896027204764547,18006942743150764931,25337920067730187139,2883528108859747666,16696395270714322993]

private theorem v4_29_0 : prune 4 [29] [30,38,40,52,57] hints4_29_0 = [] := by decide +kernel

private def hints4_29_1 : List ℕ := [18005668576543679363,2942402008724829421,18005512995648349059,2977002138624631683,18005675723369259907]

private theorem v4_29_1 : prune 4 [29] [63,65,74,77,79] hints4_29_1 = [] := by decide +kernel

private def hints4_29_2 : List ℕ := [1676890711201194883,3033120662350504835,7032317210912400259,9716462509368320899,18006942762279138689]

private theorem v4_29_2 : prune 4 [29] [80,89,91,99,103] hints4_29_2 = [] := by decide +kernel

private def hints4_29_3 : List ℕ := [8311339277387593237,18008321148345688963,10977470405032059779,4456258144599581571,13607572587416429443]

private theorem v4_29_3 : prune 4 [29] [105,109,117,119,121] hints4_29_3 = [] := by decide +kernel

private def hints4_29_4 : List ℕ := [10351470056827560835,4506936284791219075,18006942762279137949,12337557492497949571,1902717155880510339]

private theorem v4_29_4 : prune 4 [29] [123,124,125,129,132] hints4_29_4 = [] := by decide +kernel

private def hints4_29_5 : List ℕ := [21497879134569538435,2578257099986084739,3240286245209547651,7153914321394508675,6532417572817380227]

private theorem v4_29_5 : prune 4 [29] [133,134,135,138,145] hints4_29_5 = [] := by decide +kernel

private def hints4_29_6 : List ℕ := [10455052848257082243]

private theorem v4_29_6 : prune 4 [29] [146] hints4_29_6 = [] := by decide +kernel

private def g4_29 : Guide := .node (hints4_29_0 ++ hints4_29_1 ++ hints4_29_2 ++ hints4_29_3 ++ hints4_29_4 ++ hints4_29_5 ++ hints4_29_6) []

private theorem p4_29 : sweep 4 tripleOK 2 g4_29 [30,38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [29] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_29_0 (join_pruning (by decide) v4_29_1 (join_pruning (by decide) v4_29_2 (join_pruning (by decide) v4_29_3 (join_pruning (by decide) v4_29_4 (join_pruning (by decide) v4_29_5 v4_29_6))))))
  exact rfl

private def hints4_30_0 : List ℕ := [24669064605103776362,26132978046358880870,20230523630516592962,26131381172353286758,17467401953854275906]

private theorem v4_30_0 : prune 4 [30] [38,40,52,57,63] hints4_30_0 = [] := by decide +kernel

private def hints4_30_1 : List ℕ := [17465318359723852098,17465561902153384258,5679402533679972674,2342393753617219906,26132515094804980034]

private theorem v4_30_1 : prune 4 [30] [65,74,77,79,80] hints4_30_1 = [] := by decide +kernel

private def hints4_30_2 : List ℕ := [26130255136685211970,17465647368311587138,9715603311900672322,3132133798296338754,14940572040857567554]

private theorem v4_30_2 : prune 4 [30] [89,91,99,103,105] hints4_30_2 = [] := by decide +kernel

private def hints4_30_3 : List ℕ := [17465657352701264194,1835097164937871682,12371772715956355394,2506133548607652162,5814616320900251970]

private theorem v4_30_3 : prune 4 [30] [109,117,119,121,123] hints4_30_3 = [] := by decide +kernel

private def hints4_30_4 : List ℕ := [15682083918573650242,8453406844167307586,1235492339329450306,3904853134139375938,13661549943179100482]

private theorem v4_30_4 : prune 4 [30] [124,125,129,132,133] hints4_30_4 = [] := by decide +kernel

private def hints4_30_5 : List ℕ := [5864001437162455362,3240220425039561026,1954718629185634626,1306841298123276610,2617469241471975746]

private theorem v4_30_5 : prune 4 [30] [134,135,138,145,146] hints4_30_5 = [] := by decide +kernel

private def g4_30 : Guide := .node (hints4_30_0 ++ hints4_30_1 ++ hints4_30_2 ++ hints4_30_3 ++ hints4_30_4 ++ hints4_30_5) []

private theorem p4_30 : sweep 4 tripleOK 2 g4_30 [38,40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [30] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_30_0 (join_pruning (by decide) v4_30_1 (join_pruning (by decide) v4_30_2 (join_pruning (by decide) v4_30_3 (join_pruning (by decide) v4_30_4 v4_30_5)))))
  exact rfl

private def hints4_38_0 : List ℕ := [24669064625102217546,23342508861836296955,23343164663681057531,23343403748672733947,24666574163884442363]

private theorem v4_38_0 : prune 4 [38] [40,52,57,63,65] hints4_38_0 = [] := by decide +kernel

private def hints4_38_1 : List ℕ := [12997991071797019387,5679402533675139835,24666501095820428027,24669064568458773243,23342526967338042107]

private theorem v4_38_1 : prune 4 [38] [74,77,79,80,89] hints4_38_1 = [] := by decide +kernel

private def hints4_38_2 : List ℕ := [23342844882025251579,10969276453067752187,3133012857837912827,24669064667310129915,1815648647583957755]

private theorem v4_38_2 : prune 4 [38] [91,99,103,105,109] hints4_38_2 = [] := by decide +kernel

private def hints4_38_3 : List ℕ := [24669064707038577403,4457071391890014971,24669064746230153979,3844581842567627515,4506449419040260859]

private theorem v4_38_3 : prune 4 [38] [117,119,121,123,124] hints4_38_3 = [] := by decide +kernel

private def hints4_38_4 : List ℕ := [1232494058692739835,1235492426901684987,1903530403170943739,24669064863804883707,2579070347276518139]

private theorem v4_38_4 : prune 4 [38] [125,129,132,133,134] hints4_38_4 = [] := by decide +kernel

private def hints4_38_5 : List ℕ := [3241099492499981051,7154727668006060795,6533230820107813627,24669064991177507579]

private theorem v4_38_5 : prune 4 [38] [135,138,145,146] hints4_38_5 = [] := by decide +kernel

private def g4_38 : Guide := .node (hints4_38_0 ++ hints4_38_1 ++ hints4_38_2 ++ hints4_38_3 ++ hints4_38_4 ++ hints4_38_5) []

private theorem p4_38 : sweep 4 tripleOK 2 g4_38 [40,52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [38] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_38_0 (join_pruning (by decide) v4_38_1 (join_pruning (by decide) v4_38_2 (join_pruning (by decide) v4_38_3 (join_pruning (by decide) v4_38_4 v4_38_5)))))
  exact rfl

private def hints4_40_0 : List ℕ := [20233262533979825932,25338259287605103066,25339694102500344718,25337610508369920910,4936066769244771246]

private theorem v4_40_0 : prune 4 [40] [52,57,63,65,74] hints4_40_0 = [] := by decide +kernel

private def hints4_40_1 : List ℕ := [5679402533682414478,2342393753617159821,21545425316786013070,19602758549699560334,7030807031696589710]

private theorem v4_40_1 : prune 4 [40] [77,79,80,89,91] hints4_40_1 = [] := by decide +kernel

private def hints4_40_2 : List ℕ := [9717357485867139982,3130855593413299276,14941533014022685582,1815648647591232398,25337475417756926862]

private theorem v4_40_2 : prune 4 [40] [99,103,105,109,117] hints4_40_2 = [] := by decide +kernel

private def hints4_40_3 : List ℕ := [12374481149514744718,2507094521772770190,5814616214870688654,4506692960873087886,8453406961476043662]

private theorem v4_40_3 : prune 4 [40] [119,121,123,124,125] hints4_40_3 = [] := by decide +kernel

private def hints4_40_4 : List ℕ := [1237079407929590670,3904853251448112014,25338919233290503054,5864001552726360974,3241181398204679054]

private theorem v4_40_4 : prune 4 [40] [129,132,133,134,135] hints4_40_4 = [] := by decide +kernel

private def hints4_40_5 : List ℕ := [1279895683970106254,1306841415432012686,0]

private theorem v4_40_5 : prune 4 [40] [138,145,146] hints4_40_5 = [146] := by decide +kernel

private def g4_40 : Guide := .node (hints4_40_0 ++ hints4_40_1 ++ hints4_40_2 ++ hints4_40_3 ++ hints4_40_4 ++ hints4_40_5) []

private theorem p4_40 : sweep 4 tripleOK 2 g4_40 [52,57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [40] = true := by
  apply node_checked (good := [146]) (join_pruning (by decide) v4_40_0 (join_pruning (by decide) v4_40_1 (join_pruning (by decide) v4_40_2 (join_pruning (by decide) v4_40_3 (join_pruning (by decide) v4_40_4 v4_40_5)))))
  exact (check_cons rfl rfl)

private def hints4_52_0 : List ℕ := [16808441604369057971,25443276923922811059,20230528530927061171,12998629338299499998,5679402533677697203]

private theorem v4_52_0 : prune 4 [52] [57,63,65,74,77] hints4_52_0 = [] := by decide +kernel

private def hints4_52_1 : List ℕ := [20230375748292757683,1676897858040000612,19602135126610446515,7030806856537737395,25433013082467076275]

private theorem v4_52_1 : prune 4 [52] [79,80,89,91,99] hints4_52_1 = [] := by decide +kernel

private def hints4_52_2 : List ℕ := [3796916670389291187,20231993190004033715,2490712230695274675,7147436522802776243,20231679752283359411]

private theorem v4_52_2 : prune 4 [52] [103,105,109,117,119] hints4_52_2 = [] := by decide +kernel

private def hints4_52_3 : List ℕ := [3832869149865937075,5814616214865971379,15682084065606895795,20231201436136900787,7813896170397239475]

private theorem v4_52_3 : prune 4 [52] [121,123,124,125,129] hints4_52_3 = [] := by decide +kernel

private def hints4_52_4 : List ℕ := [3263075661657409715,20230483640264427699,20230484029441734591,20230565140490094771,20230325763373533363]

private theorem v4_52_4 : prune 4 [52] [132,133,134,135,138] hints4_52_4 = [] := by decide +kernel

private def hints4_52_5 : List ℕ := [1306841189337531870,2619061042383161523]

private theorem v4_52_5 : prune 4 [52] [145,146] hints4_52_5 = [] := by decide +kernel

private def g4_52 : Guide := .node (hints4_52_0 ++ hints4_52_1 ++ hints4_52_2 ++ hints4_52_3 ++ hints4_52_4 ++ hints4_52_5) []

private theorem p4_52 : sweep 4 tripleOK 2 g4_52 [57,63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [52] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_52_0 (join_pruning (by decide) v4_52_1 (join_pruning (by decide) v4_52_2 (join_pruning (by decide) v4_52_3 (join_pruning (by decide) v4_52_4 v4_52_5)))))
  exact rfl

private def hints4_57_0 : List ℕ := [6951092321038770677,12256332545114448521,0,5681077119286545313,1690887897684028758]

private theorem v4_57_0 : prune 4 [57] [63,65,74,77,79] hints4_57_0 = [74] := by decide +kernel

private def hints4_57_1 : List ℕ := [1676097914687786327,19600673529509610852,23424229613144674214,10967273043837881416,3796916689204897124]

private theorem v4_57_1 : prune 4 [57] [80,89,91,99,103] hints4_57_1 = [] := by decide +kernel

private def hints4_57_2 : List ℕ := [9139627432753270273,1815958601021035729,7147436482294146404,12371772578741577060,3832869070165730660]

private theorem v4_57_2 : prune 4 [57] [105,109,117,119,121] hints4_57_2 = [] := by decide +kernel

private def hints4_57_3 : List ℕ := [5814613434906404196,4504607737091417444,8453406706952529252,7813896235364685029,3904852996905537197]

private theorem v4_57_3 : prune 4 [57] [123,124,125,129,132] hints4_57_3 = [] := by decide +kernel

private def hints4_57_4 : List ℕ := [5233496800615163236,5864001298202846564,3240872768317646180,1279895429446591844,1306841160908498276]

private theorem v4_57_4 : prune 4 [57] [133,134,135,138,145] hints4_57_4 = [] := by decide +kernel

private def hints4_57_5 : List ℕ := [7191412549358675300]

private theorem v4_57_5 : prune 4 [57] [146] hints4_57_5 = [] := by decide +kernel

private def g4_57 : Guide := .node (hints4_57_0 ++ hints4_57_1 ++ hints4_57_2 ++ hints4_57_3 ++ hints4_57_4 ++ hints4_57_5) []

private theorem p4_57 : sweep 4 tripleOK 2 g4_57 [63,65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [57] = true := by
  apply node_checked (good := [74]) (join_pruning (by decide) v4_57_0 (join_pruning (by decide) v4_57_1 (join_pruning (by decide) v4_57_2 (join_pruning (by decide) v4_57_3 (join_pruning (by decide) v4_57_4 v4_57_5)))))
  exact (check_cons rfl rfl)

private def hints4_63_0 : List ℕ := [6949577194010878163,25442421041492894200,25443685923068420600,10214449891589950806,1028059348735258088]

private theorem v4_63_0 : prune 4 [63] [65,74,77,79,80] hints4_63_0 = [] := by decide +kernel

private def hints4_63_1 : List ℕ := [25441682719437164307,7030806914048921510,25433013022619181560,3130855663001868087,25441682719437166685]

private theorem v4_63_1 : prune 4 [63] [89,91,99,103,105] hints4_63_1 = [] := by decide +kernel

private def hints4_63_2 : List ℕ := [1815648441198060024,7147436462820663800,25441218677897273848,2505662308699185656,5188856562398990713]

private theorem v4_63_2 : prune 4 [63] [109,117,119,121,123] hints4_63_2 = [] := by decide +kernel

private def hints4_63_3 : List ℕ := [25441384458131972600,8453406687479046648,1234834722320747767,25441066395536826872,25441148309153096184]

private theorem v4_63_3 : prune 4 [63] [124,125,129,132,133] hints4_63_3 = [] := by decide +kernel

private def hints4_63_4 : List ℕ := [2578205337120776696,0,25441707410815820280,25441631544513503736,7191412529885192696]

private theorem v4_63_4 : prune 4 [63] [134,135,138,145,146] hints4_63_4 = [135] := by decide +kernel

private def g4_63 : Guide := .node (hints4_63_0 ++ hints4_63_1 ++ hints4_63_2 ++ hints4_63_3 ++ hints4_63_4) []

private theorem p4_63 : sweep 4 tripleOK 2 g4_63 [65,74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [63] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v4_63_0 (join_pruning (by decide) v4_63_1 (join_pruning (by decide) v4_63_2 (join_pruning (by decide) v4_63_3 v4_63_4))))
  exact (check_cons rfl rfl)

private def hints4_65_74_0 : List ℕ := [3796916609987806572,9138817958244156780,12997612319031330156,12997932276915012972,12997538651752269164]

private theorem v4_65_74_0 : prune 4 [74,65] [103,105,117,119,125] hints4_65_74_0 = [] := by decide +kernel

private def hints4_65_74_1 : List ℕ := [3275703568201057644,6531806098789926252]

private theorem v4_65_74_1 : prune 4 [74,65] [135,145] hints4_65_74_1 = [] := by decide +kernel

private def g4_65_74 : Guide := .node (hints4_65_74_0 ++ hints4_65_74_1) []

private theorem p4_65_74 : sweep 4 tripleOK 1 g4_65_74 [103,105,117,119,125,135,145] [74,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_65_74_0 v4_65_74_1)
  exact rfl

private def hints4_65_103_0 : List ℕ := [8463123011990094221,7192630790097838292,3796893490657421993,3130861053183429897,3238470317266542804]

private theorem v4_65_103_0 : prune 4 [103,65] [105,117,119,125,135] hints4_65_103_0 = [] := by decide +kernel

private def hints4_65_103_1 : List ℕ := [6530601644874375380]

private theorem v4_65_103_1 : prune 4 [103,65] [145] hints4_65_103_1 = [] := by decide +kernel

private def g4_65_103 : Guide := .node (hints4_65_103_0 ++ hints4_65_103_1) []

private theorem p4_65_103 : sweep 4 tripleOK 1 g4_65_103 [105,117,119,125,135,145] [103,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_65_103_0 v4_65_103_1)
  exact rfl

private def hints4_65_105_0 : List ℕ := [7147436403077056321,3148375144314874537,8453406627735440337,3275232606259945684,1306841081691412281]

private theorem v4_65_105_0 : prune 4 [105,65] [117,119,125,135,145] hints4_65_105_0 = [] := by decide +kernel

private def g4_65_105 : Guide := .node (hints4_65_105_0) []

private theorem p4_65_105 : sweep 4 tripleOK 1 g4_65_105 [117,119,125,135,145] [105,65] = true := by
  apply node_checked (good := []) v4_65_105_0
  exact rfl

private def hints4_65_117_0 : List ℕ := [2940967122625571497,4562296533182161108,7147436403077055904,1306841065186238676]

private theorem v4_65_117_0 : prune 4 [117,65] [119,125,135,145] hints4_65_117_0 = [] := by decide +kernel

private def g4_65_117 : Guide := .node (hints4_65_117_0) []

private theorem p4_65_117 : sweep 4 tripleOK 1 g4_65_117 [119,125,135,145] [117,65] = true := by
  apply node_checked (good := []) v4_65_117_0
  exact rfl

private def hints4_65_119_0 : List ℕ := [2940967172492257961,8480637103122803369,6530603782845574987]

private theorem v4_65_119_0 : prune 4 [119,65] [125,135,145] hints4_65_119_0 = [] := by decide +kernel

private def g4_65_119 : Guide := .node (hints4_65_119_0) []

private theorem p4_65_119 : sweep 4 tripleOK 1 g4_65_119 [125,135,145] [119,65] = true := by
  apply node_checked (good := []) v4_65_119_0
  exact rfl

private def hints4_65_125_0 : List ℕ := [8453406627735438177,2613119693863624916]

private theorem v4_65_125_0 : prune 4 [125,65] [135,145] hints4_65_125_0 = [] := by decide +kernel

private def g4_65_125 : Guide := .node (hints4_65_125_0) []

private theorem p4_65_125 : sweep 4 tripleOK 1 g4_65_125 [135,145] [125,65] = true := by
  apply node_checked (good := []) v4_65_125_0
  exact rfl

private def hints4_65_135_0 : List ℕ := [3256899720342831974]

private theorem v4_65_135_0 : prune 4 [135,65] [145] hints4_65_135_0 = [] := by decide +kernel

private def g4_65_135 : Guide := .node (hints4_65_135_0) []

private theorem p4_65_135 : sweep 4 tripleOK 1 g4_65_135 [145] [135,65] = true := by
  apply node_checked (good := []) v4_65_135_0
  exact rfl

private def hints4_65_0 : List ℕ := [0,23360864524219089553,2342230811034175577,21545425140753526248,19603005359142479073]

private theorem v4_65_0 : prune 4 [65] [74,77,79,80,89] hints4_65_0 = [74] := by decide +kernel

private def hints4_65_1 : List ℕ := [23424079914737971110,11039508553799469572,0,0,2490712230733684948]

private theorem v4_65_1 : prune 4 [65] [91,99,103,105,109] hints4_65_1 = [103,105] := by decide +kernel

private def hints4_65_2 : List ℕ := [0,0,3832868990948642901,5814616214866075860,15682084065607000276]

private theorem v4_65_2 : prune 4 [65] [117,119,121,123,124] hints4_65_2 = [117,119] := by decide +kernel

private def hints4_65_3 : List ℕ := [0,7813896170397343956,3261082796832170196,5233496881154531540,5864001437160284372]

private theorem v4_65_3 : prune 4 [65] [125,129,132,133,134] hints4_65_3 = [125] := by decide +kernel

private def hints4_65_4 : List ℕ := [0,1279895753557385428,0,2617469241469804756]

private theorem v4_65_4 : prune 4 [65] [135,138,145,146] hints4_65_4 = [135,145] := by decide +kernel

private def g4_65 : Guide := .node (hints4_65_0 ++ hints4_65_1 ++ hints4_65_2 ++ hints4_65_3 ++ hints4_65_4) [(74,g4_65_74), (103,g4_65_103), (105,g4_65_105), (117,g4_65_117), (119,g4_65_119), (125,g4_65_125), (135,g4_65_135)]

private theorem p4_65 : sweep 4 tripleOK 2 g4_65 [74,77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [65] = true := by
  apply node_checked (good := [74,103,105,117,119,125,135,145]) (join_pruning (by decide) v4_65_0 (join_pruning (by decide) v4_65_1 (join_pruning (by decide) v4_65_2 (join_pruning (by decide) v4_65_3 v4_65_4))))
  exact (check_cons p4_65_74 (check_cons p4_65_103 (check_cons p4_65_105 (check_cons p4_65_117 (check_cons p4_65_119 (check_cons p4_65_125 (check_cons p4_65_135 (check_cons rfl rfl))))))))

private def hints4_74_77_0 : List ℕ := [9140655310900887774,3240939799045538014]

private theorem v4_74_77_0 : prune 4 [77,74] [105,135] hints4_74_77_0 = [] := by decide +kernel

private def g4_74_77 : Guide := .node (hints4_74_77_0) []

private theorem p4_74_77 : sweep 4 tripleOK 1 g4_74_77 [105,135] [77,74] = true := by
  apply node_checked (good := []) v4_74_77_0
  exact rfl

private def hints4_74_105_0 : List ℕ := [3275703746986311901]

private theorem v4_74_105_0 : prune 4 [105,74] [135] hints4_74_105_0 = [] := by decide +kernel

private def g4_74_105 : Guide := .node (hints4_74_105_0) []

private theorem p4_74_105 : sweep 4 tripleOK 1 g4_74_105 [135] [105,74] = true := by
  apply node_checked (good := []) v4_74_105_0
  exact rfl

private def hints4_74_0 : List ℕ := [0,12997674461328753444,12997991247246066034,19603005390063829213,13000247878132412326]

private theorem v4_74_0 : prune 4 [74] [77,79,80,89,91] hints4_74_0 = [77] := by decide +kernel

private def hints4_74_1 : List ℕ := [25433413835802869981,26107749225057550557,0,2490712230699013329,12997612438760784093]

private theorem v4_74_1 : prune 4 [74] [99,103,105,109,117] hints4_74_1 = [105] := by decide +kernel

private def hints4_74_2 : List ℕ := [12372974818583707869,31587946513081144246493,5814616214869704925,15682084065610629341,8454843114183000285]

private theorem v4_74_2 : prune 4 [74] [119,121,123,124,125] hints4_74_2 = [] := by decide +kernel

private def hints4_74_3 : List ℕ := [7815331967163498717,3906207500538020061,2573142302827020509,5865273572117250269,0]

private theorem v4_74_3 : prune 4 [74] [129,132,133,134,135] hints4_74_3 = [135] := by decide +kernel

private def hints4_74_4 : List ℕ := [1279895753561014493,1306841231552741597,7189332048254402781]

private theorem v4_74_4 : prune 4 [74] [138,145,146] hints4_74_4 = [] := by decide +kernel

private def g4_74 : Guide := .node (hints4_74_0 ++ hints4_74_1 ++ hints4_74_2 ++ hints4_74_3 ++ hints4_74_4) [(77,g4_74_77), (105,g4_74_105)]

private theorem p4_74 : sweep 4 tripleOK 2 g4_74 [77,79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [74] = true := by
  apply node_checked (good := [77,105,135]) (join_pruning (by decide) v4_74_0 (join_pruning (by decide) v4_74_1 (join_pruning (by decide) v4_74_2 (join_pruning (by decide) v4_74_3 v4_74_4))))
  exact (check_cons p4_74_77 (check_cons p4_74_105 (check_cons rfl rfl)))

private def hints4_77_0 : List ℕ := [5608858427458322801,5679402533695679976,19602517274749543069,23360864553612865446,10969116760683487455]

private theorem v4_77_0 : prune 4 [77] [79,80,89,91,99] hints4_77_0 = [] := by decide +kernel

private def hints4_77_1 : List ℕ := [3132853409058824415,14941291632024264927,1817802248245881213,1835816716376121567,3150867807568306399]

private theorem v4_77_1 : prune 4 [77] [103,105,109,117,119] hints4_77_1 = [] := by decide +kernel

private def hints4_77_2 : List ℕ := [3835414950928621791,3821904152046510303,4504293276740919519,1232334366308475103,1236837965935845599]

private theorem v4_77_2 : prune 4 [77] [121,123,124,125,129] hints4_77_2 = [] := by decide +kernel

private def hints4_77_3 : List ℕ := [1903370710786679007,2574407055264882911,23362317598497874143,3240940055397834975,7154568238822760671]

private theorem v4_77_3 : prune 4 [77] [132,133,134,135,138] hints4_77_3 = [] := by decide +kernel

private def hints4_77_4 : List ℕ := [6533071127723548895,7190597036378595551]

private theorem v4_77_4 : prune 4 [77] [145,146] hints4_77_4 = [] := by decide +kernel

private def g4_77 : Guide := .node (hints4_77_0 ++ hints4_77_1 ++ hints4_77_2 ++ hints4_77_3 ++ hints4_77_4) []

private theorem p4_77 : sweep 4 tripleOK 2 g4_77 [79,80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [77] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_77_0 (join_pruning (by decide) v4_77_1 (join_pruning (by decide) v4_77_2 (join_pruning (by decide) v4_77_3 v4_77_4))))
  exact rfl

private def hints4_79_0 : List ℕ := [21545505031379026146,19603005379790155094,18163875549991846849,11113484776974101846,3130861044263988566]

private theorem v4_79_0 : prune 4 [79] [80,89,91,99,103] hints4_79_0 = [] := by decide +kernel

private def hints4_79_1 : List ℕ := [9138817978315746646,2490712180469149014,7147436394157616470,12371772490605047126,2504287329555499111]

private theorem v4_79_1 : prune 4 [79] [105,109,117,119,121] hints4_79_1 = [] := by decide +kernel

private def hints4_79_2 : List ℕ := [3842833855911734614,4503885907685190998,8453406618815999318,1235492113978142038,3904852908788067670]

private theorem v4_79_2 : prune 4 [79] [123,124,125,129,132] hints4_79_2 = [] := by decide +kernel

private def hints4_79_3 : List ℕ := [2574179406632627542,5864001210066316630,0,7155379266156670294,1306841072771968342]

private theorem v4_79_3 : prune 4 [79] [133,134,135,138,145] hints4_79_3 = [135] := by decide +kernel

private def hints4_79_4 : List ℕ := [2617867401650679126]

private theorem v4_79_4 : prune 4 [79] [146] hints4_79_4 = [] := by decide +kernel

private def g4_79 : Guide := .node (hints4_79_0 ++ hints4_79_1 ++ hints4_79_2 ++ hints4_79_3 ++ hints4_79_4) []

private theorem p4_79 : sweep 4 tripleOK 2 g4_79 [80,89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [79] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v4_79_0 (join_pruning (by decide) v4_79_1 (join_pruning (by decide) v4_79_2 (join_pruning (by decide) v4_79_3 v4_79_4))))
  exact (check_cons rfl rfl)

private def hints4_80_0 : List ℕ := [27359737746926235112,5634207911864593896,10966469840741174054,3130855536789188072,21546234941804801512]

private theorem v4_80_0 : prune 4 [80] [89,91,99,103,105] hints4_80_0 = [] := by decide +kernel

private def hints4_80_1 : List ℕ := [5715272793942289896,1834304828245962216,21545764350828113384,3832868972112539112,5814613336853212648]

private theorem v4_80_1 : prune 4 [80] [109,117,119,121,123] hints4_80_1 = [] := by decide +kernel

private def hints4_80_2 : List ℕ := [21545451539770011112,8453406608899337704,1235492104061480424,3904852898871406056,13662041679302127080]

private theorem v4_80_2 : prune 4 [80] [124,125,129,132,133] hints4_80_2 = [] := by decide +kernel

private def hints4_80_3 : List ℕ := [5864001200149655016,3240872670264454632,7155379256240008680,21546017788258315752,2617867391734017512]

private theorem v4_80_3 : prune 4 [80] [134,135,138,145,146] hints4_80_3 = [] := by decide +kernel

private def g4_80 : Guide := .node (hints4_80_0 ++ hints4_80_1 ++ hints4_80_2 ++ hints4_80_3) []

private theorem p4_80 : sweep 4 tripleOK 2 g4_80 [89,91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [80] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_80_0 (join_pruning (by decide) v4_80_1 (join_pruning (by decide) v4_80_2 v4_80_3)))
  exact rfl

private def hints4_89_0 : List ℕ := [19603005390063832998,25433174954952894100,3796916670397843541,9141143633119323796,2490712190706947281]

private theorem v4_89_0 : prune 4 [89] [91,99,103,105,109] hints4_89_0 = [] := by decide +kernel

private def hints4_89_1 : List ℕ := [27359591532070080593,19603005411261949588,27359835615791425172,5817486942418511508,19603005390099752596]

private theorem v4_89_1 : prune 4 [89] [117,119,121,123,124] hints4_89_1 = [] := by decide +kernel

private def hints4_89_2 : List ℕ := [1229852796968773449,7817085138450523796,3905017108808083092,2601917071878270203,5864001582853793428]

private theorem v4_89_2 : prune 4 [89] [125,129,132,133,134] hints4_89_2 = [] := by decide +kernel

private def hints4_89_3 : List ℕ := [3241427943826820494,1954718475553400468,1306841445559445140,10456194546874354517]

private theorem v4_89_3 : prune 4 [89] [135,138,145,146] hints4_89_3 = [] := by decide +kernel

private def g4_89 : Guide := .node (hints4_89_0 ++ hints4_89_1 ++ hints4_89_2 ++ hints4_89_3) []

private theorem p4_89 : sweep 4 tripleOK 2 g4_89 [91,99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [89] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_89_0 (join_pruning (by decide) v4_89_1 (join_pruning (by decide) v4_89_2 v4_89_3)))
  exact rfl

private def hints4_91_0 : List ℕ := [23424080099627984107,3797392738684815179,9140663047748874150,1815648373944142513,23423445576124755878]

private theorem v4_91_0 : prune 4 [91] [99,103,105,109,117] hints4_91_0 = [] := by decide +kernel

private def hints4_91_1 : List ℕ := [8483137483093864358,23423527410172479011,23424079985028417931,4506459012165185446,23424079914765437487]

private theorem v4_91_1 : prune 4 [91] [119,121,123,124,125] hints4_91_1 = [] := by decide +kernel

private def hints4_91_2 : List ℕ := [1241349282282106790,3245451116461977510,23424889176104660902,2576917417684660134,23424079914765438205]

private theorem v4_91_2 : prune 4 [91] [129,132,133,134,135] hints4_91_2 = [] := by decide +kernel

private def hints4_91_3 : List ℕ := [23424080277936041894,2614947168630108124,2617469241474707366]

private theorem v4_91_3 : prune 4 [91] [138,145,146] hints4_91_3 = [] := by decide +kernel

private def g4_91 : Guide := .node (hints4_91_0 ++ hints4_91_1 ++ hints4_91_2 ++ hints4_91_3) []

private theorem p4_91 : sweep 4 tripleOK 2 g4_91 [99,103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [91] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_91_0 (join_pruning (by decide) v4_91_1 (join_pruning (by decide) v4_91_2 v4_91_3)))
  exact rfl

private def hints4_99_117_0 : List ℕ := [25433166946714583449,0,25432624405121377687]

private theorem v4_99_117_0 : prune 4 [117,99] [119,125,145] hints4_99_117_0 = [125] := by decide +kernel

private def g4_99_117 : Guide := .node (hints4_99_117_0) []

private theorem p4_99_117 : sweep 4 tripleOK 1 g4_99_117 [119,125,145] [117,99] = true := by
  apply node_checked (good := [125]) v4_99_117_0
  exact (check_cons rfl rfl)

private def hints4_99_119_0 : List ℕ := [69495870158932688053219,25432624406183259979]

private theorem v4_99_119_0 : prune 4 [119,99] [125,145] hints4_99_119_0 = [] := by decide +kernel

private def g4_99_119 : Guide := .node (hints4_99_119_0) []

private theorem p4_99_119 : sweep 4 tripleOK 1 g4_99_119 [125,145] [119,99] = true := by
  apply node_checked (good := []) v4_99_119_0
  exact rfl

private def hints4_99_125_0 : List ℕ := [0]

private theorem v4_99_125_0 : prune 4 [125,99] [145] hints4_99_125_0 = [145] := by decide +kernel

private def g4_99_125 : Guide := .node (hints4_99_125_0) []

private theorem p4_99_125 : sweep 4 tripleOK 1 g4_99_125 [145] [125,99] = true := by
  apply node_checked (good := [145]) v4_99_125_0
  exact (check_cons rfl rfl)

private def hints4_99_0 : List ℕ := [8465368227495682739,9140908259789530069,6491025745502975185,0,0]

private theorem v4_99_0 : prune 4 [99] [103,105,109,117,119] hints4_99_0 = [117,119] := by decide +kernel

private def hints4_99_1 : List ℕ := [6504383742343146445,25433013073297630467,15684638440711632821,0,25431978973139593907]

private theorem v4_99_1 : prune 4 [99] [121,123,124,125,129] hints4_99_1 = [125] := by decide +kernel

private def hints4_99_2 : List ℕ := [25432059237488423733,2572894246215658022,5866791330691182400,3277221564680877001,7152902195019576993]

private theorem v4_99_2 : prune 4 [99] [132,133,134,135,138] hints4_99_2 = [] := by decide +kernel

private def hints4_99_3 : List ℕ := [0,25432704650813929999]

private theorem v4_99_3 : prune 4 [99] [145,146] hints4_99_3 = [145] := by decide +kernel

private def g4_99 : Guide := .node (hints4_99_0 ++ hints4_99_1 ++ hints4_99_2 ++ hints4_99_3) [(117,g4_99_117), (119,g4_99_119), (125,g4_99_125)]

private theorem p4_99 : sweep 4 tripleOK 2 g4_99 [103,105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [99] = true := by
  apply node_checked (good := [117,119,125,145]) (join_pruning (by decide) v4_99_0 (join_pruning (by decide) v4_99_1 (join_pruning (by decide) v4_99_2 v4_99_3)))
  exact (check_cons p4_99_117 (check_cons p4_99_119 (check_cons p4_99_125 (check_cons rfl rfl))))

private def hints4_103_0 : List ℕ := [26109190636489318797,26107671081887118545,26107830530678498833,8483465089377248519,3131662657568074411]

private theorem v4_103_0 : prune 4 [103] [105,109,117,119,121] hints4_103_0 = [] := by decide +kernel

private def hints4_103_1 : List ℕ := [26108000405229954597,1891975334337096801,1229946189076638985,1234449788704008171,26107599093398693393]

private theorem v4_103_1 : prune 4 [103] [123,124,125,129,132] hints4_103_1 = [] := by decide +kernel

private def hints4_103_2 : List ℕ := [2572018878059423249,26107681546864952849,3238551622912648721,26107523227096381959,0]

private theorem v4_103_2 : prune 4 [103] [133,134,135,138,145] hints4_103_2 = [145] := by decide +kernel

private def hints4_103_3 : List ℕ := [3796917013859940589]

private theorem v4_103_3 : prune 4 [103] [146] hints4_103_3 = [] := by decide +kernel

private def g4_103 : Guide := .node (hints4_103_0 ++ hints4_103_1 ++ hints4_103_2 ++ hints4_103_3) []

private theorem p4_103 : sweep 4 tripleOK 2 g4_103 [105,109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [103] = true := by
  apply node_checked (good := [145]) (join_pruning (by decide) v4_103_0 (join_pruning (by decide) v4_103_1 (join_pruning (by decide) v4_103_2 v4_103_3)))
  exact (check_cons rfl rfl)

private def hints4_105_125_0 : List ℕ := [2613119898152774629]

private theorem v4_105_125_0 : prune 4 [125,105] [145] hints4_105_125_0 = [] := by decide +kernel

private def g4_105_125 : Guide := .node (hints4_105_125_0) []

private theorem p4_105_125 : sweep 4 tripleOK 1 g4_105_125 [145] [125,105] = true := by
  apply node_checked (good := []) v4_105_125_0
  exact rfl

private def hints4_105_0 : List ℕ := [2491505251041321361,9139627211302676289,9139627250355184757,9138597713937065781,5188856728093591349]

private theorem v4_105_0 : prune 4 [105] [109,117,119,121,123] hints4_105_0 = [] := by decide +kernel

private def hints4_105_1 : List ℕ := [15682649385251289013,0,9787275835162404661,3928254357960566581,5234298260098557749]

private theorem v4_105_1 : prune 4 [105] [124,125,129,132,133] hints4_105_1 = [125] := by decide +kernel

private def hints4_105_2 : List ℕ := [5864001397794015029,3275232606286325557,1954718475553400517,0,7189568993016330187]

private theorem v4_105_2 : prune 4 [105] [134,135,138,145,146] hints4_105_2 = [145] := by decide +kernel

private def g4_105 : Guide := .node (hints4_105_0 ++ hints4_105_1 ++ hints4_105_2) [(125,g4_105_125)]

private theorem p4_105 : sweep 4 tripleOK 2 g4_105 [109,117,119,121,123,124,125,129,132,133,134,135,138,145,146] [105] = true := by
  apply node_checked (good := [125,145]) (join_pruning (by decide) v4_105_0 (join_pruning (by decide) v4_105_1 v4_105_2))
  exact (check_cons p4_105_125 (check_cons rfl rfl))

private def hints4_109_0 : List ℕ := [7192552646964290813,8481070323655947473,3855303035401675749,2490712230733685881,1891815885515961553]

private theorem v4_109_0 : prune 4 [109] [117,119,121,123,124] hints4_109_0 = [] := by decide +kernel

private def hints4_109_1 : List ℕ := [1229786740292498641,1234290339919869137,1900823084770702545,2571859429282164253,2490712407532287185]

private theorem v4_109_1 : prune 4 [109] [125,129,132,133,134] hints4_109_1 = [] := by decide +kernel

private def hints4_109_2 : List ℕ := [3238392174130836689,1279326336237761745,2612391825895240949,7188049047347918033]

private theorem v4_109_2 : prune 4 [109] [135,138,145,146] hints4_109_2 = [] := by decide +kernel

private def g4_109 : Guide := .node (hints4_109_0 ++ hints4_109_1 ++ hints4_109_2) []

private theorem p4_109 : sweep 4 tripleOK 2 g4_109 [117,119,121,123,124,125,129,132,133,134,135,138,145,146] [109] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_109_0 (join_pruning (by decide) v4_109_1 v4_109_2))
  exact rfl

private def hints4_117_125_0 : List ℕ := [4562465299222423941]

private theorem v4_117_125_0 : prune 4 [125,117] [145] hints4_117_125_0 = [] := by decide +kernel

private def g4_117_125 : Guide := .node (hints4_117_125_0) []

private theorem p4_117_125 : sweep 4 tripleOK 1 g4_117_125 [145] [125,117] = true := by
  apply node_checked (good := []) v4_117_125_0
  exact rfl

private def hints4_117_0 : List ℕ := [7193283958654697881,6504070381848161229,5887077202782013829,7147762391784142773,0]

private theorem v4_117_0 : prune 4 [117] [119,121,123,124,125] hints4_117_0 = [125] := by decide +kernel

private def hints4_117_1 : List ℕ := [7147364358913681797,3261478621016156549,5233496695248726421,5864559204658317701,3256975020420310432]

private theorem v4_117_1 : prune 4 [117] [129,132,133,134,135] hints4_117_1 = [] := by decide +kernel

private def hints4_117_2 : List ℕ := [7148085648202709511,0,1964442007119264271]

private theorem v4_117_2 : prune 4 [117] [138,145,146] hints4_117_2 = [145] := by decide +kernel

private def g4_117 : Guide := .node (hints4_117_0 ++ hints4_117_1 ++ hints4_117_2) [(125,g4_117_125)]

private theorem p4_117 : sweep 4 tripleOK 2 g4_117 [119,121,123,124,125,129,132,133,134,135,138,145,146] [117] = true := by
  apply node_checked (good := [125,145]) (join_pruning (by decide) v4_117_0 (join_pruning (by decide) v4_117_1 v4_117_2))
  exact (check_cons p4_117_125 (check_cons rfl rfl))

private def hints4_119_121_0 : List ℕ := [3834224502494372399,3832869149868942307,1234292145967965457,3261082796832549837,6503668499833530352]

private theorem v4_119_121_0 : prune 4 [121,119] [124,125,129,132,134] hints4_119_121_0 = [] := by decide +kernel

private def hints4_119_121_1 : List ℕ := [2506785983670904949]

private theorem v4_119_121_1 : prune 4 [121,119] [135] hints4_119_121_1 = [] := by decide +kernel

private def g4_119_121 : Guide := .node (hints4_119_121_0 ++ hints4_119_121_1) []

private theorem p4_119_121 : sweep 4 tripleOK 1 g4_119_121 [124,125,129,132,134,135] [121,119] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_119_121_0 v4_119_121_1)
  exact rfl

private def hints4_119_124_0 : List ℕ := [4506936162985837539,4503750326856611765,4504143743159993612,2576608809072465845,8480828194108646671]

private theorem v4_119_124_0 : prune 4 [124,119] [125,129,132,134,135] hints4_119_124_0 = [] := by decide +kernel

private def g4_119_124 : Guide := .node (hints4_119_124_0) []

private theorem p4_119_124 : sweep 4 tripleOK 1 g4_119_124 [125,129,132,134,135] [124,119] = true := by
  apply node_checked (good := []) v4_119_124_0
  exact rfl

private def hints4_119_125_0 : List ℕ := [9786472807188521955,3260756281141453795,12373534520262468579,22811207718999811043]

private theorem v4_119_125_0 : prune 4 [125,119] [129,132,134,135] hints4_119_125_0 = [] := by decide +kernel

private def g4_119_125 : Guide := .node (hints4_119_125_0) []

private theorem p4_119_125 : sweep 4 tripleOK 1 g4_119_125 [129,132,134,135] [125,119] = true := by
  apply node_checked (good := []) v4_119_125_0
  exact rfl

private def hints4_119_129_0 : List ℕ := [3260756829702349077,1234530190242612069,3275070773998986511]

private theorem v4_119_129_0 : prune 4 [129,119] [132,134,135] hints4_119_129_0 = [] := by decide +kernel

private def g4_119_129 : Guide := .node (hints4_119_129_0) []

private theorem p4_119_129 : sweep 4 tripleOK 1 g4_119_129 [132,134,135] [129,119] = true := by
  apply node_checked (good := []) v4_119_129_0
  exact rfl

private def hints4_119_132_0 : List ℕ := [5864002890832019880,3261641348775224591]

private theorem v4_119_132_0 : prune 4 [132,119] [134,135] hints4_119_132_0 = [] := by decide +kernel

private def g4_119_132 : Guide := .node (hints4_119_132_0) []

private theorem p4_119_132 : sweep 4 tripleOK 1 g4_119_132 [134,135] [132,119] = true := by
  apply node_checked (good := []) v4_119_132_0
  exact rfl

private def hints4_119_134_0 : List ℕ := [5865833301442512143]

private theorem v4_119_134_0 : prune 4 [134,119] [135] hints4_119_134_0 = [] := by decide +kernel

private def g4_119_134 : Guide := .node (hints4_119_134_0) []

private theorem p4_119_134 : sweep 4 tripleOK 1 g4_119_134 [135] [134,119] = true := by
  apply node_checked (good := []) v4_119_134_0
  exact rfl

private def hints4_119_0 : List ℕ := [0,5188690633452741311,0,0,0]

private theorem v4_119_0 : prune 4 [119] [121,123,124,125,129] hints4_119_0 = [121,124,125,129] := by decide +kernel

private def hints4_119_1 : List ℕ := [0,2571939870122747004,0,0,1954718475506924039]

private theorem v4_119_1 : prune 4 [119] [132,133,134,135,138] hints4_119_1 = [132,134,135] := by decide +kernel

private def hints4_119_2 : List ℕ := [1307554168471777099,1964446894776247723]

private theorem v4_119_2 : prune 4 [119] [145,146] hints4_119_2 = [] := by decide +kernel

private def g4_119 : Guide := .node (hints4_119_0 ++ hints4_119_1 ++ hints4_119_2) [(121,g4_119_121), (124,g4_119_124), (125,g4_119_125), (129,g4_119_129), (132,g4_119_132), (134,g4_119_134)]

private theorem p4_119 : sweep 4 tripleOK 2 g4_119 [121,123,124,125,129,132,133,134,135,138,145,146] [119] = true := by
  apply node_checked (good := [121,124,125,129,132,134,135]) (join_pruning (by decide) v4_119_0 (join_pruning (by decide) v4_119_1 v4_119_2))
  exact (check_cons p4_119_121 (check_cons p4_119_124 (check_cons p4_119_125 (check_cons p4_119_129 (check_cons p4_119_132 (check_cons p4_119_134 (check_cons rfl rfl)))))))

private def hints4_121_125_0 : List ℕ := [1964126397287209487]

private theorem v4_121_125_0 : prune 4 [125,121] [146] hints4_121_125_0 = [] := by decide +kernel

private def g4_121_125 : Guide := .node (hints4_121_125_0) []

private theorem p4_121_125 : sweep 4 tripleOK 1 g4_121_125 [146] [125,121] = true := by
  apply node_checked (good := []) v4_121_125_0
  exact rfl

private def hints4_121_0 : List ℕ := [5220139847651380173,3834224502494372399,0,1234292145967965457,3905016758230420429]

private theorem v4_121_0 : prune 4 [121] [123,124,125,129,132] hints4_121_0 = [125] := by decide +kernel

private def hints4_121_1 : List ℕ := [6503665907700900843,2576526866390820848,3832869287040690293,1279490173708122631,1306837836647525325]

private theorem v4_121_1 : prune 4 [121] [133,134,135,138,145] hints4_121_1 = [] := by decide +kernel

private def hints4_121_2 : List ℕ := [0]

private theorem v4_121_2 : prune 4 [121] [146] hints4_121_2 = [146] := by decide +kernel

private def g4_121 : Guide := .node (hints4_121_0 ++ hints4_121_1 ++ hints4_121_2) [(125,g4_121_125)]

private theorem p4_121 : sweep 4 tripleOK 2 g4_121 [123,124,125,129,132,133,134,135,138,145,146] [121] = true := by
  apply node_checked (good := [125,146]) (join_pruning (by decide) v4_121_0 (join_pruning (by decide) v4_121_1 v4_121_2))
  exact (check_cons p4_121_125 (check_cons rfl rfl))

private def hints4_123_0 : List ℕ := [5188856562749233077,0,5887399409673218298,3261239535558371578,5815410778119283546]

private theorem v4_123_0 : prune 4 [123] [124,125,129,132,133] hints4_123_0 = [125] := by decide +kernel

private def hints4_123_1 : List ℕ := [5188856562762385089,3842834160929202891,1946188444366186761,2612721189217020154,7188454797301733903]

private theorem v4_123_1 : prune 4 [123] [134,135,138,145,146] hints4_123_1 = [] := by decide +kernel

private def g4_123 : Guide := .node (hints4_123_0 ++ hints4_123_1) []

private theorem p4_123 : sweep 4 tripleOK 2 g4_123 [124,125,129,132,133,134,135,138,145,146] [123] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v4_123_0 v4_123_1)
  exact (check_cons rfl rfl)

private def hints4_124_0 : List ℕ := [15682090872302117136,9786871764500248501,3905171040033670412,13662042061609951800,15681848429970462645]

private theorem v4_124_0 : prune 4 [124] [125,129,132,133,134] hints4_124_0 = [] := by decide +kernel

private def hints4_124_1 : List ℕ := [0,1954718475553404853,15681693429001394101,2617468860944742325]

private theorem v4_124_1 : prune 4 [124] [135,138,145,146] hints4_124_1 = [135] := by decide +kernel

private def g4_124 : Guide := .node (hints4_124_0 ++ hints4_124_1) []

private theorem p4_124 : sweep 4 tripleOK 2 g4_124 [125,129,132,133,134,135,138,145,146] [124] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v4_124_0 v4_124_1)
  exact (check_cons rfl rfl)

private def hints4_125_132_0 : List ℕ := [4562296845776987259,3243624070524093563,10702372487866093806715,4562296953556133001]

private theorem v4_125_132_0 : prune 4 [132,125] [135,138,145,146] hints4_125_132_0 = [] := by decide +kernel

private def g4_125_132 : Guide := .node (hints4_125_132_0) []

private theorem p4_125_132 : sweep 4 tripleOK 1 g4_125_132 [135,138,145,146] [132,125] = true := by
  apply node_checked (good := []) v4_125_132_0
  exact rfl

private def hints4_125_135_0 : List ℕ := [7154501168615137563,2612238207125603899,26826128424977804944225]

private theorem v4_125_135_0 : prune 4 [135,125] [138,145,146] hints4_125_135_0 = [] := by decide +kernel

private def g4_125_135 : Guide := .node (hints4_125_135_0) []

private theorem p4_125_135 : sweep 4 tripleOK 1 g4_125_135 [138,145,146] [135,125] = true := by
  apply node_checked (good := []) v4_125_135_0
  exact rfl

private def hints4_125_138_0 : List ℕ := [16020227909644729096711,1284403410703088135]

private theorem v4_125_138_0 : prune 4 [138,125] [145,146] hints4_125_138_0 = [] := by decide +kernel

private def g4_125_138 : Guide := .node (hints4_125_138_0) []

private theorem p4_125_138 : sweep 4 tripleOK 1 g4_125_138 [145,146] [138,125] = true := by
  apply node_checked (good := []) v4_125_138_0
  exact rfl

private def hints4_125_145_0 : List ℕ := [4562465299273736484]

private theorem v4_125_145_0 : prune 4 [145,125] [146] hints4_125_145_0 = [] := by decide +kernel

private def g4_125_145 : Guide := .node (hints4_125_145_0) []

private theorem p4_125_145 : sweep 4 tripleOK 1 g4_125_145 [146] [145,125] = true := by
  apply node_checked (good := []) v4_125_145_0
  exact rfl

private def hints4_125_0 : List ℕ := [64018655344023733428645,0,4562462000709055141,5864718868496721311,0]

private theorem v4_125_0 : prune 4 [125] [129,132,133,134,135] hints4_125_0 = [132,135] := by decide +kernel

private def hints4_125_1 : List ℕ := [0,0,0]

private theorem v4_125_1 : prune 4 [125] [138,145,146] hints4_125_1 = [138,145,146] := by decide +kernel

private def g4_125 : Guide := .node (hints4_125_0 ++ hints4_125_1) [(132,g4_125_132), (135,g4_125_135), (138,g4_125_138), (145,g4_125_145)]

private theorem p4_125 : sweep 4 tripleOK 2 g4_125 [129,132,133,134,135,138,145,146] [125] = true := by
  apply node_checked (good := [132,135,138,145,146]) (join_pruning (by decide) v4_125_0 v4_125_1)
  exact (check_cons p4_125_132 (check_cons p4_125_135 (check_cons p4_125_138 (check_cons p4_125_145 (check_cons rfl rfl)))))

private def hints4_129_0 : List ℕ := [9787275835023450389,7814061097175261607,7813896170423976805,3257056375336235977,1955756876734306823]

private theorem v4_129_0 : prune 4 [129] [132,133,134,135,138] hints4_129_0 = [] := by decide +kernel

private def hints4_129_1 : List ℕ := [9786640965084269235,7814622782244157967]

private theorem v4_129_1 : prune 4 [129] [145,146] hints4_129_1 = [] := by decide +kernel

private def g4_129 : Guide := .node (hints4_129_0 ++ hints4_129_1) []

private theorem p4_129 : sweep 4 tripleOK 2 g4_129 [132,133,134,135,138,145,146] [129] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v4_129_0 v4_129_1)
  exact rfl

private def hints4_132_145_0 : List ℕ := [3927936049371799843]

private theorem v4_132_145_0 : prune 4 [145,132] [146] hints4_132_145_0 = [] := by decide +kernel

private def g4_132_145 : Guide := .node (hints4_132_145_0) []

private theorem p4_132_145 : sweep 4 tripleOK 1 g4_132_145 [146] [145,132] = true := by
  apply node_checked (good := []) v4_132_145_0
  exact rfl

private def hints4_132_0 : List ℕ := [3905016904696504598,393526571283153016380015016,3927536946531062729,15939270561816127792118,0]

private theorem v4_132_0 : prune 4 [132] [133,134,135,138,145] hints4_132_0 = [145] := by decide +kernel

private def hints4_132_1 : List ℕ := [0]

private theorem v4_132_1 : prune 4 [132] [146] hints4_132_1 = [146] := by decide +kernel

private def g4_132 : Guide := .node (hints4_132_0 ++ hints4_132_1) [(145,g4_132_145)]

private theorem p4_132 : sweep 4 tripleOK 2 g4_132 [133,134,135,138,145,146] [132] = true := by
  apply node_checked (good := [145,146]) (join_pruning (by decide) v4_132_0 v4_132_1)
  exact (check_cons p4_132_145 (check_cons rfl rfl))

private def hints4_133_0 : List ℕ := [2576373100998824613,5233496881156923819,1283840124735513444,5233342399770829815,0]

private theorem v4_133_0 : prune 4 [133] [134,135,138,145,146] hints4_133_0 = [146] := by decide +kernel

private def g4_133 : Guide := .node (hints4_133_0) []

private theorem p4_133 : sweep 4 tripleOK 2 g4_133 [134,135,138,145,146] [133] = true := by
  apply node_checked (good := [146]) v4_133_0
  exact (check_cons rfl rfl)

private def hints4_134_145_0 : List ℕ := [6531495704926643192]

private theorem v4_134_145_0 : prune 4 [145,134] [146] hints4_134_145_0 = [] := by decide +kernel

private def g4_134_145 : Guide := .node (hints4_134_145_0) []

private theorem p4_134_145 : sweep 4 tripleOK 1 g4_134_145 [146] [145,134] = true := by
  apply node_checked (good := []) v4_134_145_0
  exact rfl

private def hints4_134_0 : List ℕ := [5864082251301069082,2578205680703226574,0,0]

private theorem v4_134_0 : prune 4 [134] [135,138,145,146] hints4_134_0 = [145,146] := by decide +kernel

private def g4_134 : Guide := .node (hints4_134_0) [(145,g4_134_145)]

private theorem p4_134 : sweep 4 tripleOK 2 g4_134 [135,138,145,146] [134] = true := by
  apply node_checked (good := [145,146]) v4_134_0
  exact (check_cons p4_134_145 (check_cons rfl rfl))

private def hints4_135_0 : List ℕ := [3238961484272820507,87673798526474354832253798,0]

private theorem v4_135_0 : prune 4 [135] [138,145,146] hints4_135_0 = [146] := by decide +kernel

private def g4_135 : Guide := .node (hints4_135_0) []

private theorem p4_135 : sweep 4 tripleOK 2 g4_135 [138,145,146] [135] = true := by
  apply node_checked (good := [146]) v4_135_0
  exact (check_cons rfl rfl)

private def hints4_138_0 : List ℕ := [0,1284403410703088135]

private theorem v4_138_0 : prune 4 [138] [145,146] hints4_138_0 = [145] := by decide +kernel

private def g4_138 : Guide := .node (hints4_138_0) []

private theorem p4_138 : sweep 4 tripleOK 2 g4_138 [145,146] [138] = true := by
  apply node_checked (good := [145]) v4_138_0
  exact (check_cons rfl rfl)

private def hints4_145_0 : List ℕ := [0]

private theorem v4_145_0 : prune 4 [145] [146] hints4_145_0 = [146] := by decide +kernel

private def g4_145 : Guide := .node (hints4_145_0) []

private theorem p4_145 : sweep 4 tripleOK 2 g4_145 [146] [145] = true := by
  apply node_checked (good := [146]) v4_145_0
  exact (check_cons rfl rfl)

private def guide4 : ℕ → Guide
  | 4 => g4_4
  | 5 => g4_5
  | 9 => g4_9
  | 12 => g4_12
  | 13 => g4_13
  | 15 => g4_15
  | 19 => g4_19
  | 20 => g4_20
  | 24 => g4_24
  | 29 => g4_29
  | 30 => g4_30
  | 38 => g4_38
  | 40 => g4_40
  | 52 => g4_52
  | 57 => g4_57
  | 63 => g4_63
  | 65 => g4_65
  | 74 => g4_74
  | 77 => g4_77
  | 79 => g4_79
  | 80 => g4_80
  | 89 => g4_89
  | 91 => g4_91
  | 99 => g4_99
  | 103 => g4_103
  | 105 => g4_105
  | 109 => g4_109
  | 117 => g4_117
  | 119 => g4_119
  | 121 => g4_121
  | 123 => g4_123
  | 124 => g4_124
  | 125 => g4_125
  | 129 => g4_129
  | 132 => g4_132
  | 133 => g4_133
  | 134 => g4_134
  | 135 => g4_135
  | 138 => g4_138
  | 145 => g4_145
  | 146 => .node [] []
  | _ => .node [] []

private def test4 (x : ℕ) : Bool := sweep 4 tripleOK 2 (guide4 x) (start4.filter (x < ·)) [x]

private theorem verified4 : start4.all test4 = true :=
  (check_cons p4_4 (check_cons p4_5 (check_cons p4_9 (check_cons p4_12 (check_cons p4_13 (check_cons p4_15 (check_cons p4_19 (check_cons p4_20 (check_cons p4_24 (check_cons p4_29 (check_cons p4_30 (check_cons p4_38 (check_cons p4_40 (check_cons p4_52 (check_cons p4_57 (check_cons p4_63 (check_cons p4_65 (check_cons p4_74 (check_cons p4_77 (check_cons p4_79 (check_cons p4_80 (check_cons p4_89 (check_cons p4_91 (check_cons p4_99 (check_cons p4_103 (check_cons p4_105 (check_cons p4_109 (check_cons p4_117 (check_cons p4_119 (check_cons p4_121 (check_cons p4_123 (check_cons p4_124 (check_cons p4_125 (check_cons p4_129 (check_cons p4_132 (check_cons p4_133 (check_cons p4_134 (check_cons p4_135 (check_cons p4_138 (check_cons p4_145 (check_cons rfl rfl)))))))))))))))))))))))))))))))))))))))))
private def start5 : List ℕ := [4,5,9,12,13,15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146]

private def hints5_4_5_15_0 : List ℕ := [32950556045670532432617]

private theorem v5_4_5_15_0 : prune 5 [15,5,4] [20] hints5_4_5_15_0 = [] := by decide +kernel

private def g5_4_5_15 : Guide := .node (hints5_4_5_15_0) []

private theorem p5_4_5_15 : sweep 5 (fun _ => false) 1 g5_4_5_15 [20] [15,5,4] = true := by
  apply node_checked (good := []) v5_4_5_15_0
  exact rfl

private def hints5_4_5_0 : List ℕ := [174924710094935753425046,174926745890791818985622,0,0,174920133961125513592982]

private theorem v5_4_5_0 : prune 5 [5,4] [9,12,15,20,24] hints5_4_5_0 = [15,20] := by decide +kernel

private def hints5_4_5_1 : List ℕ := [174924736802123053990038,202086986329627628339350,174912983618177277075607,35027296032328338571414,13740410896822977101974]

private theorem v5_4_5_1 : prune 5 [5,4] [29,38,65,79,80] hints5_4_5_1 = [] := by decide +kernel

private def hints5_4_5_2 : List ℕ := [79590222805527895933078,74871826905436754477206,25809901329021622788247,36914843049780430700694,37374335582486066823318]

private theorem v5_4_5_2 : prune 5 [5,4] [99,105,119,124,125] hints5_4_5_2 = [] := by decide +kernel

private def hints5_4_5_3 : List ℕ := [26549230258249272893591,10705644388663470260374]

private theorem v5_4_5_3 : prune 5 [5,4] [135,145] hints5_4_5_3 = [] := by decide +kernel

private def g5_4_5 : Guide := .node (hints5_4_5_0 ++ hints5_4_5_1 ++ hints5_4_5_2 ++ hints5_4_5_3) [(15,g5_4_5_15)]

private theorem p5_4_5 : sweep 5 (fun _ => false) 2 g5_4_5 [9,12,15,20,24,29,38,65,79,80,99,105,119,124,125,135,145] [5,4] = true := by
  apply node_checked (good := [15,20]) (join_pruning (by decide) v5_4_5_0 (join_pruning (by decide) v5_4_5_1 (join_pruning (by decide) v5_4_5_2 v5_4_5_3)))
  exact (check_cons p5_4_5_15 (check_cons rfl rfl))

private def hints5_4_9_0 : List ℕ := [120580602217133946151359,103897435662148996694907,180529196641217309532309,99172471013503038341269,180532547000530757697685]

private theorem v5_4_9_0 : prune 5 [9,4] [12,15,20,24,29] hints5_4_9_0 = [] := by decide +kernel

private def hints5_4_9_1 : List ℕ := [192522903470183525073045,7834102279672547160121,13837387964481948303509,13735186885814617552380,79590221747268086874261]

private theorem v5_4_9_1 : prune 5 [9,4] [38,65,79,80,99] hints5_4_9_1 = [] := by decide +kernel

private def hints5_4_9_2 : List ℕ := [74865198140618293067925,101349561505292242600085,128467630877133121994901,69250308283596362956949,0]

private theorem v5_4_9_2 : prune 5 [9,4] [105,119,124,125,135] hints5_4_9_2 = [135] := by decide +kernel

private def hints5_4_9_3 : List ℕ := [10705643330403661201557]

private theorem v5_4_9_3 : prune 5 [9,4] [145] hints5_4_9_3 = [] := by decide +kernel

private def g5_4_9 : Guide := .node (hints5_4_9_0 ++ hints5_4_9_1 ++ hints5_4_9_2 ++ hints5_4_9_3) []

private theorem p5_4_9 : sweep 5 (fun _ => false) 2 g5_4_9 [12,15,20,24,29,38,65,79,80,99,105,119,124,125,135,145] [9,4] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_4_9_0 (join_pruning (by decide) v5_4_9_1 (join_pruning (by decide) v5_4_9_2 v5_4_9_3)))
  exact (check_cons rfl rfl)

private def hints5_4_12_0 : List ℕ := [120580601813004165752416,120580601813004165751972,120568689791989770790652,120570680229123305357461,192511698753424476979349]

private theorem v5_4_12_0 : prune 5 [12,4] [15,20,24,29,38] hints5_4_12_0 = [] := by decide +kernel

private def hints5_4_12_1 : List ℕ := [120568875577049136611477,19088652683960427856021,120578728315559179630076,89850362950710267854997,68083204943732996948117]

private theorem v5_4_12_1 : prune 5 [12,4] [65,79,80,99,105] hints5_4_12_1 = [] := by decide +kernel

private def hints5_4_12_2 : List ℕ := [36502379089542244581525,36908207459163854717077,10086641575990166667413,186880236778422509355157,53510277125502451171477]

private theorem v5_4_12_2 : prune 5 [12,4] [119,124,125,135,145] hints5_4_12_2 = [] := by decide +kernel

private def g5_4_12 : Guide := .node (hints5_4_12_0 ++ hints5_4_12_1 ++ hints5_4_12_2) []

private theorem p5_4_12 : sweep 5 (fun _ => false) 2 g5_4_12 [15,20,24,29,38,65,79,80,99,105,119,124,125,135,145] [12,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_12_0 (join_pruning (by decide) v5_4_12_1 v5_4_12_2))
  exact rfl

private def hints5_4_15_0 : List ℕ := [103901421673294592738030,99172470450551754851642,104116184752828776711188,192511698753394478065248,525737682386986707760136234592]

private theorem v5_4_15_0 : prune 5 [15,4] [20,24,29,38,65] hints5_4_15_0 = [] := by decide +kernel

private def hints5_4_15_1 : List ℕ := [13837387964422020048480,13735186394882385086048,79590221747208158619232,74865198140558364812896,101349561505232314345056]

private theorem v5_4_15_1 : prune 5 [15,4] [79,80,99,105,119] hints5_4_15_1 = [] := by decide +kernel

private def hints5_4_15_2 : List ℕ := [128467630877073193739872,69250308283536434701920,26549230258239472576096,10705643330343732946528]

private theorem v5_4_15_2 : prune 5 [15,4] [124,125,135,145] hints5_4_15_2 = [] := by decide +kernel

private def g5_4_15 : Guide := .node (hints5_4_15_0 ++ hints5_4_15_1 ++ hints5_4_15_2) []

private theorem p5_4_15 : sweep 5 (fun _ => false) 2 g5_4_15 [20,24,29,38,65,79,80,99,105,119,124,125,135,145] [15,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_15_0 (join_pruning (by decide) v5_4_15_1 v5_4_15_2))
  exact rfl

private def hints5_4_20_29_0 : List ℕ := [76667411307510808315190,89845002453822350165302,36497018592654326891830,36902846962275937027382,76667411307471079867702]

private theorem v5_4_20_29_0 : prune 5 [29,20,4] [65,99,119,124,125] hints5_4_20_29_0 = [] := by decide +kernel

private def hints5_4_20_29_1 : List ℕ := [186874876281534591665462,53504916628614533481782]

private theorem v5_4_20_29_1 : prune 5 [29,20,4] [135,145] hints5_4_20_29_1 = [] := by decide +kernel

private def g5_4_20_29 : Guide := .node (hints5_4_20_29_0 ++ hints5_4_20_29_1) []

private theorem p5_4_20_29 : sweep 5 (fun _ => false) 1 g5_4_20_29 [65,99,119,124,125,135,145] [29,20,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_20_29_0 v5_4_20_29_1)
  exact rfl

private def hints5_4_20_65_0 : List ℕ := [24092402615764787571204,24092402615764787571369,36896429114535285457045,10074863231361597407381,26529358945110517448853]

private theorem v5_4_20_65_0 : prune 5 [65,20,4] [99,119,124,125,135] hints5_4_20_65_0 = [] := by decide +kernel

private def hints5_4_20_65_1 : List ℕ := [53498498780873881911445]

private theorem v5_4_20_65_1 : prune 5 [65,20,4] [145] hints5_4_20_65_1 = [] := by decide +kernel

private def g5_4_20_65 : Guide := .node (hints5_4_20_65_0 ++ hints5_4_20_65_1) []

private theorem p5_4_20_65 : sweep 5 (fun _ => false) 1 g5_4_20_65 [99,119,124,125,135,145] [65,20,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_20_65_0 v5_4_20_65_1)
  exact rfl

private def hints5_4_20_99_0 : List ℕ := [69480153784653093109909,36903203750482024956053,37382819096398473298069,90435656498244934271125,21407938728566001598613]

private theorem v5_4_20_99_0 : prune 5 [99,20,4] [119,124,125,135,145] hints5_4_20_99_0 = [] := by decide +kernel

private def g5_4_20_99 : Guide := .node (hints5_4_20_99_0) []

private theorem p5_4_20_99 : sweep 5 (fun _ => false) 1 g5_4_20_99 [119,124,125,135,145] [99,20,4] = true := by
  apply node_checked (good := []) v5_4_20_99_0
  exact rfl

private def hints5_4_20_119_0 : List ℕ := [101350915924878237728917,10072679033919565063139,69493249006081913562383,53500011966168279723851]

private theorem v5_4_20_119_0 : prune 5 [119,20,4] [124,125,135,145] hints5_4_20_119_0 = [] := by decide +kernel

private def g5_4_20_119 : Guide := .node (hints5_4_20_119_0) []

private theorem p5_4_20_119 : sweep 5 (fun _ => false) 1 g5_4_20_119 [124,125,135,145] [119,20,4] = true := by
  apply node_checked (good := []) v5_4_20_119_0
  exact rfl

private def hints5_4_20_124_0 : List ℕ := [69253580944712137875728,26530924362146179809429,128465738366864282976405]

private theorem v5_4_20_124_0 : prune 5 [124,20,4] [125,135,145] hints5_4_20_124_0 = [] := by decide +kernel

private def g5_4_20_124 : Guide := .node (hints5_4_20_124_0) []

private theorem p5_4_20_124 : sweep 5 (fun _ => false) 1 g5_4_20_124 [125,135,145] [124,20,4] = true := by
  apply node_checked (good := []) v5_4_20_124_0
  exact rfl

private def hints5_4_20_125_0 : List ℕ := [10094733088737157358433,21406676532098268233877]

private theorem v5_4_20_125_0 : prune 5 [125,20,4] [135,145] hints5_4_20_125_0 = [] := by decide +kernel

private def g5_4_20_125 : Guide := .node (hints5_4_20_125_0) []

private theorem p5_4_20_125 : sweep 5 (fun _ => false) 1 g5_4_20_125 [135,145] [125,20,4] = true := by
  apply node_checked (good := []) v5_4_20_125_0
  exact rfl

private def hints5_4_20_135_0 : List ℕ := [53518368638249441862502]

private theorem v5_4_20_135_0 : prune 5 [135,20,4] [145] hints5_4_20_135_0 = [] := by decide +kernel

private def g5_4_20_135 : Guide := .node (hints5_4_20_135_0) []

private theorem p5_4_20_135 : sweep 5 (fun _ => false) 1 g5_4_20_135 [145] [135,20,4] = true := by
  apply node_checked (good := []) v5_4_20_135_0
  exact rfl

private def hints5_4_20_0 : List ℕ := [103900169267398209995068,0,191228307640487749960588,0,19188889629710110490773]

private theorem v5_4_20_0 : prune 5 [20,4] [24,29,38,65,79] hints5_4_20_0 = [29,65] := by decide +kernel

private def hints5_4_20_1 : List ℕ := [13735186322324706211324,0,74871826905388101763221,0,0]

private theorem v5_4_20_1 : prune 5 [20,4] [80,99,105,119,124] hints5_4_20_1 = [99,119,124] := by decide +kernel

private def hints5_4_20_2 : List ℕ := [0,0,0]

private theorem v5_4_20_2 : prune 5 [20,4] [125,135,145] hints5_4_20_2 = [125,135,145] := by decide +kernel

private def g5_4_20 : Guide := .node (hints5_4_20_0 ++ hints5_4_20_1 ++ hints5_4_20_2) [(29,g5_4_20_29), (65,g5_4_20_65), (99,g5_4_20_99), (119,g5_4_20_119), (124,g5_4_20_124), (125,g5_4_20_125), (135,g5_4_20_135)]

private theorem p5_4_20 : sweep 5 (fun _ => false) 2 g5_4_20 [24,29,38,65,79,80,99,105,119,124,125,135,145] [20,4] = true := by
  apply node_checked (good := [29,65,99,119,124,125,135,145]) (join_pruning (by decide) v5_4_20_0 (join_pruning (by decide) v5_4_20_1 v5_4_20_2))
  exact (check_cons p5_4_20_29 (check_cons p5_4_20_65 (check_cons p5_4_20_99 (check_cons p5_4_20_119 (check_cons p5_4_20_124 (check_cons p5_4_20_125 (check_cons p5_4_20_135 (check_cons rfl rfl))))))))

private def hints5_4_24_0 : List ℕ := [66411039546808646074517,192522327167692177768597,24092402862046602166421,99173970394969849299093,13727151901139233060348]

private theorem v5_4_24_0 : prune 5 [24,4] [29,38,65,79,80] hints5_4_24_0 = [] := by decide +kernel

private def hints5_4_24_1 : List ℕ := [89847749653424813473941,68080591646447542567061,36499765792256790200469,36905594161878400336021,10084028278704712286357]

private theorem v5_4_24_1 : prune 5 [24,4] [99,105,119,124,125] hints5_4_24_1 = [] := by decide +kernel

private def hints5_4_24_2 : List ℕ := [186877623481137054974101,53507663828216996790421]

private theorem v5_4_24_2 : prune 5 [24,4] [135,145] hints5_4_24_2 = [] := by decide +kernel

private def g5_4_24 : Guide := .node (hints5_4_24_0 ++ hints5_4_24_1 ++ hints5_4_24_2) []

private theorem p5_4_24 : sweep 5 (fun _ => false) 2 g5_4_24 [29,38,65,79,80,99,105,119,124,125,135,145] [24,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_24_0 (join_pruning (by decide) v5_4_24_1 v5_4_24_2))
  exact rfl

private def hints5_4_29_0 : List ℕ := [192511698670971305427093,7824180688075038569709,19188888089764955521173,88547132754628036441596,79590220536136300069013]

private theorem v5_4_29_0 : prune 5 [29,4] [38,65,79,80,99] hints5_4_29_0 = [] := by decide +kernel

private def hints5_4_29_1 : List ℕ := [68071246832810434147861,101349560294160455794837,128467629666001335189653,10074683465067603866269,26549228966883803627669]

private theorem v5_4_29_1 : prune 5 [29,4] [105,119,124,125,135] hints5_4_29_1 = [] := by decide +kernel

private def hints5_4_29_2 : List ℕ := [10705642119271874396309]

private theorem v5_4_29_2 : prune 5 [29,4] [145] hints5_4_29_2 = [] := by decide +kernel

private def g5_4_29 : Guide := .node (hints5_4_29_0 ++ hints5_4_29_1 ++ hints5_4_29_2) []

private theorem p5_4_29 : sweep 5 (fun _ => false) 2 g5_4_29 [38,65,79,80,99,105,119,124,125,135,145] [29,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_29_0 (join_pruning (by decide) v5_4_29_1 v5_4_29_2))
  exact rfl

private def hints5_4_38_0 : List ℕ := [24092402703756790431893,19188887933075421757589,13725855191001503806972,79590220379446766305429,122384009506672777461909]

private theorem v5_4_38_0 : prune 5 [38,4] [65,79,80,99,105] hints5_4_38_0 = [] := by decide +kernel

private def hints5_4_38_1 : List ℕ := [192514675393635463561365,192514724933231364636821,69250306915775042388117,192513459421736073527445,192516751553063681360021]

private theorem v5_4_38_1 : prune 5 [38,4] [119,124,125,135,145] hints5_4_38_1 = [] := by decide +kernel

private def g5_4_38 : Guide := .node (hints5_4_38_0 ++ hints5_4_38_1) []

private theorem p5_4_38 : sweep 5 (fun _ => false) 2 g5_4_38 [65,79,80,99,105,119,124,125,135,145] [38,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_38_0 v5_4_38_1)
  exact rfl

private def hints5_4_65_0 : List ℕ := [19074889683469184706649,13727319760830666552828,79580210245236514007556,74865196709163072585877,25789504526299461495465]

private theorem v5_4_65_0 : prune 5 [65,4] [79,80,99,105,119] hints5_4_65_0 = [] := by decide +kernel

private def hints5_4_65_1 : List ℕ := [128467629445677901512853,69250306852141142474901,0,10705641898948440719509]

private theorem v5_4_65_1 : prune 5 [65,4] [124,125,135,145] hints5_4_65_1 = [135] := by decide +kernel

private def g5_4_65 : Guide := .node (hints5_4_65_0 ++ hints5_4_65_1) []

private theorem p5_4_65 : sweep 5 (fun _ => false) 2 g5_4_65 [79,80,99,105,119,124,125,135,145] [65,4] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_4_65_0 v5_4_65_1)
  exact (check_cons rfl rfl)

private def hints5_4_79_0 : List ℕ := [35022729055943207649506,91017924393955928408213,74858576585386361192597,36489348912070493831317,36895177281692103966869]

private theorem v5_4_79_0 : prune 5 [79,4] [80,99,105,119,124] hints5_4_79_0 = [] := by decide +kernel

private def hints5_4_79_1 : List ℕ := [10073611398518415917205,186867206600950758604949,53497246948030700421269]

private theorem v5_4_79_1 : prune 5 [79,4] [125,135,145] hints5_4_79_1 = [] := by decide +kernel

private def g5_4_79 : Guide := .node (hints5_4_79_0 ++ hints5_4_79_1) []

private theorem p5_4_79 : sweep 5 (fun _ => false) 2 g5_4_79 [80,99,105,119,124,125,135,145] [79,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_79_0 v5_4_79_1)
  exact rfl

private def hints5_4_80_0 : List ℕ := [13735186394882362673958,68070162290483714504188,36489336436292962137596,15496941680411492398588,10073598922740884223484]

private theorem v5_4_80_0 : prune 5 [80,4] [99,105,119,124,125] hints5_4_80_0 = [] := by decide +kernel

private def hints5_4_80_1 : List ℕ := [186867194125173226911228,21399899783998548915708]

private theorem v5_4_80_1 : prune 5 [80,4] [135,145] hints5_4_80_1 = [] := by decide +kernel

private def g5_4_80 : Guide := .node (hints5_4_80_0 ++ hints5_4_80_1) []

private theorem p5_4_80 : sweep 5 (fun _ => false) 2 g5_4_80 [99,105,119,124,125,135,145] [80,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_80_0 v5_4_80_1)
  exact rfl

private def hints5_4_99_0 : List ℕ := [79590221747208158618581,69480153784830797381781,36903203750659729227925,37382819096576177569941,90435656498422638542997]

private theorem v5_4_99_0 : prune 5 [99,4] [105,119,124,125,135] hints5_4_99_0 = [] := by decide +kernel

private def hints5_4_99_1 : List ℕ := [21407938728743705870485]

private theorem v5_4_99_1 : prune 5 [99,4] [145] hints5_4_99_1 = [] := by decide +kernel

private def g5_4_99 : Guide := .node (hints5_4_99_0 ++ hints5_4_99_1) []

private theorem p5_4_99 : sweep 5 (fun _ => false) 2 g5_4_99 [105,119,124,125,135,145] [99,4] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_4_99_0 v5_4_99_1)
  exact rfl

private def hints5_4_105_0 : List ℕ := [36495970467242497451125,128467630343429145591957,69250307749892386554005,26549229724595424428181,10705642796699684798613]

private theorem v5_4_105_0 : prune 5 [105,4] [119,124,125,135,145] hints5_4_105_0 = [] := by decide +kernel

private def g5_4_105 : Guide := .node (hints5_4_105_0) []

private theorem p5_4_105 : sweep 5 (fun _ => false) 2 g5_4_105 [119,124,125,135,145] [105,4] = true := by
  apply node_checked (good := []) v5_4_105_0
  exact rfl

private def hints5_4_119_0 : List ℕ := [101350915925055942000789,10084604565732842136547,69493250461835308737807,53500013421921674899275]

private theorem v5_4_119_0 : prune 5 [119,4] [124,125,135,145] hints5_4_119_0 = [] := by decide +kernel

private def g5_4_119 : Guide := .node (hints5_4_119_0) []

private theorem p5_4_119 : sweep 5 (fun _ => false) 2 g5_4_119 [124,125,135,145] [119,4] = true := by
  apply node_checked (good := []) v5_4_119_0
  exact rfl

private def hints5_4_124_0 : List ℕ := [69253582400465533051152,26530924362323884081301,128465738367041987248277]

private theorem v5_4_124_0 : prune 5 [124,4] [125,135,145] hints5_4_124_0 = [] := by decide +kernel

private def g5_4_124 : Guide := .node (hints5_4_124_0) []

private theorem p5_4_124 : sweep 5 (fun _ => false) 2 g5_4_124 [125,135,145] [124,4] = true := by
  apply node_checked (good := []) v5_4_124_0
  exact rfl

private def hints5_4_125_0 : List ℕ := [10094734544490552533857,21406676532275972505749]

private theorem v5_4_125_0 : prune 5 [125,4] [135,145] hints5_4_125_0 = [] := by decide +kernel

private def g5_4_125 : Guide := .node (hints5_4_125_0) []

private theorem p5_4_125 : sweep 5 (fun _ => false) 2 g5_4_125 [135,145] [125,4] = true := by
  apply node_checked (good := []) v5_4_125_0
  exact rfl

private def hints5_4_135_0 : List ℕ := [53518370094002837037926]

private theorem v5_4_135_0 : prune 5 [135,4] [145] hints5_4_135_0 = [] := by decide +kernel

private def g5_4_135 : Guide := .node (hints5_4_135_0) []

private theorem p5_4_135 : sweep 5 (fun _ => false) 2 g5_4_135 [145] [135,4] = true := by
  apply node_checked (good := []) v5_4_135_0
  exact rfl

private def hints5_4_0 : List ℕ := [0,0,0,191603940097547454202304,0]

private theorem v5_4_0 : prune 5 [4] [5,9,12,13,15] hints5_4_0 = [5,9,12,15] := by decide +kernel

private def hints5_4_1 : List ℕ := [87966758616170916651900,104413985200683202290704,224595409887850431611029,0,0]

private theorem v5_4_1 : prune 5 [4] [16,18,19,20,24] hints5_4_1 = [20,24] := by decide +kernel

private def hints5_4_2 : List ℕ := [0,214060152712825069022988,103895489960886189523093,0,198022092564090979713173]

private theorem v5_4_2 : prune 5 [4] [29,30,31,38,39] hints5_4_2 = [29,38] := by decide +kernel

private def hints5_4_3 : List ℕ := [103897539500577001747668,103902110814177724642664,202297787685228488523925,99329953057355290815528,235070486280250727956629]

private theorem v5_4_3 : prune 5 [4] [40,41,44,46,50] hints5_4_3 = [] := by decide +kernel

private def hints5_4_4 : List ℕ := [103894946151220043230692,171279014534671258452117,67642459376889882837141,149589635230770397544597,127882314695671904829589]

private theorem v5_4_4 : prune 5 [4] [52,54,57,58,62] hints5_4_4 = [] := by decide +kernel

private def hints5_4_5 : List ℕ := [56936799098694053232789,0,128170253296453129776316,40586467063211015635093,192475626049129396142229]

private theorem v5_4_5 : prune 5 [4] [63,65,70,71,72] hints5_4_5 = [65] := by decide +kernel

private def hints5_4_6 : List ℕ := [106479542860328145879189,46525665556033708589205,0,0,143235374704526000226453]

private theorem v5_4_6 : prune 5 [4] [74,77,79,80,86] hints5_4_6 = [79,80] := by decide +kernel

private def hints5_4_7 : List ℕ := [224130972344098044084373,57596369768903157842069,106448649593331874183540,84938454367114061250709,0]

private theorem v5_4_7 : prune 5 [4] [89,91,92,97,99] hints5_4_7 = [99] := by decide +kernel

private def hints5_4_8 : List ℕ := [85051777808470108373141,208471683002733873692821,31104341363975086506133,0,20403914594001703239829]

private theorem v5_4_8 : prune 5 [4] [100,102,103,105,109] hints5_4_8 = [105] := by decide +kernel

private def hints5_4_9 : List ℕ := [149504087445602331623573,58551799994946356084885,0,48122142346574171570325,258768457835160849096352042]

private theorem v5_4_9 : prune 5 [4] [110,117,119,120,121] hints5_4_9 = [119] := by decide +kernel

private def hints5_4_10 : List ℕ := [26199500194143015370901,47633336032328050638997,0,0,64011437428040198881429]

private theorem v5_4_10 : prune 5 [4] [122,123,124,125,129] hints5_4_10 = [124,125] := by decide +kernel

private def hints5_4_11 : List ℕ := [26714790271794295439509,21079843774019603366037,48037899773362206769301,0,16013055345767137771669]

private theorem v5_4_11 : prune 5 [4] [132,133,134,135,138] hints5_4_11 = [135] := by decide +kernel

private def hints5_4_12 : List ℕ := [10592333924082420908181,0,21442308026265797755029]

private theorem v5_4_12 : prune 5 [4] [141,145,146] hints5_4_12 = [145] := by decide +kernel

private def g5_4 : Guide := .node (hints5_4_0 ++ hints5_4_1 ++ hints5_4_2 ++ hints5_4_3 ++ hints5_4_4 ++ hints5_4_5 ++ hints5_4_6 ++ hints5_4_7 ++ hints5_4_8 ++ hints5_4_9 ++ hints5_4_10 ++ hints5_4_11 ++ hints5_4_12) [(5,g5_4_5), (9,g5_4_9), (12,g5_4_12), (15,g5_4_15), (20,g5_4_20), (24,g5_4_24), (29,g5_4_29), (38,g5_4_38), (65,g5_4_65), (79,g5_4_79), (80,g5_4_80), (99,g5_4_99), (105,g5_4_105), (119,g5_4_119), (124,g5_4_124), (125,g5_4_125), (135,g5_4_135)]

private theorem p5_4 : sweep 5 (fun _ => false) 3 g5_4 [5,9,12,13,15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [4] = true := by
  apply node_checked (good := [5,9,12,15,20,24,29,38,65,79,80,99,105,119,124,125,135,145]) (join_pruning (by decide) v5_4_0 (join_pruning (by decide) v5_4_1 (join_pruning (by decide) v5_4_2 (join_pruning (by decide) v5_4_3 (join_pruning (by decide) v5_4_4 (join_pruning (by decide) v5_4_5 (join_pruning (by decide) v5_4_6 (join_pruning (by decide) v5_4_7 (join_pruning (by decide) v5_4_8 (join_pruning (by decide) v5_4_9 (join_pruning (by decide) v5_4_10 (join_pruning (by decide) v5_4_11 v5_4_12))))))))))))
  exact (check_cons p5_4_5 (check_cons p5_4_9 (check_cons p5_4_12 (check_cons p5_4_15 (check_cons p5_4_20 (check_cons p5_4_24 (check_cons p5_4_29 (check_cons p5_4_38 (check_cons p5_4_65 (check_cons p5_4_79 (check_cons p5_4_80 (check_cons p5_4_99 (check_cons p5_4_105 (check_cons p5_4_119 (check_cons p5_4_124 (check_cons p5_4_125 (check_cons p5_4_135 (check_cons rfl rfl))))))))))))))))))

private def hints5_5_9_0 : List ℕ := [180535893083204411368017,180527237575437726998829,174921386438411561713963,174918242925890338890027,24092403174876280987947]

private theorem v5_5_9_0 : prune 5 [9,5] [13,15,20,57,65] hints5_5_9_0 = [] := by decide +kernel

private def hints5_5_9_1 : List ℕ := [122397737312344893538603,15037688395448140153131,25810586934494518296875,20534818129413586534699,36915526866867668369707]

private theorem v5_5_9_1 : prune 5 [9,5] [105,117,119,121,124] hints5_5_9_1 = [] := by decide +kernel

private def hints5_5_9_2 : List ℕ := [10093960983693980320043,26548456875563784061227,53517596533206264824107,58904045802729453895979]

private theorem v5_5_9_2 : prune 5 [9,5] [125,135,145,146] hints5_5_9_2 = [] := by decide +kernel

private def g5_5_9 : Guide := .node (hints5_5_9_0 ++ hints5_5_9_1 ++ hints5_5_9_2) []

private theorem p5_5_9 : sweep 5 (fun _ => false) 2 g5_5_9 [13,15,20,57,65,105,117,119,121,124,125,135,145,146] [9,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_9_0 (join_pruning (by decide) v5_5_9_1 v5_5_9_2))
  exact rfl

private def hints5_5_13_0 : List ℕ := [0,1077531803476400630616539433,67641819865594419724585,191590824916692913078569,191596195050779982676265]

private theorem v5_5_13_0 : prune 5 [13,5] [15,20,57,65,105] hints5_5_13_0 = [15] := by decide +kernel

private def hints5_5_13_1 : List ℕ := [191589718874515823903017,191592339969498953531689,31419747566238672863529,15518654174701039370537,10095311417030431195433]

private theorem v5_5_13_1 : prune 5 [13,5] [117,119,121,124,125] hints5_5_13_1 = [] := by decide +kernel

private def hints5_5_13_2 : List ℕ := [191610696641580115673385,21421612278288095887657,85653175142944754614569]

private theorem v5_5_13_2 : prune 5 [13,5] [135,145,146] hints5_5_13_2 = [] := by decide +kernel

private def g5_5_13 : Guide := .node (hints5_5_13_0 ++ hints5_5_13_1 ++ hints5_5_13_2) []

private theorem p5_5_13 : sweep 5 (fun _ => false) 2 g5_5_13 [15,20,57,65,105,117,119,121,124,125,135,145,146] [13,5] = true := by
  apply node_checked (good := [15]) (join_pruning (by decide) v5_5_13_0 (join_pruning (by decide) v5_5_13_1 v5_5_13_2))
  exact (check_cons rfl rfl)

private def hints5_5_15_0 : List ℕ := [174921385879328554033897,137694753767563798588467,197364968871480654925340969,74871826905487088533801,58551799994867638583593]

private theorem v5_5_15_0 : prune 5 [15,5] [20,57,65,105,117] hints5_5_15_0 = [] := by decide +kernel

private def hints5_5_15_1 : List ℕ := [830255602568466820987298089,31398864075769052119337,128467632665518989615257,567298520176334174950727977,217491288993101461215977769]

private theorem v5_5_15_1 : prune 5 [15,5] [119,121,124,125,135] hints5_5_15_1 = [] := by decide +kernel

private def hints5_5_15_2 : List ℕ := [87700624879779562170556713,175682112484920236669346089]

private theorem v5_5_15_2 : prune 5 [15,5] [145,146] hints5_5_15_2 = [] := by decide +kernel

private def g5_5_15 : Guide := .node (hints5_5_15_0 ++ hints5_5_15_1 ++ hints5_5_15_2) []

private theorem p5_5_15 : sweep 5 (fun _ => false) 2 g5_5_15 [20,57,65,105,117,119,121,124,125,135,145,146] [15,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_15_0 (join_pruning (by decide) v5_5_15_1 v5_5_15_2))
  exact rfl

private def hints5_5_20_0 : List ℕ := [137694754006688922583337,24092403665789536157993,122384010468705523188009,15037002384236797739305,25809900923283175883049]

private theorem v5_5_20_0 : prune 5 [20,5] [57,65,105,117,119] hints5_5_20_0 = [] := by decide +kernel

private def hints5_5_20_1 : List ℕ := [20534132118202244120873,36914840855656325955881,10093274972482637906217,26549229852510825988393,53516910521994922410281]

private theorem v5_5_20_1 : prune 5 [20,5] [121,124,125,135,145] hints5_5_20_1 = [] := by decide +kernel

private def hints5_5_20_2 : List ℕ := [58903359791518111482153]

private theorem v5_5_20_2 : prune 5 [20,5] [146] hints5_5_20_2 = [] := by decide +kernel

private def g5_5_20 : Guide := .node (hints5_5_20_0 ++ hints5_5_20_1 ++ hints5_5_20_2) []

private theorem p5_5_20 : sweep 5 (fun _ => false) 2 g5_5_20 [57,65,105,117,119,121,124,125,135,145,146] [20,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_20_0 (join_pruning (by decide) v5_5_20_1 v5_5_20_2))
  exact rfl

private def hints5_5_57_0 : List ℕ := [137687452774500130300553,137707850090694412938753,15032458117603942449449,101363220382564644012329,20529587851569388831017]

private theorem v5_5_57_0 : prune 5 [57,5] [65,105,117,119,121] hints5_5_57_0 = [] := by decide +kernel

private def hints5_5_57_1 : List ℕ := [36910296589023470666025,10088730705849782616361,137709309506075745567017,53512366255362067120425,85646594431764106035497]

private theorem v5_5_57_1 : prune 5 [57,5] [124,125,135,145,146] hints5_5_57_1 = [] := by decide +kernel

private def g5_5_57 : Guide := .node (hints5_5_57_0 ++ hints5_5_57_1) []

private theorem p5_5_57 : sweep 5 (fun _ => false) 2 g5_5_57 [65,105,117,119,121,124,125,135,145,146] [57,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_57_0 v5_5_57_1)
  exact rfl

private def hints5_5_65_0 : List ℕ := [74871826905391055749417,58551799014007233823017,25791489182180791626409,20515720377099859865685,128467629687945465151785]

private theorem v5_5_65_0 : prune 5 [65,5] [105,117,119,121,124] hints5_5_65_0 = [] := by decide +kernel

private def hints5_5_65_1 : List ℕ := [69250307094408706113833,0,10705642141216004358441,21445569827390403100969]

private theorem v5_5_65_1 : prune 5 [65,5] [125,135,145,146] hints5_5_65_1 = [135] := by decide +kernel

private def g5_5_65 : Guide := .node (hints5_5_65_0 ++ hints5_5_65_1) []

private theorem p5_5_65 : sweep 5 (fun _ => false) 2 g5_5_65 [105,117,119,121,124,125,135,145,146] [65,5] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_5_65_0 v5_5_65_1)
  exact (check_cons rfl rfl)

private def hints5_5_105_0 : List ℕ := [122377535756459751843649,122380155259350044451957,122379533054060109742377,128467631152604542124329,74865342531277789053225]

private theorem v5_5_105_0 : prune 5 [105,5] [117,119,121,124,125] hints5_5_105_0 = [] := by decide +kernel

private def hints5_5_105_1 : List ℕ := [26688933155185016422697,74859501362561089519913,85644725444453136152523]

private theorem v5_5_105_1 : prune 5 [105,5] [135,145,146] hints5_5_105_1 = [] := by decide +kernel

private def g5_5_105 : Guide := .node (hints5_5_105_0 ++ hints5_5_105_1) []

private theorem p5_5_105 : sweep 5 (fun _ => false) 2 g5_5_105 [117,119,121,124,125,135,145,146] [105,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_105_0 v5_5_105_1)
  exact rfl

private def hints5_5_117_0 : List ℕ := [58571317500998506840473,58553820995303929004329,58554469513650270355753,37374333200102606749993,58551801439545586951584]

private theorem v5_5_117_0 : prune 5 [117,5] [119,121,124,125,135] hints5_5_117_0 = [] := by decide +kernel

private def hints5_5_117_1 : List ℕ := [10705642006280010187049,58557153659028183171369]

private theorem v5_5_117_1 : prune 5 [117,5] [145,146] hints5_5_117_1 = [] := by decide +kernel

private def g5_5_117 : Guide := .node (hints5_5_117_0 ++ hints5_5_117_1) []

private theorem p5_5_117 : sweep 5 (fun _ => false) 2 g5_5_117 [119,121,124,125,135,145,146] [117,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_117_0 v5_5_117_1)
  exact rfl

private def hints5_5_119_0 : List ℕ := [53278052350751694897449,36896638770358239862937,10093274075289811280867,218539871464122900325672215,53498708436319478296395]

private theorem v5_5_119_0 : prune 5 [119,5] [121,124,125,135,145] hints5_5_119_0 = [] := by decide +kernel

private def hints5_5_119_1 : List ℕ := [58885157705842667365803]

private theorem v5_5_119_1 : prune 5 [119,5] [146] hints5_5_119_1 = [] := by decide +kernel

private def g5_5_119 : Guide := .node (hints5_5_119_0 ++ hints5_5_119_1) []

private theorem p5_5_119 : sweep 5 (fun _ => false) 2 g5_5_119 [121,124,125,135,145,146] [119,5] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_5_119_0 v5_5_119_1)
  exact rfl

private def hints5_5_121_0 : List ℕ := [31417710224498049327663,37376936362600843165993,20535590387288686766197,21402055994768371466537,21438949482915790569769]

private theorem v5_5_121_0 : prune 5 [121,5] [124,125,135,145,146] hints5_5_121_0 = [] := by decide +kernel

private def g5_5_121 : Guide := .node (hints5_5_121_0) []

private theorem p5_5_121 : sweep 5 (fun _ => false) 2 g5_5_121 [124,125,135,145,146] [121,5] = true := by
  apply node_checked (good := []) v5_5_121_0
  exact rfl

private def hints5_5_124_0 : List ℕ := [37377609699385168699664,26530924362542194073753,10705642013426835767593,21442304908729762955561]

private theorem v5_5_124_0 : prune 5 [124,5] [125,135,145,146] hints5_5_124_0 = [] := by decide +kernel

private def g5_5_124 : Guide := .node (hints5_5_124_0) []

private theorem p5_5_124 : sweep 5 (fun _ => false) 2 g5_5_124 [125,135,145,146] [124,5] = true := by
  apply node_checked (good := []) v5_5_124_0
  exact rfl

private def hints5_5_125_0 : List ℕ := [37374335760576954049377,37375715731520930431273,16090123129098759291177]

private theorem v5_5_125_0 : prune 5 [125,5] [135,145,146] hints5_5_125_0 = [] := by decide +kernel

private def g5_5_125 : Guide := .node (hints5_5_125_0) []

private theorem p5_5_125 : sweep 5 (fun _ => false) 2 g5_5_125 [135,145,146] [125,5] = true := by
  apply node_checked (good := []) v5_5_125_0
  exact rfl

private def hints5_5_135_0 : List ℕ := [26680524934586829185894,21438355579532767379753]

private theorem v5_5_135_0 : prune 5 [135,5] [145,146] hints5_5_135_0 = [] := by decide +kernel

private def g5_5_135 : Guide := .node (hints5_5_135_0) []

private theorem p5_5_135 : sweep 5 (fun _ => false) 2 g5_5_135 [145,146] [135,5] = true := by
  apply node_checked (good := []) v5_5_135_0
  exact rfl

private def hints5_5_145_0 : List ℕ := [21442306965078028919076]

private theorem v5_5_145_0 : prune 5 [145,5] [146] hints5_5_145_0 = [] := by decide +kernel

private def g5_5_145 : Guide := .node (hints5_5_145_0) []

private theorem p5_5_145 : sweep 5 (fun _ => false) 2 g5_5_145 [146] [145,5] = true := by
  apply node_checked (good := []) v5_5_145_0
  exact rfl

private def hints5_5_0 : List ℕ := [0,174926745885294262075689,0,0,174922764705423026536745]

private theorem v5_5_0 : prune 5 [5] [9,12,13,15,16] hints5_5_0 = [9,13,15] := by decide +kernel

private def hints5_5_1 : List ℕ := [164483916004599134667049,202751069190459286339881,0,174924052256579974054185,174924736721839246000425]

private theorem v5_5_1 : prune 5 [5] [18,19,20,24,29] hints5_5_1 = [20] := by decide +kernel

private def hints5_5_2 : List ℕ := [143094299106222095712553,136730694412089192595753,192531572899437358858537,17605552973321101224409,207584116551777384374569]

private theorem v5_5_2 : prune 5 [5] [30,31,38,39,40] hints5_5_2 = [] := by decide +kernel

private def hints5_5_3 : List ℕ := [191350982737251515482409,224003076298855691559065,174924151825162965598505,180836338127604268122409,165746900675984497295657]

private theorem v5_5_3 : prune 5 [5] [41,44,46,50,52] hints5_5_3 = [] := by decide +kernel

private def hints5_5_4 : List ℕ := [159290541693806132576553,0,137744743096285882990889,174925458198812425699625,208418264837629222043945]

private theorem v5_5_4 : prune 5 [5] [54,57,58,62,63] hints5_5_4 = [57] := by decide +kernel

private def hints5_5_5 : List ℕ := [0,128189329667734946431273,62281162152048336552233,197920165982470208471337,106495958961832102183209]

private theorem v5_5_5 : prune 5 [5] [65,70,71,72,74] hints5_5_5 = [65] := by decide +kernel

private def hints5_5_6 : List ℕ := [192663474508356233183529,19188889629600589886825,174913703965579560861993,137848927196824234082601,174915059155281912344629]

private theorem v5_5_6 : prune 5 [5] [77,79,80,86,89] hints5_5_6 = [] := by decide +kernel

private def hints5_5_7 : List ℕ := [191890062661758446190889,106448650651841129333033,117479168600245817295145,208347243171845487706409,85051778606197605122345]

private theorem v5_5_7 : prune 5 [5] [91,92,97,99,100] hints5_5_7 = [] := by decide +kernel

private def hints5_5_8 : List ℕ := [208471683400837681889577,31104343116511863882025,0,20403914594170352672921,149504087445731517382953]

private theorem v5_5_8 : prune 5 [5] [102,103,105,109,110] hints5_5_8 = [105] := by decide +kernel

private def hints5_5_9 : List ℕ := [0,0,149867221933877724954921,0,53314290535545776873769]

private theorem v5_5_9 : prune 5 [5] [117,119,120,121,122] hints5_5_9 = [117,119,121] := by decide +kernel

private def hints5_5_10 : List ℕ := [47633336032457236398377,0,0,64011437428169384640809,26714790271923481198889]

private theorem v5_5_10 : prune 5 [5] [123,124,125,129,132] hints5_5_10 = [124,125] := by decide +kernel

private def hints5_5_11 : List ℕ := [42872806450417924292905,48037899773491392528681,0,16013055345896323531049,10592333924082422104361]

private theorem v5_5_11 : prune 5 [5] [133,134,135,138,141] hints5_5_11 = [135] := by decide +kernel

private def hints5_5_12 : List ℕ := [0,0]

private theorem v5_5_12 : prune 5 [5] [145,146] hints5_5_12 = [145,146] := by decide +kernel

private def g5_5 : Guide := .node (hints5_5_0 ++ hints5_5_1 ++ hints5_5_2 ++ hints5_5_3 ++ hints5_5_4 ++ hints5_5_5 ++ hints5_5_6 ++ hints5_5_7 ++ hints5_5_8 ++ hints5_5_9 ++ hints5_5_10 ++ hints5_5_11 ++ hints5_5_12) [(9,g5_5_9), (13,g5_5_13), (15,g5_5_15), (20,g5_5_20), (57,g5_5_57), (65,g5_5_65), (105,g5_5_105), (117,g5_5_117), (119,g5_5_119), (121,g5_5_121), (124,g5_5_124), (125,g5_5_125), (135,g5_5_135), (145,g5_5_145)]

private theorem p5_5 : sweep 5 (fun _ => false) 3 g5_5 [9,12,13,15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [5] = true := by
  apply node_checked (good := [9,13,15,20,57,65,105,117,119,121,124,125,135,145,146]) (join_pruning (by decide) v5_5_0 (join_pruning (by decide) v5_5_1 (join_pruning (by decide) v5_5_2 (join_pruning (by decide) v5_5_3 (join_pruning (by decide) v5_5_4 (join_pruning (by decide) v5_5_5 (join_pruning (by decide) v5_5_6 (join_pruning (by decide) v5_5_7 (join_pruning (by decide) v5_5_8 (join_pruning (by decide) v5_5_9 (join_pruning (by decide) v5_5_10 (join_pruning (by decide) v5_5_11 v5_5_12))))))))))))
  exact (check_cons p5_5_9 (check_cons p5_5_13 (check_cons p5_5_15 (check_cons p5_5_20 (check_cons p5_5_57 (check_cons p5_5_65 (check_cons p5_5_105 (check_cons p5_5_117 (check_cons p5_5_119 (check_cons p5_5_121 (check_cons p5_5_124 (check_cons p5_5_125 (check_cons p5_5_135 (check_cons p5_5_145 (check_cons rfl rfl)))))))))))))))

private def hints5_9_15_0 : List ℕ := [180529196238854376244091,60617478626430575395707,60621337876669416235899,40436259208417313506171,13737146199111829242747]

private theorem v5_9_15_0 : prune 5 [15,9] [20,38,57,74,80] hints5_9_15_0 = [] := by decide +kernel

private def hints5_9_15_1 : List ℕ := [106459750321609164145531,180526832498871305978747,36509696794102544417659,36915525163724154553211,10093959280550466503547]

private theorem v5_9_15_1 : prune 5 [15,9] [92,103,119,124,125] hints5_9_15_1 = [] := by decide +kernel

private def hints5_9_15_2 : List ℕ := [21125112236628778369915,180542649140762631160699,53517594830062751007611]

private theorem v5_9_15_2 : prune 5 [15,9] [134,135,145] hints5_9_15_2 = [] := by decide +kernel

private def g5_9_15 : Guide := .node (hints5_9_15_0 ++ hints5_9_15_1 ++ hints5_9_15_2) []

private theorem p5_9_15 : sweep 5 (fun _ => false) 2 g5_9_15 [20,38,57,74,80,92,103,119,124,125,134,135,145] [15,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_15_0 (join_pruning (by decide) v5_9_15_1 v5_9_15_2))
  exact rfl

private def hints5_9_20_0 : List ℕ := [191224285926000979428236,137692713385125779557865,106479542860218690240666,180521514163876532650138,106459750069752751674596]

private theorem v5_9_20_0 : prune 5 [20,9] [38,57,74,80,92] hints5_9_20_0 = [] := by decide +kernel

private def hints5_9_20_1 : List ℕ := [25663011229283304931482,101349562647134531289242,128467632018975410684058,69250309425438651646106,48037900316961251066010]

private theorem v5_9_20_1 : prune 5 [20,9] [103,119,124,125,134] hints5_9_20_1 = [] := by decide +kernel

private def hints5_9_20_2 : List ℕ := [26548456875563781783706,10705644472245949890714]

private theorem v5_9_20_2 : prune 5 [20,9] [135,145] hints5_9_20_2 = [] := by decide +kernel

private def g5_9_20 : Guide := .node (hints5_9_20_0 ++ hints5_9_20_1 ++ hints5_9_20_2) []

private theorem p5_9_20 : sweep 5 (fun _ => false) 2 g5_9_20 [38,57,74,80,92,103,119,124,125,134,135,145] [20,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_20_0 (join_pruning (by decide) v5_9_20_1 v5_9_20_2))
  exact rfl

private def hints5_9_38_0 : List ℕ := [191225164215958415560169,40436258485460106748058,191220624587505714602138,144424454946238152056986,180526831775914099220634]

private theorem v5_9_38_0 : prune 5 [38,9] [57,74,80,92,103] hints5_9_38_0 = [] := by decide +kernel

private def hints5_9_38_1 : List ℕ := [36511002115037275103386,36916830484658885238938,10095264601485197189274,21126417557563509055642,26549760315234117230746]

private theorem v5_9_38_1 : prune 5 [38,9] [119,124,125,134,135] hints5_9_38_1 = [] := by decide +kernel

private def hints5_9_38_2 : List ℕ := [53518900150997481693338]

private theorem v5_9_38_2 : prune 5 [38,9] [145] hints5_9_38_2 = [] := by decide +kernel

private def g5_9_38 : Guide := .node (hints5_9_38_0 ++ hints5_9_38_1 ++ hints5_9_38_2) []

private theorem p5_9_38 : sweep 5 (fun _ => false) 2 g5_9_38 [57,74,80,92,103,119,124,125,134,135,145] [38,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_38_0 (join_pruning (by decide) v5_9_38_1 v5_9_38_2))
  exact rfl

private def hints5_9_57_0 : List ℕ := [106491414986003427053033,88557139910220446510423,137692713385124881386985,137693492615131948076521,101363220133512171703785]

private theorem v5_9_57_0 : prune 5 [57,9] [74,80,92,103,119] hints5_9_57_0 = [] := by decide +kernel

private def hints5_9_57_1 : List ℕ := [36910296339970998357481,10088730456797310307817,21119883412875622174185,26543226170546230349289,53512366006309594811881]

private theorem v5_9_57_1 : prune 5 [57,9] [124,125,134,135,145] hints5_9_57_1 = [] := by decide +kernel

private def g5_9_57 : Guide := .node (hints5_9_57_0 ++ hints5_9_57_1) []

private theorem p5_9_57 : sweep 5 (fun _ => false) 2 g5_9_57 [74,80,92,103,119,124,125,134,135,145] [57,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_57_0 v5_9_57_1)
  exact rfl

private def hints5_9_74_0 : List ℕ := [40446073207314283970930,106479542860218690127230,25648013991221069619354,106479061456030214135962,128467629931487900737690]

private theorem v5_9_74_0 : prune 5 [74,9] [80,92,103,119,124] hints5_9_74_0 = [] := by decide +kernel

private def hints5_9_74_1 : List ℕ := [106475836878697016860826,106492189448943999131802,26834563874245492088986,53508555804829503725722]

private theorem v5_9_74_1 : prune 5 [74,9] [125,134,135,145] hints5_9_74_1 = [] := by decide +kernel

private def g5_9_74 : Guide := .node (hints5_9_74_0 ++ hints5_9_74_1) []

private theorem p5_9_74 : sweep 5 (fun _ => false) 2 g5_9_74 [80,92,103,119,124,125,134,135,145] [74,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_74_0 v5_9_74_1)
  exact rfl

private def hints5_9_80_0 : List ℕ := [106439389963969711317146,57297263751607465812122,36489336436463091589274,36895164806084701724826,10073598922911013675162]

private theorem v5_9_80_0 : prune 5 [80,9] [92,103,119,124,125] hints5_9_80_0 = [] := by decide +kernel

private def hints5_9_80_1 : List ℕ := [21104751878989325541530,186867194125343356362906,53497234472423298179226]

private theorem v5_9_80_1 : prune 5 [80,9] [134,135,145] hints5_9_80_1 = [] := by decide +kernel

private def g5_9_80 : Guide := .node (hints5_9_80_0 ++ hints5_9_80_1) []

private theorem p5_9_80 : sweep 5 (fun _ => false) 2 g5_9_80 [92,103,119,124,125,134,135,145] [80,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_80_0 v5_9_80_1)
  exact rfl

private def hints5_9_92_0 : List ℕ := [144404245300798819672218,144414106037960207245466,144414106145394328179356,69262070288042331218074,48037899213300424777882]

private theorem v5_9_92_0 : prune 5 [92,9] [103,119,124,125,134] hints5_9_92_0 = [] := by decide +kernel

private def hints5_9_92_1 : List ℕ := [26539413553214412562586,10705643368585123602586]

private theorem v5_9_92_1 : prune 5 [92,9] [135,145] hints5_9_92_1 = [] := by decide +kernel

private def g5_9_92 : Guide := .node (hints5_9_92_0 ++ hints5_9_92_1) []

private theorem p5_9_92 : sweep 5 (fun _ => false) 2 g5_9_92 [103,119,124,125,134,135,145] [92,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_92_0 v5_9_92_1)
  exact rfl

private def hints5_9_103_0 : List ℕ := [36509696744624521168135,25663011229283304819809,25663011229283304819977,21106207912124176670874,25663013160050427699354]

private theorem v5_9_103_0 : prune 5 [103,9] [119,124,125,134,135] hints5_9_103_0 = [] := by decide +kernel

private def hints5_9_103_1 : List ℕ := [53498690505558149308570]

private theorem v5_9_103_1 : prune 5 [103,9] [145] hints5_9_103_1 = [] := by decide +kernel

private def g5_9_103 : Guide := .node (hints5_9_103_0 ++ hints5_9_103_1) []

private theorem p5_9_103 : sweep 5 (fun _ => false) 2 g5_9_103 [119,124,125,134,135,145] [103,9] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_9_103_0 v5_9_103_1)
  exact rfl

private def hints5_9_119_0 : List ℕ := [101350915925195334361242,10093959028693121491939,48037898170963401646234,69492477079159617832207,53500014563823891730251]

private theorem v5_9_119_0 : prune 5 [119,9] [124,125,134,135,145] hints5_9_119_0 = [] := by decide +kernel

private def g5_9_119 : Guide := .node (hints5_9_119_0) []

private theorem p5_9_119 : sweep 5 (fun _ => false) 2 g5_9_119 [124,125,134,135,145] [119,9] = true := by
  apply node_checked (good := []) v5_9_119_0
  exact rfl

private def hints5_9_124_0 : List ℕ := [69253583542367749882128,128465702338384360644762,26530924267916819177626,128465738367181379608730]

private theorem v5_9_124_0 : prune 5 [124,9] [125,134,135,145] hints5_9_124_0 = [] := by decide +kernel

private def g5_9_124 : Guide := .node (hints5_9_124_0) []

private theorem p5_9_124 : sweep 5 (fun _ => false) 2 g5_9_124 [125,134,135,145] [124,9] = true := by
  apply node_checked (good := []) v5_9_124_0
  exact rfl

private def hints5_9_125_0 : List ℕ := [69271114017153359488415,10093961161814861628257,21406676532415364866202]

private theorem v5_9_125_0 : prune 5 [125,9] [134,135,145] hints5_9_125_0 = [] := by decide +kernel

private def g5_9_125 : Guide := .node (hints5_9_125_0) []

private theorem p5_9_125 : sweep 5 (fun _ => false) 2 g5_9_125 [134,135,145] [125,9] = true := by
  apply node_checked (good := []) v5_9_125_0
  exact rfl

private def hints5_9_134_0 : List ℕ := [26548456875563781669146,10701688419212699377818]

private theorem v5_9_134_0 : prune 5 [134,9] [135,145] hints5_9_134_0 = [] := by decide +kernel

private def g5_9_134 : Guide := .node (hints5_9_134_0) []

private theorem p5_9_134 : sweep 5 (fun _ => false) 2 g5_9_134 [135,145] [134,9] = true := by
  apply node_checked (good := []) v5_9_134_0
  exact rfl

private def hints5_9_135_0 : List ℕ := [53517596711327146132326]

private theorem v5_9_135_0 : prune 5 [135,9] [145] hints5_9_135_0 = [] := by decide +kernel

private def g5_9_135 : Guide := .node (hints5_9_135_0) []

private theorem p5_9_135 : sweep 5 (fun _ => false) 2 g5_9_135 [145] [135,9] = true := by
  apply node_checked (good := []) v5_9_135_0
  exact rfl

private def hints5_9_0 : List ℕ := [180534556083721560367551,191609921039539735568687,0,87958120388858662306830,164483915764934328459418]

private theorem v5_9_0 : prune 5 [9] [12,13,15,16,18] hints5_9_0 = [15] := by decide +kernel

private def hints5_9_1 : List ℕ := [224595412323337138282650,0,1478884918554499193443049626,180537844448083951247514,1172087451798006166570934426]

private theorem v5_9_1 : prune 5 [9] [19,20,24,29,30] hints5_9_1 = [20] := by decide +kernel

private def hints5_9_2 : List ℕ := [192274002947615246327962,0,202126538156487635902618,207584801098920747081882,180533264283523209240730]

private theorem v5_9_2 : prune 5 [9] [31,38,39,40,41] hints5_9_2 = [38] := by decide +kernel

private def hints5_9_3 : List ℕ := [186039004669588773544090,180531962023570675343514,171134035461360525254810,165747586103778829672602,170137911756291520602266]

private theorem v5_9_3 : prune 5 [9] [44,46,50,52,54] hints5_9_3 = [] := by decide +kernel

private def hints5_9_4 : List ℕ := [0,191973631044567581335706,127882314695681709973658,180526787798180386054298,180522778472506102861881]

private theorem v5_9_4 : prune 5 [9] [57,58,62,63,65] hints5_9_4 = [57] := by decide +kernel

private def hints5_9_5 : List ℕ := [203261871987004949143706,62281162152048342605978,197920008356483256557722,0,192663474508356239237274]

private theorem v5_9_5 : prune 5 [9] [70,71,72,74,77] hints5_9_5 = [74] := by decide +kernel

private def hints5_9_6 : List ℕ := [180522179899075291521178,0,143235374704526007476378,160582496900643344883866,191890062661758452244634]

private theorem v5_9_6 : prune 5 [9] [79,80,86,89,91] hints5_9_6 = [80] := by decide +kernel

private def hints5_9_7 : List ℕ := [0,84385052290028175368346,208347243171855694307482,85051778689760494887066,208471683002872863400090]

private theorem v5_9_7 : prune 5 [9] [92,97,99,100,102] hints5_9_7 = [92] := by decide +kernel

private def hints5_9_8 : List ℕ := [0,74871828581156371308698,20403916586368655171738,149504087445741723984026,58551801345121207984282]

private theorem v5_9_8 : prune 5 [9] [103,105,109,110,117] hints5_9_8 = [103] := by decide +kernel

private def hints5_9_9 : List ℕ := [0,48122142346772753948826,31398865105004417786010,26199500194351462752410,42507112962215824859290]

private theorem v5_9_9 : prune 5 [9] [119,120,121,122,123] hints5_9_9 = [119] := by decide +kernel

private def hints5_9_10 : List ℕ := [0,0,80177363640656665518234,26714790271933687799962,21079843840121640329370]

private theorem v5_9_10 : prune 5 [9] [124,125,129,132,133] hints5_9_10 = [124,125] := by decide +kernel

private def hints5_9_11 : List ℕ := [0,0,16013055568676417446042,10592333924082428158106,0]

private theorem v5_9_11 : prune 5 [9] [134,135,138,141,145] hints5_9_11 = [134,135,145] := by decide +kernel

private def hints5_9_12 : List ℕ := [21442307049058672582810]

private theorem v5_9_12 : prune 5 [9] [146] hints5_9_12 = [] := by decide +kernel

private def g5_9 : Guide := .node (hints5_9_0 ++ hints5_9_1 ++ hints5_9_2 ++ hints5_9_3 ++ hints5_9_4 ++ hints5_9_5 ++ hints5_9_6 ++ hints5_9_7 ++ hints5_9_8 ++ hints5_9_9 ++ hints5_9_10 ++ hints5_9_11 ++ hints5_9_12) [(15,g5_9_15), (20,g5_9_20), (38,g5_9_38), (57,g5_9_57), (74,g5_9_74), (80,g5_9_80), (92,g5_9_92), (103,g5_9_103), (119,g5_9_119), (124,g5_9_124), (125,g5_9_125), (134,g5_9_134), (135,g5_9_135)]

private theorem p5_9 : sweep 5 (fun _ => false) 3 g5_9 [12,13,15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [9] = true := by
  apply node_checked (good := [15,20,38,57,74,80,92,103,119,124,125,134,135,145]) (join_pruning (by decide) v5_9_0 (join_pruning (by decide) v5_9_1 (join_pruning (by decide) v5_9_2 (join_pruning (by decide) v5_9_3 (join_pruning (by decide) v5_9_4 (join_pruning (by decide) v5_9_5 (join_pruning (by decide) v5_9_6 (join_pruning (by decide) v5_9_7 (join_pruning (by decide) v5_9_8 (join_pruning (by decide) v5_9_9 (join_pruning (by decide) v5_9_10 (join_pruning (by decide) v5_9_11 v5_9_12))))))))))))
  exact (check_cons p5_9_15 (check_cons p5_9_20 (check_cons p5_9_38 (check_cons p5_9_57 (check_cons p5_9_74 (check_cons p5_9_80 (check_cons p5_9_92 (check_cons p5_9_103 (check_cons p5_9_119 (check_cons p5_9_124 (check_cons p5_9_125 (check_cons p5_9_134 (check_cons p5_9_135 (check_cons rfl rfl))))))))))))))

private def hints5_12_15_0 : List ℕ := [76666745099901832889070]

private theorem v5_12_15_0 : prune 5 [15,12] [20] hints5_12_15_0 = [] := by decide +kernel

private def g5_12_15 : Guide := .node (hints5_12_15_0) []

private theorem p5_12_15 : sweep 5 (fun _ => false) 2 g5_12_15 [20] [15,12] = true := by
  apply node_checked (good := []) v5_12_15_0
  exact rfl

private def hints5_12_0 : List ℕ := [120574639613425275945118,0,109801740992965913657646,104413985200733337469230,120574638809632544769048]

private theorem v5_12_0 : prune 5 [12] [13,15,16,18,19] hints5_12_0 = [15] := by decide +kernel

private def hints5_12_1 : List ℕ := [0,120574638730467707569916,81097165263853805450705764861395246,60100942759164835169591,192252773136819849838894]

private theorem v5_12_1 : prune 5 [12] [20,24,29,30,31] hints5_12_1 = [20] := by decide +kernel

private def hints5_12_2 : List ℕ := [202088976920654206779694,196685905580137294188456,207568277064281707340078,109989536518570011050286,60106873999874099087692]

private theorem v5_12_2 : prune 5 [12] [38,39,40,41,44] hints5_12_2 = [] := by decide +kernel

private def hints5_12_3 : List ℕ := [99324053334236046606638,171121492436089298534702,83271485878328991990062,34539025172230335482928,67631979562049988247854]

private theorem v5_12_3 : prune 5 [12] [46,50,52,54,57] hints5_12_3 = [] := by decide +kernel

private def hints5_12_4 : List ℕ := [137725652881673453093166,40510654087678519984430,83123299430692435050798,24092403343730677694766,128170252962290787467566]

private theorem v5_12_4 : prune 5 [12] [58,62,63,65,70] hints5_12_4 = [] := by decide +kernel

private def hints5_12_5 : List ℕ := [13395921883161522127150,18823840298053538726190,40436259125433986761006,24387600788505931596078,19188888573049309020462]

private theorem v5_12_5 : prune 5 [12] [71,72,74,77,79] hints5_12_5 = [] := by decide +kernel

private def hints5_12_6 : List ℕ := [176500123456659372425518,56685111472997915214126,24836902405330549129518,46160041517846108094766,106448648865544369127726]

private theorem v5_12_6 : prune 5 [12] [80,86,89,91,92] hints5_12_6 = [] := by decide +kernel

private def hints5_12_7 : List ℕ := [78997232056484780359982,79590221019420653568302,100652155932405368478076,148223151799906498036014,25647969173022583865646]

private theorem v5_12_7 : prune 5 [12] [97,99,100,102,103] hints5_12_7 = [] := by decide +kernel

private def hints5_12_8 : List ℕ := [122384010146646664724782,14884239962817532051758,95629084027159177904430,15026625768636477653294,101349560777444809294126]

private theorem v5_12_8 : prune 5 [12] [105,109,110,117,119] hints5_12_8 = [] := by decide +kernel

private def hints5_12_9 : List ℕ := [106772908038715044839726,20526385604784308404526,41972608095115903025454,31480495482037193195822,128467630149285688688942]

private theorem v5_12_9 : prune 5 [12] [120,121,122,123,124] hints5_12_9 = [] := by decide +kernel

private def hints5_12_10 : List ℕ := [69250307555748929650990,10121151932117202813230,31988555563200113590574,111919446052488580219182,21120658093613982204206]

private theorem v5_12_10 : prune 5 [12] [125,129,132,133,134] hints5_12_10 = [] := by decide +kernel

private def hints5_12_11 : List ℕ := [26549229530451967525166,58616867482763706286382,31976517441396152254766,10705642602556227895598,58912051416740078076206]

private theorem v5_12_11 : prune 5 [12] [135,138,141,145,146] hints5_12_11 = [] := by decide +kernel

private def g5_12 : Guide := .node (hints5_12_0 ++ hints5_12_1 ++ hints5_12_2 ++ hints5_12_3 ++ hints5_12_4 ++ hints5_12_5 ++ hints5_12_6 ++ hints5_12_7 ++ hints5_12_8 ++ hints5_12_9 ++ hints5_12_10 ++ hints5_12_11) [(15,g5_12_15)]

private theorem p5_12 : sweep 5 (fun _ => false) 3 g5_12 [13,15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [12] = true := by
  apply node_checked (good := [15,20]) (join_pruning (by decide) v5_12_0 (join_pruning (by decide) v5_12_1 (join_pruning (by decide) v5_12_2 (join_pruning (by decide) v5_12_3 (join_pruning (by decide) v5_12_4 (join_pruning (by decide) v5_12_5 (join_pruning (by decide) v5_12_6 (join_pruning (by decide) v5_12_7 (join_pruning (by decide) v5_12_8 (join_pruning (by decide) v5_12_9 (join_pruning (by decide) v5_12_10 v5_12_11)))))))))))
  exact (check_cons p5_12_15 (check_cons rfl rfl))

private def hints5_13_15_0 : List ℕ := [131534644540932248944947,147512875028346317209907,24092403426734010114355,19188888656052641440051,122384010229649997144371]

private theorem v5_13_15_0 : prune 5 [15,13] [20,29,65,79,105] hints5_13_15_0 = [] := by decide +kernel

private def hints5_13_15_1 : List ℕ := [101349560860448141713715,26549807130838277660979,10705642685559560315187]

private theorem v5_13_15_1 : prune 5 [15,13] [119,135,145] hints5_13_15_1 = [] := by decide +kernel

private def g5_13_15 : Guide := .node (hints5_13_15_0 ++ hints5_13_15_1) []

private theorem p5_13_15 : sweep 5 (fun _ => false) 2 g5_13_15 [20,29,65,79,105,119,135,145] [15,13] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_13_15_0 v5_13_15_1)
  exact rfl

private def hints5_13_20_29_0 : List ℕ := [7830780912400753886518]

private theorem v5_13_20_29_0 : prune 5 [29,20,13] [65] hints5_13_20_29_0 = [] := by decide +kernel

private def g5_13_20_29 : Guide := .node (hints5_13_20_29_0) []

private theorem p5_13_20_29 : sweep 5 (fun _ => false) 1 g5_13_20_29 [65] [29,20,13] = true := by
  apply node_checked (good := []) v5_13_20_29_0
  exact rfl

private def hints5_13_20_0 : List ℕ := [0,0,19188889629710123671720,74871826905516291793064,101349561917118749434461]

private theorem v5_13_20_0 : prune 5 [20,13] [29,65,79,105,119] hints5_13_20_0 = [29,65] := by decide +kernel

private def hints5_13_20_1 : List ℕ := [217491297649671367010525352,10705643742230168035933]

private theorem v5_13_20_1 : prune 5 [20,13] [135,145] hints5_13_20_1 = [] := by decide +kernel

private def g5_13_20 : Guide := .node (hints5_13_20_0 ++ hints5_13_20_1) [(29,g5_13_20_29)]

private theorem p5_13_20 : sweep 5 (fun _ => false) 2 g5_13_20 [29,65,79,105,119,135,145] [20,13] = true := by
  apply node_checked (good := [29,65]) (join_pruning (by decide) v5_13_20_0 v5_13_20_1)
  exact (check_cons p5_13_20_29 (check_cons rfl rfl))

private def hints5_13_29_0 : List ℕ := [147503108015409529201837,191590226343301020148909,74865198790409980126381,36503717308582199075715,26542475508779041203075]

private theorem v5_13_29_0 : prune 5 [29,13] [65,79,105,119,135] hints5_13_29_0 = [] := by decide +kernel

private def hints5_13_29_1 : List ℕ := [10705643980324359660717]

private theorem v5_13_29_1 : prune 5 [29,13] [145] hints5_13_29_1 = [] := by decide +kernel

private def g5_13_29 : Guide := .node (hints5_13_29_0 ++ hints5_13_29_1) []

private theorem p5_13_29 : sweep 5 (fun _ => false) 2 g5_13_29 [65,79,105,119,135,145] [29,13] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_13_29_0 v5_13_29_1)
  exact rfl

private def hints5_13_65_0 : List ℕ := [19187554803862366562393,191596195050753617388125,25791489182250386041513,26549805529864055906909,21421610677372800557661]

private theorem v5_13_65_0 : prune 5 [65,13] [79,105,119,135,145] hints5_13_65_0 = [] := by decide +kernel

private def g5_13_65 : Guide := .node (hints5_13_65_0) []

private theorem p5_13_65 : sweep 5 (fun _ => false) 2 g5_13_65 [79,105,119,135,145] [65,13] = true := by
  apply node_checked (good := []) v5_13_65_0
  exact rfl

private def hints5_13_79_0 : List ℕ := [191596193376796623331933,191592338295515594187357,26549805456795991892573,21421610604304736543325]

private theorem v5_13_79_0 : prune 5 [79,13] [105,119,135,145] hints5_13_79_0 = [] := by decide +kernel

private def g5_13_79 : Guide := .node (hints5_13_79_0) []

private theorem p5_13_79 : sweep 5 (fun _ => false) 2 g5_13_79 [105,119,135,145] [79,13] = true := by
  apply node_checked (good := []) v5_13_79_0
  exact rfl

private def hints5_13_105_0 : List ℕ := [36495970879088995574901,26549806185398002082397,21421611332906746733149]

private theorem v5_13_105_0 : prune 5 [105,13] [119,135,145] hints5_13_105_0 = [] := by decide +kernel

private def g5_13_105 : Guide := .node (hints5_13_105_0) []

private theorem p5_13_105 : sweep 5 (fun _ => false) 2 g5_13_105 [119,135,145] [105,13] = true := by
  apply node_checked (good := []) v5_13_105_0
  exact rfl

private def hints5_13_119_0 : List ℕ := [191592339969557876417807,191592339969557876420427]

private theorem v5_13_119_0 : prune 5 [119,13] [135,145] hints5_13_119_0 = [] := by decide +kernel

private def g5_13_119 : Guide := .node (hints5_13_119_0) []

private theorem p5_13_119 : sweep 5 (fun _ => false) 2 g5_13_119 [135,145] [119,13] = true := by
  apply node_checked (good := []) v5_13_119_0
  exact rfl

private def hints5_13_135_0 : List ℕ := [26549807130838274122598]

private theorem v5_13_135_0 : prune 5 [135,13] [145] hints5_13_135_0 = [] := by decide +kernel

private def g5_13_135 : Guide := .node (hints5_13_135_0) []

private theorem p5_13_135 : sweep 5 (fun _ => false) 2 g5_13_135 [145] [135,13] = true := by
  apply node_checked (good := []) v5_13_135_0
  exact rfl

private def hints5_13_0 : List ℕ := [0,87958147812838763962819,164483916000190823015143,202753106522843457725305,0]

private theorem v5_13_0 : prune 5 [13] [15,16,18,19,20] hints5_13_0 = [15,20] := by decide +kernel

private def hints5_13_1 : List ℕ := [191599909537509904032783,0,143089002873138220384861,191603941319713551435209,191612552124608011657821]

private theorem v5_13_1 : prune 5 [13] [24,29,30,31,38] hints5_13_1 = [29] := by decide +kernel

private def hints5_13_2 : List ℕ := [191612556628355949617757,207578820318615601504861,191611241577244155011677,202309704621660427838045,131537409763798108693085]

private theorem v5_13_2 : prune 5 [13] [39,40,41,44,46] hints5_13_2 = [] := by decide +kernel

private def hints5_13_3 : List ℕ := [191603939947563112292957,165748936305263754437213,191603940281894238249565,67641821144928216506973,149589588418638995087965]

private theorem v5_13_3 : prune 5 [13] [50,52,54,57,58] hints5_13_3 = [] := by decide +kernel

private def hints5_13_4 : List ℕ := [131534770022276203635293,191598167627410001453661,0,128191365294766526390877,62281162152048345047645]

private theorem v5_13_4 : prune 5 [13] [62,63,65,70,71] hints5_13_4 = [65] := by decide +kernel

private def hints5_13_5 : List ℕ := [197912726035885800907357,191603939884766194131549,191382578716738034688605,0,191603939486967061373533]

private theorem v5_13_5 : prune 5 [13] [72,74,77,79,80] hints5_13_5 = [79] := by decide +kernel

private def hints5_13_6 : List ℕ := [121681643479618452808285,160587821745296713015901,133540921656812345320029,191598820649600783311453,84938452932360851251805]

private theorem v5_13_6 : prune 5 [13] [86,89,91,92,97] hints5_13_6 = [] := by decide +kernel

private def hints5_13_7 : List ℕ := [91039624412526866577641,74684707790367047115357,208471683649296985055837,31104341364025360736861,0]

private theorem v5_13_7 : prune 5 [13] [99,100,102,103,105] hints5_13_7 = [105] := by decide +kernel

private def hints5_13_8 : List ℕ := [191589699598194996503133,191589047838468982006365,58573353106808923316829,0,106793142276564144710237]

private theorem v5_13_8 : prune 5 [13] [109,110,117,119,120] hints5_13_8 = [119] := by decide +kernel

private def hints5_13_9 : List ℕ := [53278032303277274128989,26199500194351465194077,47652881654761112822365,128467631289227460305501,69250309590525125681757]

private theorem v5_13_9 : prune 5 [13] [121,122,123,124,125] hints5_13_9 = [] := by decide +kernel

private def hints5_13_10 : List ℕ := [10132204451278198760029,31988557597976309621341,21089570592689881703005,21126464559674614702685,0]

private theorem v5_13_10 : prune 5 [13] [129,132,133,134,135] hints5_13_10 = [135] := by decide +kernel

private def hints5_13_11 : List ℕ := [16013055345817412002397,31973150636866272846429,0,58905397943806113440349]

private theorem v5_13_11 : prune 5 [13] [138,141,145,146] hints5_13_11 = [145] := by decide +kernel

private def g5_13 : Guide := .node (hints5_13_0 ++ hints5_13_1 ++ hints5_13_2 ++ hints5_13_3 ++ hints5_13_4 ++ hints5_13_5 ++ hints5_13_6 ++ hints5_13_7 ++ hints5_13_8 ++ hints5_13_9 ++ hints5_13_10 ++ hints5_13_11) [(15,g5_13_15), (20,g5_13_20), (29,g5_13_29), (65,g5_13_65), (79,g5_13_79), (105,g5_13_105), (119,g5_13_119), (135,g5_13_135)]

private theorem p5_13 : sweep 5 (fun _ => false) 3 g5_13 [15,16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [13] = true := by
  apply node_checked (good := [15,20,29,65,79,105,119,135,145]) (join_pruning (by decide) v5_13_0 (join_pruning (by decide) v5_13_1 (join_pruning (by decide) v5_13_2 (join_pruning (by decide) v5_13_3 (join_pruning (by decide) v5_13_4 (join_pruning (by decide) v5_13_5 (join_pruning (by decide) v5_13_6 (join_pruning (by decide) v5_13_7 (join_pruning (by decide) v5_13_8 (join_pruning (by decide) v5_13_9 (join_pruning (by decide) v5_13_10 v5_13_11)))))))))))
  exact (check_cons p5_13_15 (check_cons p5_13_20 (check_cons p5_13_29 (check_cons p5_13_65 (check_cons p5_13_79 (check_cons p5_13_105 (check_cons p5_13_119 (check_cons p5_13_135 (check_cons rfl rfl)))))))))

private def hints5_15_16_0 : List ℕ := [109805757805241101492974,143077082076332513076252,207576167933209597723365,165728449979705306661605,24092403426724345299685]

private theorem v5_15_16_0 : prune 5 [16,15] [20,30,40,52,65] hints5_15_16_0 = [] := by decide +kernel

private def hints5_15_16_1 : List ℕ := [104609072448789901259408,36501063393627216036581,36906891763248826172133,10085325880075138122469,186878921082507480810213]

private theorem v5_15_16_1 : prune 5 [16,15] [80,119,124,125,135] hints5_15_16_1 = [] := by decide +kernel

private def hints5_15_16_2 : List ℕ := [53508961429587422626533,85643189605989461541605]

private theorem v5_15_16_2 : prune 5 [16,15] [145,146] hints5_15_16_2 = [] := by decide +kernel

private def g5_15_16 : Guide := .node (hints5_15_16_0 ++ hints5_15_16_1 ++ hints5_15_16_2) []

private theorem p5_15_16 : sweep 5 (fun _ => false) 2 g5_15_16 [20,30,40,52,65,80,119,124,125,135,145,146] [16,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_16_0 (join_pruning (by decide) v5_15_16_1 v5_15_16_2))
  exact rfl

private def hints5_15_20_0 : List ℕ := [33869681539117031777011,76667460855612893192942,23768765100470605341422,7830778220785552745198,13733736324372609262318]

private theorem v5_15_20_0 : prune 5 [20,15] [30,40,52,65,80] hints5_15_20_0 = [] := by decide +kernel

private def hints5_15_20_1 : List ℕ := [36497018511330195956462,36902846880951806092014,10081280997778118042350,186874876200210460730094,53504916547290402546414]

private theorem v5_15_20_1 : prune 5 [20,15] [119,124,125,135,145] hints5_15_20_1 = [] := by decide +kernel

private def hints5_15_20_2 : List ℕ := [85639144723692441461486]

private theorem v5_15_20_2 : prune 5 [20,15] [146] hints5_15_20_2 = [] := by decide +kernel

private def g5_15_20 : Guide := .node (hints5_15_20_0 ++ hints5_15_20_1 ++ hints5_15_20_2) []

private theorem p5_15_20 : sweep 5 (fun _ => false) 2 g5_15_20 [30,40,52,65,80,119,124,125,135,145,146] [20,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_20_0 (join_pruning (by decide) v5_15_20_1 v5_15_20_2))
  exact rfl

private def hints5_15_30_0 : List ℕ := [207580229781432272265811,83271503571582397293139,24092403028083131654739,214057694075084473475667,36505125241849890579027]

private theorem v5_15_30_0 : prune 5 [30,15] [40,52,65,80,119] hints5_15_30_0 = [] := by decide +kernel

private def hints5_15_30_1 : List ℕ := [36910953611471500714579,10089387728297812664915,143095758272501368595027,53513023277810097168979,85647251454212136084051]

private theorem v5_15_30_1 : prune 5 [30,15] [124,125,135,145,146] hints5_15_30_1 = [] := by decide +kernel

private def g5_15_30 : Guide := .node (hints5_15_30_0 ++ hints5_15_30_1) []

private theorem p5_15_30 : sweep 5 (fun _ => false) 2 g5_15_30 [40,52,65,80,119,124,125,135,145,146] [30,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_30_0 v5_15_30_1)
  exact rfl

private def hints5_15_40_0 : List ℕ := [165750886913028597114636,24092403426676095165011,13737146199073919967827,207567219280701762413139,36918826302213107851859]

private theorem v5_15_40_0 : prune 5 [40,15] [52,65,80,119,124] hints5_15_40_0 = [] := by decide +kernel

private def hints5_15_40_1 : List ℕ := [10097260419039419802195,207585575952782924554835,53520895968551704306259,21460454768444503597651]

private theorem v5_15_40_1 : prune 5 [40,15] [125,135,145,146] hints5_15_40_1 = [] := by decide +kernel

private def g5_15_40 : Guide := .node (hints5_15_40_0 ++ hints5_15_40_1) []

private theorem p5_15_40 : sweep 5 (fun _ => false) 2 g5_15_40 [52,65,80,119,124,125,135,145,146] [40,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_40_0 v5_15_40_1)
  exact rfl

private def hints5_15_52_0 : List ℕ := [165728489962916297155155,23772174975199896825956,165730003172391093641811,128467629683093700452947,69250307089556941414995]

private theorem v5_15_52_0 : prune 5 [52,15] [65,80,119,124,125] hints5_15_52_0 = [] := by decide +kernel

private def hints5_15_52_1 : List ℕ := [26549229064259979289171,165732079331819311440467,165736001967094751142483]

private theorem v5_15_52_1 : prune 5 [52,15] [135,145,146] hints5_15_52_1 = [] := by decide +kernel

private def g5_15_52 : Guide := .node (hints5_15_52_0 ++ hints5_15_52_1) []

private theorem p5_15_52 : sweep 5 (fun _ => false) 2 g5_15_52 [65,80,119,124,125,135,145,146] [52,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_52_0 v5_15_52_1)
  exact rfl

private def hints5_15_65_0 : List ℕ := [13725333912628909679187,24092403426704075942569,36896429114634277069395,10074863231460589019731,26529358945209509061203]

private theorem v5_15_65_0 : prune 5 [65,15] [80,119,124,125,135] hints5_15_65_0 = [] := by decide +kernel

private def hints5_15_65_1 : List ℕ := [53498498780972873523795,85632726957374912438867]

private theorem v5_15_65_1 : prune 5 [65,15] [145,146] hints5_15_65_1 = [] := by decide +kernel

private def g5_15_65 : Guide := .node (hints5_15_65_0 ++ hints5_15_65_1) []

private theorem p5_15_65 : sweep 5 (fun _ => false) 2 g5_15_65 [80,119,124,125,135,145,146] [65,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_65_0 v5_15_65_1)
  exact rfl

private def hints5_15_80_0 : List ℕ := [36489336675526875652691,36895165045148485788243,10073599161974797738579,186867194364407140426323,53497234711487082242643]

private theorem v5_15_80_0 : prune 5 [80,15] [119,124,125,135,145] hints5_15_80_0 = [] := by decide +kernel

private def hints5_15_80_1 : List ℕ := [85631462887889121157715]

private theorem v5_15_80_1 : prune 5 [80,15] [146] hints5_15_80_1 = [] := by decide +kernel

private def g5_15_80 : Guide := .node (hints5_15_80_0 ++ hints5_15_80_1) []

private theorem p5_15_80 : sweep 5 (fun _ => false) 2 g5_15_80 [119,124,125,135,145,146] [80,15] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_15_80_0 v5_15_80_1)
  exact rfl

private def hints5_15_119_0 : List ℕ := [101350915924977229341267,10079322248569901933539,69493249817021201933583,53500012777107568095051,58886462046630757164459]

private theorem v5_15_119_0 : prune 5 [119,15] [124,125,135,145,146] hints5_15_119_0 = [] := by decide +kernel

private def g5_15_119 : Guide := .node (hints5_15_119_0) []

private theorem p5_15_119 : sweep 5 (fun _ => false) 2 g5_15_119 [124,125,135,145,146] [119,15] = true := by
  apply node_checked (good := []) v5_15_119_0
  exact rfl

private def hints5_15_124_0 : List ℕ := [69253581755651426246928,26530924362245171421779,128465738366963274588755,21445570018251708146259]

private theorem v5_15_124_0 : prune 5 [124,15] [125,135,145,146] hints5_15_124_0 = [] := by decide +kernel

private def g5_15_124 : Guide := .node (hints5_15_124_0) []

private theorem p5_15_124 : sweep 5 (fun _ => false) 2 g5_15_124 [125,135,145,146] [124,15] = true := by
  apply node_checked (good := []) v5_15_124_0
  exact rfl

private def hints5_15_125_0 : List ℕ := [10094733899676445729633,21406676532197259846227,21445569618579231449683]

private theorem v5_15_125_0 : prune 5 [125,15] [135,145,146] hints5_15_125_0 = [] := by decide +kernel

private def g5_15_125 : Guide := .node (hints5_15_125_0) []

private theorem p5_15_125 : sweep 5 (fun _ => false) 2 g5_15_125 [135,145,146] [125,15] = true := by
  apply node_checked (good := []) v5_15_125_0
  exact rfl

private def hints5_15_135_0 : List ℕ := [53518369449188730233702,26533608507623084237395]

private theorem v5_15_135_0 : prune 5 [135,15] [145,146] hints5_15_135_0 = [] := by decide +kernel

private def g5_15_135 : Guide := .node (hints5_15_135_0) []

private theorem p5_15_135 : sweep 5 (fun _ => false) 2 g5_15_135 [145,146] [135,15] = true := by
  apply node_checked (good := []) v5_15_135_0
  exact rfl

private def hints5_15_145_0 : List ℕ := [53506011571811225592099]

private theorem v5_15_145_0 : prune 5 [145,15] [146] hints5_15_145_0 = [] := by decide +kernel

private def g5_15_145 : Guide := .node (hints5_15_145_0) []

private theorem p5_15_145 : sweep 5 (fun _ => false) 2 g5_15_145 [146] [145,15] = true := by
  apply node_checked (good := []) v5_15_145_0
  exact rfl

private def hints5_15_0 : List ℕ := [0,164483915764934327247443,224595410371134378926679,0,99172470451710850655546]

private theorem v5_15_0 : prune 5 [15] [16,18,19,20,24] hints5_15_0 = [16,20] := by decide +kernel

private def hints5_15_1 : List ℕ := [147512875028306853520404,0,136734666586960541852839,192517620747791769903699,202109927748092804833875]

private theorem v5_15_1 : prune 5 [15] [29,30,31,38,39] hints5_15_1 = [30] := by decide +kernel

private def hints5_15_2 : List ℕ := [0,60621410419498798999430,224005062551767868072973,1613410830374742678279660115,171134071328470009487955]

private theorem v5_15_2 : prune 5 [15] [40,41,44,46,50] hints5_15_2 = [40] := by decide +kernel

private def hints5_15_3 : List ℕ := [0,159277377672143584731731,137694753767603462368307,137725653368717374552299,127877775067168802710099]

private theorem v5_15_3 : prune 5 [15] [52,54,57,58,62] hints5_15_3 = [52] := by decide +kernel

private def hints5_15_4 : List ℕ := [208418263876182745391699,0,128170253296543264252499,40584472206659958186579,197920008356483255345747]

private theorem v5_15_4 : prune 5 [15] [63,65,70,71,72] hints5_15_4 = [65] := by decide +kernel

private def hints5_15_5 : List ℕ := [106479542860249433219667,46525665555954995929683,19188889629680925254227,0,137848925434864036061779]

private theorem v5_15_5 : prune 5 [15] [74,77,79,80,86] hints5_15_5 = [80] := by decide +kernel

private def hints5_15_6 : List ℕ := [160563492266016216556115,57596369768824445182547,106448650088751996969555,84385050609961387795027,208347243171637589287507]

private theorem v5_15_6 : prune 5 [15] [89,91,92,97,99] hints5_15_6 = [] := by decide +kernel

private def hints5_15_7 : List ℕ := [85051777808391395713619,80231891435980660515411,31104341363896373846611,74871826905487093375571,20403914593922990580307]

private theorem v5_15_7 : prune 5 [15] [100,102,103,105,109] hints5_15_7 = [] := by decide +kernel

private def hints5_15_8 : List ℕ := [149504087445523618964051,58551799994867643425363,0,48122142346495458910803,31398864075769056961107]

private theorem v5_15_8 : prune 5 [15] [110,117,119,120,121] hints5_15_8 = [119] := by decide +kernel

private def hints5_15_9 : List ℕ := [26199500433208081752659,47633336032249337979475,0,0,64011437427961486221907]

private theorem v5_15_9 : prune 5 [15] [122,123,124,125,129] hints5_15_9 = [124,125] := by decide +kernel

private def hints5_15_10 : List ℕ := [26714790271715582779987,42872806450207878390355,48037899773283494109779,0,16013053751396564836947]

private theorem v5_15_10 : prune 5 [15] [132,133,134,135,138] hints5_15_10 = [135] := by decide +kernel

private def hints5_15_11 : List ℕ := [31971948733638929130067,0,0]

private theorem v5_15_11 : prune 5 [15] [141,145,146] hints5_15_11 = [145,146] := by decide +kernel

private def g5_15 : Guide := .node (hints5_15_0 ++ hints5_15_1 ++ hints5_15_2 ++ hints5_15_3 ++ hints5_15_4 ++ hints5_15_5 ++ hints5_15_6 ++ hints5_15_7 ++ hints5_15_8 ++ hints5_15_9 ++ hints5_15_10 ++ hints5_15_11) [(16,g5_15_16), (20,g5_15_20), (30,g5_15_30), (40,g5_15_40), (52,g5_15_52), (65,g5_15_65), (80,g5_15_80), (119,g5_15_119), (124,g5_15_124), (125,g5_15_125), (135,g5_15_135), (145,g5_15_145)]

private theorem p5_15 : sweep 5 (fun _ => false) 3 g5_15 [16,18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [15] = true := by
  apply node_checked (good := [16,20,30,40,52,65,80,119,124,125,135,145,146]) (join_pruning (by decide) v5_15_0 (join_pruning (by decide) v5_15_1 (join_pruning (by decide) v5_15_2 (join_pruning (by decide) v5_15_3 (join_pruning (by decide) v5_15_4 (join_pruning (by decide) v5_15_5 (join_pruning (by decide) v5_15_6 (join_pruning (by decide) v5_15_7 (join_pruning (by decide) v5_15_8 (join_pruning (by decide) v5_15_9 (join_pruning (by decide) v5_15_10 v5_15_11)))))))))))
  exact (check_cons p5_15_16 (check_cons p5_15_20 (check_cons p5_15_30 (check_cons p5_15_40 (check_cons p5_15_52 (check_cons p5_15_65 (check_cons p5_15_80 (check_cons p5_15_119 (check_cons p5_15_124 (check_cons p5_15_125 (check_cons p5_15_135 (check_cons p5_15_145 (check_cons rfl rfl)))))))))))))

private def hints5_16_0 : List ℕ := [104419308774881626440421,109805758046024215863756,109805758044414204814053,66414309078233899639976,109797124401466829481863]

private theorem v5_16_0 : prune 5 [16] [18,19,20,24,29] hints5_16_0 = [] := by decide +kernel

private def hints5_16_1 : List ℕ := [143077082076332513076252,109805758044414207107828,109805758044414207110344,120763123550337765491429,207576168340578655814373]

private theorem v5_16_1 : prune 5 [16] [30,31,38,39,40] hints5_16_1 = [] := by decide +kernel

private def hints5_16_2 : List ℕ := [109992892190645866742501,223993770566180156752613,56310200230656507422168,109805758044414207109604,83282006771923697025765]

private theorem v5_16_2 : prune 5 [16] [41,44,46,50,52] hints5_16_2 = [] := by decide +kernel

private def hints5_16_3 : List ℕ := [170129277071603312640741,67639167797417997255397,136814458073828815815397,127886233942153392833253,109797291851639172383461]

private theorem v5_16_3 : prune 5 [16] [54,57,58,62,63] hints5_16_3 = [] := by decide +kernel

private def hints5_16_4 : List ℕ := [109797962887983650587365,128181381847332745659109,13395922373524247823077,191184353411983152792293,40448667032770118173413]

private theorem v5_16_4 : prune 5 [16] [65,70,71,72,74] hints5_16_4 = [] := by decide +kernel

private def hints5_16_5 : List ℕ := [24399999688642808267493,109799295953473352254181,104609072448789901259408,85089787691147233084133,24842721546411837506277]

private theorem v5_16_5 : prune 5 [16] [77,79,80,86,89] hints5_16_5 = [] := by decide +kernel

private def hints5_16_6 : List ℕ := [46167157695620079174373,89594131384424524169957,67786741750007673668325,89849047662164297401061,85052894202999813980901]

private theorem v5_16_6 : prune 5 [16] [91,92,97,99,100] hints5_16_6 = [] := by decide +kernel

private def hints5_16_7 : List ℕ := [80228453634575816475365,57308991116140648350437,68081889655187026494181,132424132984285942530789,9541219394863802368741]

private theorem v5_16_7 : prune 5 [16] [102,103,105,109,110] hints5_16_7 = [] := by decide +kernel

private def hints5_16_8 : List ℕ := [89922834638459135607525,36501063800996274127589,213073298074544102195941,111468631716551891895013,218496640832214710371045]

private theorem v5_16_8 : prune 5 [16] [117,119,120,121,122] hints5_16_8 = [] := by decide +kernel

private def hints5_16_9 : List ℕ := [84794639785967880258277,36906892170617884263141,10085326287444196213477,101064668058979704783589,15582456021409642595045]

private theorem v5_16_9 : prune 5 [16] [123,124,125,129,132] hints5_16_9 = [] := by decide +kernel

private def hints5_16_10 : List ℕ := [176106022950830160757477,21116479243522508079845,186878921489876538901221,58600263201300316963557,219197617107015673332453]

private theorem v5_16_10 : prune 5 [16] [133,134,135,138,141] hints5_16_10 = [] := by decide +kernel

private def hints5_16_11 : List ℕ := [53508961836956480717541,85643190013358519632613]

private theorem v5_16_11 : prune 5 [16] [145,146] hints5_16_11 = [] := by decide +kernel

private def g5_16 : Guide := .node (hints5_16_0 ++ hints5_16_1 ++ hints5_16_2 ++ hints5_16_3 ++ hints5_16_4 ++ hints5_16_5 ++ hints5_16_6 ++ hints5_16_7 ++ hints5_16_8 ++ hints5_16_9 ++ hints5_16_10 ++ hints5_16_11) []

private theorem p5_16 : sweep 5 (fun _ => false) 3 g5_16 [18,19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [16] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_16_0 (join_pruning (by decide) v5_16_1 (join_pruning (by decide) v5_16_2 (join_pruning (by decide) v5_16_3 (join_pruning (by decide) v5_16_4 (join_pruning (by decide) v5_16_5 (join_pruning (by decide) v5_16_6 (join_pruning (by decide) v5_16_7 (join_pruning (by decide) v5_16_8 (join_pruning (by decide) v5_16_9 (join_pruning (by decide) v5_16_10 v5_16_11)))))))))))
  exact rfl

private def hints5_18_20_0 : List ℕ := [164483916004599136003382]

private theorem v5_18_20_0 : prune 5 [20,18] [29] hints5_18_20_0 = [] := by decide +kernel

private def g5_18_20 : Guide := .node (hints5_18_20_0) []

private theorem p5_18_20 : sweep 5 (fun _ => false) 2 g5_18_20 [29] [20,18] = true := by
  apply node_checked (good := []) v5_18_20_0
  exact rfl

private def hints5_18_0 : List ℕ := [224583408762423795269945,0,104416678597402081698831,0,164483915764925005218402]

private theorem v5_18_0 : prune 5 [18] [19,20,24,29,30] hints5_18_0 = [20,29] := by decide +kernel

private def hints5_18_1 : List ℕ := [164483915446577393845705,192522967562355786139088,93637822033552556344350,114119874758931601956092210323842210,104421908163306199377058]

private theorem v5_18_1 : prune 5 [18] [31,38,39,40,41] hints5_18_1 = [] := by decide +kernel

private def hints5_18_2 : List ℕ := [202307074115297591092386,191534174853872074639402,164483916491682790697282,165728432286325203461282,171272317675290184836258]

private theorem v5_18_2 : prune 5 [18] [44,46,50,52,54] hints5_18_2 = [] := by decide +kernel

private def hints5_18_3 : List ℕ := [164479426815171162727586,164483915624168116380834,77710431421174036751522,56939397675560337688766,104411512424351844721826]

private theorem v5_18_3 : prune 5 [18] [57,58,62,63,65] hints5_18_3 = [] := by decide +kernel

private def hints5_18_4 : List ℕ := [164483915625817383822498,40584472206482253997218,192475625497103832376482,164476107662245790672034,46525666989109011473570]

private theorem v5_18_4 : prune 5 [18] [70,71,72,74,77] hints5_18_4 = [] := by decide +kernel

private def hints5_18_5 : List ℕ := [19197359545372536661154,176500124192174202086562,121687471217042956412066,164474202639603412952226,164477458742134001820834]

private theorem v5_18_5 : prune 5 [18] [79,80,86,89,91] hints5_18_5 = [] := by decide +kernel

private def hints5_18_6 : List ℕ := [104425313619648014640290,164479445718524823266466,89855722241964164441250,164483918033747848651938,148223151396346676926554]

private theorem v5_18_6 : prune 5 [18] [92,97,99,100,102] hints5_18_6 = [] := by decide +kernel

private def hints5_18_7 : List ℕ := [164478165807275498988706,164479480858366691173538,164476888158821104673954,164493869859176139908258,164482146989346094507170]

private theorem v5_18_7 : prune 5 [18] [103,105,109,110,117] hints5_18_7 = [] := by decide +kernel

private def hints5_18_8 : List ℕ := [36507738380796141167778,164497180004902257222818,164484777091528478876834,26214455187666211366050,31490223992747143128226]

private theorem v5_18_8 : prune 5 [18] [119,120,121,122,123] hints5_18_8 = [] := by decide +kernel

private def hints5_18_9 : List ℕ := [164498504063192704148642,10092000867244063253666,10128894355391482356898,15589130601209509635234,111918028154120788173986]

private theorem v5_18_9 : prune 5 [18] [124,125,129,132,133] hints5_18_9 = [] := by decide +kernel

private def hints5_18_10 : List ℕ := [21123153823322375120034,26546496580992983295138,58616868218278535947426,164497927602440400725154,53515636416756347757730]

private theorem v5_18_10 : prune 5 [18] [134,135,138,141,145] hints5_18_10 = [] := by decide +kernel

private def hints5_18_11 : List ℕ := [85649864593158386672802]

private theorem v5_18_11 : prune 5 [18] [146] hints5_18_11 = [] := by decide +kernel

private def g5_18 : Guide := .node (hints5_18_0 ++ hints5_18_1 ++ hints5_18_2 ++ hints5_18_3 ++ hints5_18_4 ++ hints5_18_5 ++ hints5_18_6 ++ hints5_18_7 ++ hints5_18_8 ++ hints5_18_9 ++ hints5_18_10 ++ hints5_18_11) [(20,g5_18_20)]

private theorem p5_18 : sweep 5 (fun _ => false) 3 g5_18 [19,20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [18] = true := by
  apply node_checked (good := [20,29]) (join_pruning (by decide) v5_18_0 (join_pruning (by decide) v5_18_1 (join_pruning (by decide) v5_18_2 (join_pruning (by decide) v5_18_3 (join_pruning (by decide) v5_18_4 (join_pruning (by decide) v5_18_5 (join_pruning (by decide) v5_18_6 (join_pruning (by decide) v5_18_7 (join_pruning (by decide) v5_18_8 (join_pruning (by decide) v5_18_9 (join_pruning (by decide) v5_18_10 v5_18_11)))))))))))
  exact (check_cons p5_18_20 (check_cons rfl rfl))

private def hints5_19_24_0 : List ℕ := [98508392413240024490743,202730714133474984666127,202734172897988805207055,128487874477155081856015,26588060213983518729231]

private theorem v5_19_24_0 : prune 5 [24,19] [29,74,119,124,132] hints5_19_24_0 = [] := by decide +kernel

private def hints5_19_24_1 : List ℕ := [21120658741158344991759,202752529570069967348751,53520306561599464088591]

private theorem v5_19_24_1 : prune 5 [24,19] [134,135,145] hints5_19_24_1 = [] := by decide +kernel

private def g5_19_24 : Guide := .node (hints5_19_24_0 ++ hints5_19_24_1) []

private theorem p5_19_24 : sweep 5 (fun _ => false) 2 g5_19_24 [29,74,119,124,132,134,135,145] [24,19] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_19_24_0 v5_19_24_1)
  exact rfl

private def hints5_19_29_0 : List ℕ := [147505101680110356308867,224573812567444505928579,224575168150932344447875,224572565070347724301187,224573240610291829875587]

private theorem v5_19_29_0 : prune 5 [29,19] [74,119,124,132,134] hints5_19_29_0 = [] := by decide +kernel

private def hints5_19_29_1 : List ℕ := [224573902639437053338499,224577194770764661171075]

private theorem v5_19_29_1 : prune 5 [29,19] [135,145] hints5_19_29_1 = [] := by decide +kernel

private def g5_19_29 : Guide := .node (hints5_19_29_0 ++ hints5_19_29_1) []

private theorem p5_19_29 : sweep 5 (fun _ => false) 2 g5_19_29 [74,119,124,132,134,135,145] [29,19] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_19_29_0 v5_19_29_1)
  exact rfl

private def hints5_19_74_0 : List ℕ := [202734172032646655680825,128487873611812932329785,26588059348641369203001,106492189448944000344377,26551165860493950099769]

private theorem v5_19_74_0 : prune 5 [74,19] [119,124,132,134,135] hints5_19_74_0 = [] := by decide +kernel

private def hints5_19_74_1 : List ℕ := [53520305696257314562361]

private theorem v5_19_74_1 : prune 5 [74,19] [145] hints5_19_74_1 = [] := by decide +kernel

private def g5_19_74 : Guide := .node (hints5_19_74_0 ++ hints5_19_74_1) []

private theorem p5_19_74 : sweep 5 (fun _ => false) 2 g5_19_74 [119,124,132,134,135,145] [74,19] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_19_74_0 v5_19_74_1)
  exact rfl

private def hints5_19_119_0 : List ℕ := [224595410017979083645241,31989899836518648160569,48037898170897032192313,69495188246145228285199,10705642326009185775435]

private theorem v5_19_119_0 : prune 5 [119,19] [124,132,134,135,145] hints5_19_119_0 = [] := by decide +kernel

private def g5_19_119 : Guide := .node (hints5_19_119_0) []

private theorem p5_19_119 : sweep 5 (fun _ => false) 2 g5_19_119 [124,132,134,135,145] [119,19] = true := by
  apply node_checked (good := []) v5_19_119_0
  exact rfl

private def hints5_19_124_0 : List ℕ := [224595410366137993102604,224573238962344755110201,26551168042867220930873,128464432570719959163193]

private theorem v5_19_124_0 : prune 5 [124,19] [132,134,135,145] hints5_19_124_0 = [] := by decide +kernel

private def g5_19_124 : Guide := .node (hints5_19_124_0) []

private theorem p5_19_124 : sweep 5 (fun _ => false) 2 g5_19_124 [132,134,135,145] [124,19] = true := by
  apply node_checked (good := []) v5_19_124_0
  exact rfl

private def hints5_19_132_0 : List ℕ := [224573254069461975507368,26566552575521948344633,0]

private theorem v5_19_132_0 : prune 5 [132,19] [134,135,145] hints5_19_132_0 = [145] := by decide +kernel

private def g5_19_132 : Guide := .node (hints5_19_132_0) []

private theorem p5_19_132 : sweep 5 (fun _ => false) 2 g5_19_132 [134,135,145] [132,19] = true := by
  apply node_checked (good := [145]) v5_19_132_0
  exact (check_cons rfl rfl)

private def hints5_19_134_0 : List ℕ := [26544002815542245663002,224573239209734871359801]

private theorem v5_19_134_0 : prune 5 [134,19] [135,145] hints5_19_134_0 = [] := by decide +kernel

private def g5_19_134 : Guide := .node (hints5_19_134_0) []

private theorem p5_19_134 : sweep 5 (fun _ => false) 2 g5_19_134 [135,145] [134,19] = true := by
  apply node_checked (good := []) v5_19_134_0
  exact rfl

private def hints5_19_135_0 : List ℕ := [26680524934646354879334]

private theorem v5_19_135_0 : prune 5 [135,19] [145] hints5_19_135_0 = [] := by decide +kernel

private def g5_19_135 : Guide := .node (hints5_19_135_0) []

private theorem p5_19_135 : sweep 5 (fun _ => false) 2 g5_19_135 [145] [135,19] = true := by
  apply node_checked (good := []) v5_19_135_0
  exact rfl

private def hints5_19_0 : List ℕ := [224595410775774523400359,0,0,224588127817412077068601,192268657174915731366795]

private theorem v5_19_0 : prune 5 [19] [20,24,29,30,31] hints5_19_0 = [24,29] := by decide +kernel

private def hints5_19_1 : List ℕ := [224595412482698888257849,202126538156487637115193,207568241427372287910943,191343146382709555110201,202757061737826868437305]

private theorem v5_19_1 : prune 5 [19] [38,39,40,41,44] hints5_19_1 = [] := by decide +kernel

private def hints5_19_2 : List ℕ := [224594041367057876329799,202735167869198642131455,165728432286363785048871,224595412006650350313785,224578919489494474727737]

private theorem v5_19_2 : prune 5 [19] [46,50,52,54,57] hints5_19_2 = [] := by decide +kernel

private def hints5_19_3 : List ℕ := [149590950268117702844729,202739202146795071643961,208418264837629229310265,224595409992297266716985,203273642636005742125369]

private theorem v5_19_3 : prune 5 [19] [58,62,63,65,70] hints5_19_3 = [] := by decide +kernel

private def hints5_19_4 : List ℕ := [40584472206659960611129,202753055303834083434809,0,191372202423196571836729,224595409919229202702649]

private theorem v5_19_4 : prune 5 [19] [71,72,74,77,79] hints5_19_4 = [74] := by decide +kernel

private def hints5_19_5 : List ℕ := [176525860912932875313465,121681643479618451579193,224598022091175042130233,202736748176924515672377,144425861224036533969209]

private theorem v5_19_5 : prune 5 [19] [80,86,89,91,92] hints5_19_5 = [] := by decide +kernel

private def hints5_19_6 : List ℕ := [84938452932360850022713,224595410819279193809209,213771252623242032488761,208471683815411957539129,213875347707258936402233]

private theorem v5_19_6 : prune 5 [19] [97,99,100,102,103] hints5_19_6 = [] := by decide +kernel

private def hints5_19_7 : List ℕ := [74884302685709026107705,202732208082454365774137,224595409775467721826617,58574713193820689178937,0]

private theorem v5_19_7 : prune 5 [19] [105,109,110,117,119] hints5_19_7 = [119] := by decide +kernel

private def hints5_19_8 : List ℕ := [106794502363799919960377,202733550239217843872057,202734840979751872930105,42507112962041678569785,0]

private theorem v5_19_8 : prune 5 [19] [120,121,122,123,124] hints5_19_8 = [124] := by decide +kernel

private def hints5_19_9 : List ℕ := [37400519925193884737849,224578476249510484287801,0,42872806450417931559225,0]

private theorem v5_19_9 : prune 5 [19] [125,129,132,133,134] hints5_19_9 = [132,134] := by decide +kernel

private def hints5_19_10 : List ℕ := [0,224571942249093644329273,224574565491856170721593,0,21462530902361356280121]

private theorem v5_19_10 : prune 5 [19] [135,138,141,145,146] hints5_19_10 = [135,145] := by decide +kernel

private def g5_19 : Guide := .node (hints5_19_0 ++ hints5_19_1 ++ hints5_19_2 ++ hints5_19_3 ++ hints5_19_4 ++ hints5_19_5 ++ hints5_19_6 ++ hints5_19_7 ++ hints5_19_8 ++ hints5_19_9 ++ hints5_19_10) [(24,g5_19_24), (29,g5_19_29), (74,g5_19_74), (119,g5_19_119), (124,g5_19_124), (132,g5_19_132), (134,g5_19_134), (135,g5_19_135)]

private theorem p5_19 : sweep 5 (fun _ => false) 3 g5_19 [20,24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [19] = true := by
  apply node_checked (good := [24,29,74,119,124,132,134,135,145]) (join_pruning (by decide) v5_19_0 (join_pruning (by decide) v5_19_1 (join_pruning (by decide) v5_19_2 (join_pruning (by decide) v5_19_3 (join_pruning (by decide) v5_19_4 (join_pruning (by decide) v5_19_5 (join_pruning (by decide) v5_19_6 (join_pruning (by decide) v5_19_7 (join_pruning (by decide) v5_19_8 (join_pruning (by decide) v5_19_9 v5_19_10))))))))))
  exact (check_cons p5_19_24 (check_cons p5_19_29 (check_cons p5_19_74 (check_cons p5_19_119 (check_cons p5_19_124 (check_cons p5_19_132 (check_cons p5_19_134 (check_cons p5_19_135 (check_cons rfl rfl)))))))))

private def hints5_20_29_0 : List ℕ := [143077081518310965249334,0,103864527949853420553526,23621862265748515849526,136773519377587752273206]

private theorem v5_20_29_0 : prune 5 [29,20] [30,40,41,52,57] hints5_20_29_0 = [40] := by decide +kernel

private def hints5_20_29_1 : List ℕ := [163920038795628724749622,7830778302439322420534,40436259447522440381750,35027296683462026200374,13740411547946799727926]

private theorem v5_20_29_1 : prune 5 [29,20] [63,65,74,79,80] hints5_20_29_1 = [] := by decide +kernel

private def hints5_20_29_2 : List ℕ := [24836902727419002750262,79590221341509107189046,68077844447194582222134,15026626090724931274038,101349561099533262914870]

private theorem v5_20_29_2 : prune 5 [29,20] [89,99,105,117,119] hints5_20_29_2 = [] := by decide +kernel

private def hints5_20_29_3 : List ℕ := [20526385926872762025270,36920821635991069132086,10081281079392159270198,31988555885288567211318,21120658415702435824950]

private theorem v5_20_29_3 : prune 5 [29,20] [121,124,125,132,134] hints5_20_29_3 = [] := by decide +kernel

private def hints5_20_29_4 : List ℕ := [26549229852540421145910,10484903492508744025398,10705642924644681516342,21445570610819080258870]

private theorem v5_20_29_4 : prune 5 [29,20] [135,138,145,146] hints5_20_29_4 = [] := by decide +kernel

private def g5_20_29 : Guide := .node (hints5_20_29_0 ++ hints5_20_29_1 ++ hints5_20_29_2 ++ hints5_20_29_3 ++ hints5_20_29_4) []

private theorem p5_20_29 : sweep 5 (fun _ => false) 2 g5_20_29 [30,40,41,52,57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [29,20] = true := by
  apply node_checked (good := [40]) (join_pruning (by decide) v5_20_29_0 (join_pruning (by decide) v5_20_29_1 (join_pruning (by decide) v5_20_29_2 (join_pruning (by decide) v5_20_29_3 v5_20_29_4))))
  exact (check_cons rfl rfl)

private def hints5_20_30_0 : List ℕ := [207580230419149009257938,143086463480646202835112,214066183209866811162792,9602016968823929439118603952296,143092956806052074504360]

private theorem v5_20_30_0 : prune 5 [30,20] [40,41,52,57,63] hints5_20_30_0 = [] := by decide +kernel

private def hints5_20_30_1 : List ℕ := [143075888002935642669224,143077883102518370123944,19188889629710111752360,214077563656642422964838,214059050079803102740648]

private theorem v5_20_30_1 : prune 5 [30,20] [65,74,79,80,89] hints5_20_30_1 = [] := by decide +kernel

private def hints5_20_30_2 : List ℕ := [79590222331168153944232,122393166158783039684776,15033115975248891101352,101349562089192309670056,20530246030271732793512]

private theorem v5_20_30_2 : prune 5 [30,20] [99,105,117,119,121] hints5_20_30_2 = [] := by decide +kernel

private def hints5_20_30_3 : List ℕ := [36910956443381535359144,69250308867496430026920,31988556874947613966504,48037899773312680607912,26543885722001930207400]

private theorem v5_20_30_3 : prune 5 [30,20] [124,125,132,134,135] hints5_20_30_3 = [] := by decide +kernel

private def hints5_20_30_4 : List ℕ := [16013055010366565138600,10705643914303728271528,21442308026216271593640]

private theorem v5_20_30_4 : prune 5 [30,20] [138,145,146] hints5_20_30_4 = [] := by decide +kernel

private def g5_20_30 : Guide := .node (hints5_20_30_0 ++ hints5_20_30_1 ++ hints5_20_30_2 ++ hints5_20_30_3 ++ hints5_20_30_4) []

private theorem p5_20_30 : sweep 5 (fun _ => false) 2 g5_20_30 [40,41,52,57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [30,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_30_0 (join_pruning (by decide) v5_20_30_1 (join_pruning (by decide) v5_20_30_2 (join_pruning (by decide) v5_20_30_3 v5_20_30_4))))
  exact rfl

private def hints5_20_40_0 : List ℕ := [110727406603607590969512,165750887152252234606348,207571021453523795691994,207582774087740669395112,207565705284624237559976]

private theorem v5_20_40_0 : prune 5 [40,20] [41,52,57,63,65] hints5_20_40_0 = [] := by decide +kernel

private def hints5_20_40_1 : List ℕ := [40436258978031711097774,35027296683462761977485,207563792280529105390500,160563492266045405495464,79604592524281456197800]

private theorem v5_20_40_1 : prune 5 [40,20] [74,79,80,89,99] hints5_20_40_1 = [] := by decide +kernel

private def hints5_20_40_2 : List ℕ := [122401038450931685753000,207564598622322590318760,101371749576882634195112,20538118322420378861736,36918828735530181427368]

private theorem v5_20_40_2 : prune 5 [40,20] [105,117,119,121,124] hints5_20_40_2 = [] := by decide +kernel

private def hints5_20_40_3 : List ℕ := [69250309828469595144360,31988557835920779083944,21128414618213468176552,26551758014150576275624,10484905443140955898024]

private theorem v5_20_40_3 : prune 5 [40,20] [125,132,134,135,138] hints5_20_40_3 = [] := by decide +kernel

private def hints5_20_40_4 : List ℕ := [10705644875276893388968,21460457532714577133736]

private theorem v5_20_40_4 : prune 5 [40,20] [145,146] hints5_20_40_4 = [] := by decide +kernel

private def g5_20_40 : Guide := .node (hints5_20_40_0 ++ hints5_20_40_1 ++ hints5_20_40_2 ++ hints5_20_40_3 ++ hints5_20_40_4) []

private theorem p5_20_40 : sweep 5 (fun _ => false) 2 g5_20_40 [41,52,57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [40,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_40_0 (join_pruning (by decide) v5_20_40_1 (join_pruning (by decide) v5_20_40_2 (join_pruning (by decide) v5_20_40_3 v5_20_40_4))))
  exact rfl

private def hints5_20_41_0 : List ℕ := [110727523781408386850984,67642459844682553035097,18604366699541071989985,24092403750030359797928,8163509553821465776924]

private theorem v5_20_41_0 : prune 5 [41,20] [52,57,63,65,74] hints5_20_41_0 = [] := by decide +kernel

private def hints5_20_41_1 : List ℕ := [19087270407718125021970,110719034496110793466024,160563492566761840451752,89849160168091938070696,68078534305230089425577]

private theorem v5_20_41_1 : prune 5 [41,20] [79,80,89,99,105] hints5_20_41_1 = [] := by decide +kernel

private def hints5_20_41_2 : List ℕ := [15029166205125996716200,110727406603646572760881,20522828083206865360673,110744691503187923181736,10085438793371836883112]

private theorem v5_20_41_2 : prune 5 [41,20] [117,119,121,124,125] hints5_20_41_2 = [] := by decide +kernel

private def hints5_20_41_3 : List ℕ := [15582568527337283264680,21116591749450148749480,26539934507120756924584,58600375707227957633192,53509074342884121387176]

private theorem v5_20_41_3 : prune 5 [41,20] [132,134,135,138,145] hints5_20_41_3 = [] := by decide +kernel

private def hints5_20_41_4 : List ℕ := [110727406603646572762213]

private theorem v5_20_41_4 : prune 5 [41,20] [146] hints5_20_41_4 = [] := by decide +kernel

private def g5_20_41 : Guide := .node (hints5_20_41_0 ++ hints5_20_41_1 ++ hints5_20_41_2 ++ hints5_20_41_3 ++ hints5_20_41_4) []

private theorem p5_20_41 : sweep 5 (fun _ => false) 2 g5_20_41 [52,57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [41,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_41_0 (join_pruning (by decide) v5_20_41_1 (join_pruning (by decide) v5_20_41_2 (join_pruning (by decide) v5_20_41_3 v5_20_41_4))))
  exact rfl

private def hints5_20_52_0 : List ℕ := [137694753218467277988301,163927932986203065008296,165728489962945499259341,106484771539349777137832,165727238130014269718696]

private theorem v5_20_52_0 : prune 5 [52,20] [57,63,65,74,79] hints5_20_52_0 = [] := by decide +kernel

private def hints5_20_52_1 : List ℕ := [13740411548055381848164,160580690957192776630440,90435654954562567258280,122384010567143771062440,15026626189133583990952]

private theorem v5_20_52_1 : prune 5 [52,20] [80,89,99,105,117] hints5_20_52_1 = [] := by decide +kernel

private def hints5_20_52_2 : List ℕ := [101349561197941915631784,20526386025281414742184,36920821734399721849000,69250307976246035988648,31988555983697219928232]

private theorem v5_20_52_2 : prune 5 [52,20] [119,121,124,125,132] hints5_20_52_2 = [] := by decide +kernel

private def hints5_20_52_3 : List ℕ := [21113240198864900003775,165728789630895123579048,10484903590917396742312,10705643023053334233256,21445570709227732975784]

private theorem v5_20_52_3 : prune 5 [52,20] [134,135,138,145,146] hints5_20_52_3 = [] := by decide +kernel

private def g5_20_52 : Guide := .node (hints5_20_52_0 ++ hints5_20_52_1 ++ hints5_20_52_2 ++ hints5_20_52_3) []

private theorem p5_20_52 : sweep 5 (fun _ => false) 2 g5_20_52 [57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [52,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_52_0 (join_pruning (by decide) v5_20_52_1 (join_pruning (by decide) v5_20_52_2 v5_20_52_3)))
  exact rfl

private def hints5_20_57_0 : List ℕ := [163934463825205601378805,136765116468007483941513,106491302239817414459560,13851753421048220205224,67627439872182530149719]

private theorem v5_20_57_0 : prune 5 [57,20] [63,65,74,79,80] hints5_20_57_0 = [] := by decide +kernel

private def hints5_20_57_1 : List ℕ := [160568717553742737817768,89843900775166742170696,122387956517659496222209,58551799662953653059752,101349560965051004993704]

private theorem v5_20_57_1 : prune 5 [57,20] [89,99,105,117,119] hints5_20_57_1 = [] := by decide +kernel

private def hints5_20_57_2 : List ℕ := [31398863422797671284904,36901746582252897419432,69250307743355125350568,31988555750696973307565,48037898634877724770472]

private theorem v5_20_57_2 : prune 5 [57,20] [121,124,125,132,134] hints5_20_57_2 = [] := by decide +kernel

private def hints5_20_57_3 : List ℕ := [26549229718058163224744,10484903358026486104232,10705642790162423595176,58912051604346273775784]

private theorem v5_20_57_3 : prune 5 [57,20] [135,138,145,146] hints5_20_57_3 = [] := by decide +kernel

private def g5_20_57 : Guide := .node (hints5_20_57_0 ++ hints5_20_57_1 ++ hints5_20_57_2 ++ hints5_20_57_3) []

private theorem p5_20_57 : sweep 5 (fun _ => false) 2 g5_20_57 [63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [57,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_57_0 (join_pruning (by decide) v5_20_57_1 (join_pruning (by decide) v5_20_57_2 v5_20_57_3)))
  exact rfl

private def hints5_20_63_0 : List ℕ := [163922051904632563474643,208431324159444796031144,19188888030010365165736,163919443455360312262824,163925352177971951374099]

private theorem v5_20_63_0 : prune 5 [63,20] [65,74,79,80,89] hints5_20_63_0 = [] := by decide +kernel

private def hints5_20_63_1 : List ℕ := [79590222641674573824168,122395709955349958735965,58551801097601377616040,101349562399698729549992,20526387227038228660392]

private theorem v5_20_63_1 : prune 5 [63,20] [99,105,117,119,121] hints5_20_63_1 = [] := by decide +kernel

private def hints5_20_63_2 : List ℕ := [36913500977065384722600,69250309178002849906856,208413217506412185501864,21120659715867902460072,26549229558414027505832]

private theorem v5_20_63_2 : prune 5 [63,20] [124,125,132,134,135] hints5_20_63_2 = [] := by decide +kernel

private def hints5_20_63_3 : List ℕ := [208418468703577699500200,208417847206829122371752,58912053038993998332072]

private theorem v5_20_63_3 : prune 5 [63,20] [138,145,146] hints5_20_63_3 = [] := by decide +kernel

private def g5_20_63 : Guide := .node (hints5_20_63_0 ++ hints5_20_63_1 ++ hints5_20_63_2 ++ hints5_20_63_3) []

private theorem p5_20_63 : sweep 5 (fun _ => false) 2 g5_20_63 [65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [63,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_63_0 (join_pruning (by decide) v5_20_63_1 (join_pruning (by decide) v5_20_63_2 v5_20_63_3)))
  exact rfl

private def hints5_20_65_0 : List ℕ := [106477547760695891002732,24092404400391479167065,13727318558183736459432,160561416323092824990945,90435654072725235108356]

private theorem v5_20_65_0 : prune 5 [65,20] [74,79,80,89,99] hints5_20_65_0 = [] := by decide +kernel

private def hints5_20_65_1 : List ℕ := [74871826905391069118632,58551799014007247192232,25791489182290312235689,20515720377209380474965,36920820852562405343400]

private theorem v5_20_65_1 : prune 5 [65,20] [105,117,119,121,124] hints5_20_65_1 = [] := by decide +kernel

private def hints5_20_65_2 : List ℕ := [69250307094408719483048,31988555101859903422632,21120657632273772036264,0,10484902709080080236712]

private theorem v5_20_65_2 : prune 5 [65,20] [125,132,134,135,138] hints5_20_65_2 = [135] := by decide +kernel

private def hints5_20_65_3 : List ℕ := [10705642141216017727656,58912050955399867908264]

private theorem v5_20_65_3 : prune 5 [65,20] [145,146] hints5_20_65_3 = [] := by decide +kernel

private def g5_20_65 : Guide := .node (hints5_20_65_0 ++ hints5_20_65_1 ++ hints5_20_65_2 ++ hints5_20_65_3) []

private theorem p5_20_65 : sweep 5 (fun _ => false) 2 g5_20_65 [74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [65,20] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_20_65_0 (join_pruning (by decide) v5_20_65_1 (join_pruning (by decide) v5_20_65_2 v5_20_65_3)))
  exact (check_cons rfl rfl)

private def hints5_20_74_0 : List ℕ := [19188889629710110491428,106479544695913281028466,160563492265920796278952,106484321660394990190760,106489545835962739966120]

private theorem v5_20_74_0 : prune 5 [74,20] [79,80,89,99,105] hints5_20_74_0 = [] := by decide +kernel

private def hints5_20_74_1 : List ℕ := [15026625550838697017512,106479061456030221451432,31398863017393694949544,36920821096104834875560,106475836878697024176296]

private theorem v5_20_74_1 : prune 5 [74,20] [117,119,121,124,125] hints5_20_74_1 = [] := by decide +kernel

private def hints5_20_74_2 : List ℕ := [106476507915041502380200,106492189448944006447272,26834563874245499404456,106481759112207016378536,53508555804829511041192]

private theorem v5_20_74_2 : prune 5 [74,20] [132,134,135,138,145] hints5_20_74_2 = [] := by decide +kernel

private def hints5_20_74_3 : List ℕ := [106504650909112940609704]

private theorem v5_20_74_3 : prune 5 [74,20] [146] hints5_20_74_3 = [] := by decide +kernel

private def g5_20_74 : Guide := .node (hints5_20_74_0 ++ hints5_20_74_1 ++ hints5_20_74_2 ++ hints5_20_74_3) []

private theorem p5_20_74 : sweep 5 (fun _ => false) 2 g5_20_74 [79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [74,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_74_0 (join_pruning (by decide) v5_20_74_1 (join_pruning (by decide) v5_20_74_2 v5_20_74_3)))
  exact rfl

private def hints5_20_79_0 : List ℕ := [19188889709974459318498,160562802811321563988136,90428281843077848744104,68070828025741872185512,15017992069753201737896]

private theorem v5_20_79_0 : prune 5 [79,20] [80,89,99,105,117] hints5_20_79_0 = [] := by decide +kernel

private def hints5_20_79_1 : List ℕ := [36490002171551119818920,19188889629710110492775,19211946704743839285416,10074264657999041904808,15571394391964488286376]

private theorem v5_20_79_1 : prune 5 [79,20] [119,121,124,125,132] hints5_20_79_1 = [] := by decide +kernel

private def hints5_20_79_2 : List ℕ := [21105417614077353771176,26528760371747961946280,58589201571855162654888,53497900207511326408872,85632128383913365323944]

private theorem v5_20_79_2 : prune 5 [79,20] [134,135,138,145,146] hints5_20_79_2 = [] := by decide +kernel

private def g5_20_79 : Guide := .node (hints5_20_79_0 ++ hints5_20_79_1 ++ hints5_20_79_2) []

private theorem p5_20_79 : sweep 5 (fun _ => false) 2 g5_20_79 [80,89,99,105,117,119,121,124,125,132,134,135,138,145,146] [79,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_79_0 (join_pruning (by decide) v5_20_79_1 v5_20_79_2))
  exact rfl

private def hints5_20_80_0 : List ℕ := [160563491544865244954792,13740411547917224610598,122384009531049751330984,15026625153039564259496,101349560161847895900328]

private theorem v5_20_80_0 : prune 5 [80,20] [89,99,105,117,119] hints5_20_80_0 = [] := by decide +kernel

private def hints5_20_80_1 : List ℕ := [20526384989187395010728,36920820698305702117544,69250306940152016257192,31988554947603200196776,48037897831674615677096]

private theorem v5_20_80_1 : prune 5 [80,20] [121,124,125,132,134] hints5_20_80_1 = [] := by decide +kernel

private def hints5_20_80_2 : List ℕ := [26549228914855054131368,10484902554823377010856,10705641986959314501800,21445569673133713244328]

private theorem v5_20_80_2 : prune 5 [80,20] [135,138,145,146] hints5_20_80_2 = [] := by decide +kernel

private def g5_20_80 : Guide := .node (hints5_20_80_0 ++ hints5_20_80_1 ++ hints5_20_80_2) []

private theorem p5_20_80 : sweep 5 (fun _ => false) 2 g5_20_80 [89,99,105,117,119,121,124,125,132,134,135,138,145,146] [80,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_80_0 (join_pruning (by decide) v5_20_80_1 v5_20_80_2))
  exact rfl

private def hints5_20_89_0 : List ℕ := [160571499110353313448104,74871826905489853366440,15018681524477039546449,160564914847698097782952,31398862784945165942952]

private theorem v5_20_89_0 : prune 5 [89,20] [99,105,117,119,121] hints5_20_89_0 = [] := by decide +kernel

private def hints5_20_89_1 : List ℕ := [36896522406549386412200,24836902727389426493257,31988555112953803948200,48037897997025219428520,26529449826471799754126]

private theorem v5_20_89_1 : prune 5 [89,20] [124,125,132,134,135] hints5_20_89_1 = [] := by decide +kernel

private def hints5_20_89_2 : List ℕ := [10484902720173980762280,10705642152309918253224,85632817838637203131221]

private theorem v5_20_89_2 : prune 5 [89,20] [138,145,146] hints5_20_89_2 = [] := by decide +kernel

private def g5_20_89 : Guide := .node (hints5_20_89_0 ++ hints5_20_89_1 ++ hints5_20_89_2) []

private theorem p5_20_89 : sweep 5 (fun _ => false) 2 g5_20_89 [99,105,117,119,121,124,125,132,134,135,138,145,146] [89,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_89_0 (join_pruning (by decide) v5_20_89_1 v5_20_89_2))
  exact rfl

private def hints5_20_99_125_0 : List ℕ := [37375716767106144125096]

private theorem v5_20_99_125_0 : prune 5 [125,99,20] [145] hints5_20_99_125_0 = [] := by decide +kernel

private def g5_20_99_125 : Guide := .node (hints5_20_99_125_0) []

private theorem p5_20_99_125 : sweep 5 (fun _ => false) 1 g5_20_99_125 [145] [125,99,20] = true := by
  apply node_checked (good := []) v5_20_99_125_0
  exact rfl

private def hints5_20_99_0 : List ℕ := [74866603054304459031509,58560933294941136029079,745674482058078180274847912,79583087836124057682088,128467630515171279225000]

private theorem v5_20_99_0 : prune 5 [99,20] [105,117,119,121,124] hints5_20_99_0 = [] := by decide +kernel

private def hints5_20_99_1 : List ℕ := [0,15578767601401960141621,21112790823637382054056,26832605392023587111080,58596574781292636911265]

private theorem v5_20_99_1 : prune 5 [99,20] [125,132,134,135,138] hints5_20_99_1 = [125] := by decide +kernel

private def hints5_20_99_2 : List ℕ := [0,58891722686780233990312]

private theorem v5_20_99_2 : prune 5 [99,20] [145,146] hints5_20_99_2 = [145] := by decide +kernel

private def g5_20_99 : Guide := .node (hints5_20_99_0 ++ hints5_20_99_1 ++ hints5_20_99_2) [(125,g5_20_99_125)]

private theorem p5_20_99 : sweep 5 (fun _ => false) 2 g5_20_99 [105,117,119,121,124,125,132,134,135,138,145,146] [99,20] = true := by
  apply node_checked (good := [125,145]) (join_pruning (by decide) v5_20_99_0 (join_pruning (by decide) v5_20_99_1 v5_20_99_2))
  exact (check_cons p5_20_99_125 (check_cons rfl rfl))

private def hints5_20_105_0 : List ℕ := [122377534489931877254977,122380155259459565061237,122379533054060123111592,128467630343647465291944,74865342531277802422440]

private theorem v5_20_105_0 : prune 5 [105,20] [117,119,121,124,125] hints5_20_105_0 = [] := by decide +kernel

private def hints5_20_105_1 : List ℕ := [74858789793819978350760,21118015806658245279912,26688933155185029791912,10484903364514219886277,74859501362561102889128]

private theorem v5_20_105_1 : prune 5 [105,20] [132,134,135,138,145] hints5_20_105_1 = [] := by decide +kernel

private def hints5_20_105_2 : List ℕ := [58896949190789744023499]

private theorem v5_20_105_2 : prune 5 [105,20] [146] hints5_20_105_2 = [] := by decide +kernel

private def g5_20_105 : Guide := .node (hints5_20_105_0 ++ hints5_20_105_1 ++ hints5_20_105_2) []

private theorem p5_20_105 : sweep 5 (fun _ => false) 2 g5_20_105 [117,119,121,124,125,132,134,135,138,145,146] [105,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_105_0 (join_pruning (by decide) v5_20_105_1 v5_20_105_2))
  exact rfl

private def hints5_20_117_0 : List ℕ := [58560942104649876439449,58553820995188515127464,36895322452629662187688,37374333199948001296552,58551866432911044755624]

private theorem v5_20_117_0 : prune 5 [117,20] [119,121,124,125,132] hints5_20_117_0 = [] := by decide +kernel

private def hints5_20_117_1 : List ℕ := [58551800801412715364520,58551801439655107560864,58557117630076558753960,10705642006125404733608,58557153659157716648104]

private theorem v5_20_117_1 : prune 5 [117,20] [134,135,138,145,146] hints5_20_117_1 = [] := by decide +kernel

private def g5_20_117 : Guide := .node (hints5_20_117_0 ++ hints5_20_117_1) []

private theorem p5_20_117 : sweep 5 (fun _ => false) 2 g5_20_117 [119,121,124,125,132,134,135,138,145,146] [117,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_117_0 v5_20_117_1)
  exact rfl

private def hints5_20_119_0 : List ℕ := [53278052350636281020584,128467629713627302576296,101347641808077316228073,26714790271671702110376,48037898170897038295208]

private theorem v5_20_119_0 : prune 5 [119,20] [121,124,125,132,134] hints5_20_119_0 = [] := by decide +kernel

private def hints5_20_119_1 : List ℕ := [218539871464123009846281495,16013053751352684167336,10705642326059180691275,58885158766980908778923]

private theorem v5_20_119_1 : prune 5 [119,20] [135,138,145,146] hints5_20_119_1 = [] := by decide +kernel

private def g5_20_119 : Guide := .node (hints5_20_119_0 ++ hints5_20_119_1) []

private theorem p5_20_119 : sweep 5 (fun _ => false) 2 g5_20_119 [121,124,125,132,134,135,138,145,146] [119,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_119_0 v5_20_119_1)
  exact rfl

private def hints5_20_121_0 : List ℕ := [111482561181895482581551,37376936362485429289128,26567144335291632042152,31398864075798242199536,20535591284481517987957]

private theorem v5_20_121_0 : prune 5 [121,20] [124,125,132,134,135] hints5_20_121_0 = [] := by decide +kernel

private def hints5_20_121_1 : List ℕ := [10481583503016903033000,21402055994652957589672,21438949483045324046504]

private theorem v5_20_121_1 : prune 5 [121,20] [138,145,146] hints5_20_121_1 = [] := by decide +kernel

private def g5_20_121 : Guide := .node (hints5_20_121_0 ++ hints5_20_121_1) []

private theorem p5_20_121 : sweep 5 (fun _ => false) 2 g5_20_121 [124,125,132,134,135,138,145,146] [121,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_121_0 v5_20_121_1)
  exact rfl

private def hints5_20_124_0 : List ℕ := [69253584188940515344656,36920821635961476187404,21107580966605095682216,26530924362542203781288,16013053751693597196456]

private theorem v5_20_124_0 : prune 5 [124,20] [125,132,134,135,138] hints5_20_124_0 = [] := by decide +kernel

private def hints5_20_124_1 : List ℕ := [128465738367260306948264,58886514350736594419880]

private theorem v5_20_124_1 : prune 5 [124,20] [145,146] hints5_20_124_1 = [] := by decide +kernel

private def g5_20_124 : Guide := .node (hints5_20_124_0 ++ hints5_20_124_1) []

private theorem p5_20_124 : sweep 5 (fun _ => false) 2 g5_20_124 [125,132,134,135,138,145,146] [124,20] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_20_124_0 v5_20_124_1)
  exact rfl

private def hints5_20_125_138_0 : List ℕ := [131237707035809620722696360]

private theorem v5_20_125_138_0 : prune 5 [138,125,20] [145] hints5_20_125_138_0 = [] := by decide +kernel

private def g5_20_125_138 : Guide := .node (hints5_20_125_138_0) []

private theorem p5_20_125_138 : sweep 5 (fun _ => false) 1 g5_20_125_138 [145] [138,125,20] = true := by
  apply node_checked (good := []) v5_20_125_138_0
  exact rfl

private def hints5_20_125_0 : List ℕ := [26719338825454795949179,69266660448054771393951,37374335760686474658657,0,0]

private theorem v5_20_125_0 : prune 5 [125,20] [132,134,135,138,145] hints5_20_125_0 = [138,145] := by decide +kernel

private def hints5_20_125_1 : List ℕ := [16090123129228292767912]

private theorem v5_20_125_1 : prune 5 [125,20] [146] hints5_20_125_1 = [] := by decide +kernel

private def g5_20_125 : Guide := .node (hints5_20_125_0 ++ hints5_20_125_1) [(138,g5_20_125_138)]

private theorem p5_20_125 : sweep 5 (fun _ => false) 2 g5_20_125 [132,134,135,138,145,146] [125,20] = true := by
  apply node_checked (good := [138,145]) (join_pruning (by decide) v5_20_125_0 v5_20_125_1)
  exact (check_cons p5_20_125_138 (check_cons rfl rfl))

private def hints5_20_132_0 : List ℕ := [48037913284111561458088,26714123739200387006632,130574504442397411171959798,0,26714790272053014675624]

private theorem v5_20_132_0 : prune 5 [132,20] [134,135,138,145,146] hints5_20_132_0 = [145] := by decide +kernel

private def g5_20_132 : Guide := .node (hints5_20_132_0) []

private theorem p5_20_132 : sweep 5 (fun _ => false) 2 g5_20_132 [134,135,138,145,146] [132,20] = true := by
  apply node_checked (good := [145]) v5_20_132_0
  exact (check_cons rfl rfl)

private def hints5_20_134_0 : List ℕ := [26544002815592240578842,21120658415672840536782,10701688419146336026792,48045776569060950344696]

private theorem v5_20_134_0 : prune 5 [134,20] [135,138,145,146] hints5_20_134_0 = [] := by decide +kernel

private def g5_20_134 : Guide := .node (hints5_20_134_0) []

private theorem p5_20_134 : sweep 5 (fun _ => false) 2 g5_20_134 [135,138,145,146] [134,20] = true := by
  apply node_checked (good := []) v5_20_134_0
  exact rfl

private def hints5_20_135_0 : List ℕ := [26533572478855250510107,26680524934696349795174,21438355579640557584552]

private theorem v5_20_135_0 : prune 5 [135,20] [138,145,146] hints5_20_135_0 = [] := by decide +kernel

private def g5_20_135 : Guide := .node (hints5_20_135_0) []

private theorem p5_20_135 : sweep 5 (fun _ => false) 2 g5_20_135 [138,145,146] [135,20] = true := by
  apply node_checked (good := []) v5_20_135_0
  exact rfl

private def hints5_20_138_0 : List ℕ := [0,10521832740479660441768]

private theorem v5_20_138_0 : prune 5 [138,20] [145,146] hints5_20_138_0 = [145] := by decide +kernel

private def g5_20_138 : Guide := .node (hints5_20_138_0) []

private theorem p5_20_138 : sweep 5 (fun _ => false) 2 g5_20_138 [145,146] [138,20] = true := by
  apply node_checked (good := [145]) v5_20_138_0
  exact (check_cons rfl rfl)

private def hints5_20_145_0 : List ℕ := [21442308026216270332196]

private theorem v5_20_145_0 : prune 5 [145,20] [146] hints5_20_145_0 = [] := by decide +kernel

private def g5_20_145 : Guide := .node (hints5_20_145_0) []

private theorem p5_20_145 : sweep 5 (fun _ => false) 2 g5_20_145 [146] [145,20] = true := by
  apply node_checked (good := []) v5_20_145_0
  exact rfl

private def hints5_20_0 : List ℕ := [4457391176077400333462604120380,0,0,192268657174857549194697,202088977882686967071628]

private theorem v5_20_0 : prune 5 [20] [24,29,30,31,38] hints5_20_0 = [29,30] := by decide +kernel

private def hints5_20_1 : List ℕ := [202126538560665594601640,0,0,202309703804024010475256,191526140426727862896523]

private theorem v5_20_1 : prune 5 [20] [39,40,41,44,46] hints5_20_1 = [40,41] := by decide +kernel

private def hints5_20_2 : List ℕ := [171140693155450497482920,0,159277377672172769970647,0,149582900573172224573608]

private theorem v5_20_2 : prune 5 [20] [50,52,54,57,58] hints5_20_2 = [52,57] := by decide +kernel

private def hints5_20_3 : List ℕ := [127877775067257314584620,0,0,203261871987004956459176,62281162152048360800424]

private theorem v5_20_3 : prune 5 [20] [62,63,65,70,71] hints5_20_3 = [63,65] := by decide +kernel

private def hints5_20_4 : List ℕ := [1621360708469665460669104296,0,191372202423196577939624,0,0]

private theorem v5_20_4 : prune 5 [20] [72,74,77,79,80] hints5_20_4 = [74,79,80] := by decide +kernel

private def hints5_20_5 : List ℕ := [85083303237259372072140,0,191890062661758459560397,89594131384474111644900,84938452932360856125608]

private theorem v5_20_5 : prune 5 [20] [86,89,91,92,97] hints5_20_5 = [89] := by decide +kernel

private def hints5_20_6 : List ℕ := [0,74682802307390667822900,208471683480971904358344,213875347707258942505128,0]

private theorem v5_20_6 : prune 5 [20] [99,100,102,103,105] hints5_20_6 = [99,105] := by decide +kernel

private def hints5_20_7 : List ℕ := [20403914594170362380456,96273359304481791262888,0,0,48122142346772761264296]

private theorem v5_20_7 : prune 5 [20] [109,110,117,119,120] hints5_20_7 = [117,119] := by decide +kernel

private def hints5_20_8 : List ℕ := [0,53314288554225833328808,42507112962041684672680,0,0]

private theorem v5_20_8 : prune 5 [20] [121,122,123,124,125] hints5_20_8 = [121,124,125] := by decide +kernel

private def hints5_20_9 : List ℕ := [80177363640512120340648,0,42872806450417937662120,0,0]

private theorem v5_20_9 : prune 5 [20] [129,132,133,134,135] hints5_20_9 = [132,134,135] := by decide +kernel

private def hints5_20_10 : List ℕ := [0,10592333924082435473869,0,0]

private theorem v5_20_10 : prune 5 [20] [138,141,145,146] hints5_20_10 = [138,145,146] := by decide +kernel

private def g5_20 : Guide := .node (hints5_20_0 ++ hints5_20_1 ++ hints5_20_2 ++ hints5_20_3 ++ hints5_20_4 ++ hints5_20_5 ++ hints5_20_6 ++ hints5_20_7 ++ hints5_20_8 ++ hints5_20_9 ++ hints5_20_10) [(29,g5_20_29), (30,g5_20_30), (40,g5_20_40), (41,g5_20_41), (52,g5_20_52), (57,g5_20_57), (63,g5_20_63), (65,g5_20_65), (74,g5_20_74), (79,g5_20_79), (80,g5_20_80), (89,g5_20_89), (99,g5_20_99), (105,g5_20_105), (117,g5_20_117), (119,g5_20_119), (121,g5_20_121), (124,g5_20_124), (125,g5_20_125), (132,g5_20_132), (134,g5_20_134), (135,g5_20_135), (138,g5_20_138), (145,g5_20_145)]

private theorem p5_20 : sweep 5 (fun _ => false) 3 g5_20 [24,29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [20] = true := by
  apply node_checked (good := [29,30,40,41,52,57,63,65,74,79,80,89,99,105,117,119,121,124,125,132,134,135,138,145,146]) (join_pruning (by decide) v5_20_0 (join_pruning (by decide) v5_20_1 (join_pruning (by decide) v5_20_2 (join_pruning (by decide) v5_20_3 (join_pruning (by decide) v5_20_4 (join_pruning (by decide) v5_20_5 (join_pruning (by decide) v5_20_6 (join_pruning (by decide) v5_20_7 (join_pruning (by decide) v5_20_8 (join_pruning (by decide) v5_20_9 v5_20_10))))))))))
  exact (check_cons p5_20_29 (check_cons p5_20_30 (check_cons p5_20_40 (check_cons p5_20_41 (check_cons p5_20_52 (check_cons p5_20_57 (check_cons p5_20_63 (check_cons p5_20_65 (check_cons p5_20_74 (check_cons p5_20_79 (check_cons p5_20_80 (check_cons p5_20_89 (check_cons p5_20_99 (check_cons p5_20_105 (check_cons p5_20_117 (check_cons p5_20_119 (check_cons p5_20_121 (check_cons p5_20_124 (check_cons p5_20_125 (check_cons p5_20_132 (check_cons p5_20_134 (check_cons p5_20_135 (check_cons p5_20_138 (check_cons p5_20_145 (check_cons rfl rfl)))))))))))))))))))))))))

private def hints5_24_0 : List ℕ := [147512190563627331560463,143084971825928106795328,192263991445623737492502,192534888836281352397839,198032023073846426149903]

private theorem v5_24_0 : prune 5 [24] [29,30,31,38,39] hints5_24_0 = [] := by decide +kernel

private def hints5_24_1 : List ℕ := [207574789021363432129720,110729383767956369253391,176375568049309549405199,191520970934173295780879,235053862681417156257679]

private theorem v5_24_1 : prune 5 [24] [40,41,44,46,50] hints5_24_1 = [] := by decide +kernel

private def hints5_24_2 : List ℕ := [165737574593559228933135,171279015487800199160847,67631980209594351035407,136803316325532338299919,127882315967659217593359]

private theorem v5_24_2 : prune 5 [24] [52,54,57,58,62] hints5_24_2 = [] := by decide +kernel

private def hints5_24_3 : List ℕ := [35095855306045396427791,24092403991275040482319,128170253609835150255119,29379243048860327945231,18821228857814026626063]

private theorem v5_24_3 : prune 5 [24] [63,65,70,71,72] hints5_24_3 = [] := by decide +kernel

private def hints5_24_4 : List ℕ := [106475603556858544333839,24387601436050294383631,19188889220593671808015,176500124104203735213071,121681643559115602338831]

private theorem v5_24_4 : prune 5 [24] [74,77,79,80,86] hints5_24_4 = [] := by decide +kernel

private def hints5_24_5 : List ℕ := [24836903052874911917071,46160042165390470882319,144414106961812697457679,67793366702241172759567,79590221666965016355855]

private theorem v5_24_5 : prune 5 [24] [89,91,92,97,99] hints5_24_5 = [] := by decide +kernel

private def hints5_24_6 : List ℕ := [100667437218228382016527,80231890038273137255439,25647969820566946653199,122384010794191027512335,46841837609378462901263]

private theorem v5_24_6 : prune 5 [24] [100,102,103,105,109] hints5_24_6 = [] := by decide +kernel

private def hints5_24_7 : List ℕ := [95629084674703540691983,15026626416180840440847,101349561424989172081679,106772908686259407627279,20526386252328671192079]

private theorem v5_24_7 : prune 5 [24] [110,117,119,120,121] hints5_24_7 = [] := by decide +kernel

private def hints5_24_8 : List ℕ := [41972608742660265813007,31480496129581555983375,128467630796830051476495,69250308203293292438543,10121152579661565600783]

private theorem v5_24_8 : prune 5 [24] [122,123,124,125,129] hints5_24_8 = [] := by decide +kernel

private def hints5_24_9 : List ℕ := [31988556210744476378127,111919446700032943006735,21120658741158344991759,26549230177996330312719,10497964256884027630607]

private theorem v5_24_9 : prune 5 [24] [132,133,134,135,138] hints5_24_9 = [] := by decide +kernel

private def hints5_24_10 : List ℕ := [10592332683475949003791,10705643250100590683151,58912052064284440863759]

private theorem v5_24_10 : prune 5 [24] [141,145,146] hints5_24_10 = [] := by decide +kernel

private def g5_24 : Guide := .node (hints5_24_0 ++ hints5_24_1 ++ hints5_24_2 ++ hints5_24_3 ++ hints5_24_4 ++ hints5_24_5 ++ hints5_24_6 ++ hints5_24_7 ++ hints5_24_8 ++ hints5_24_9 ++ hints5_24_10) []

private theorem p5_24 : sweep 5 (fun _ => false) 3 g5_24 [29,30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [24] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_24_0 (join_pruning (by decide) v5_24_1 (join_pruning (by decide) v5_24_2 (join_pruning (by decide) v5_24_3 (join_pruning (by decide) v5_24_4 (join_pruning (by decide) v5_24_5 (join_pruning (by decide) v5_24_6 (join_pruning (by decide) v5_24_7 (join_pruning (by decide) v5_24_8 (join_pruning (by decide) v5_24_9 v5_24_10))))))))))
  exact rfl

private def hints5_29_40_0 : List ℕ := [13737088706180117472131,207567219045975487980419,26551755898062065410947]

private theorem v5_29_40_0 : prune 5 [40,29] [80,119,135] hints5_29_40_0 = [] := by decide +kernel

private def g5_29_40 : Guide := .node (hints5_29_40_0) []

private theorem p5_29_40 : sweep 5 (fun _ => false) 2 g5_29_40 [80,119,135] [40,29] = true := by
  apply node_checked (good := []) v5_29_40_0
  exact rfl

private def hints5_29_80_0 : List ℕ := [36489336668508694291331,26528094868705536418691]

private theorem v5_29_80_0 : prune 5 [80,29] [119,135] hints5_29_80_0 = [] := by decide +kernel

private def g5_29_80 : Guide := .node (hints5_29_80_0) []

private theorem p5_29_80 : sweep 5 (fun _ => false) 2 g5_29_80 [119,135] [80,29] = true := by
  apply node_checked (good := []) v5_29_80_0
  exact rfl

private def hints5_29_119_0 : List ℕ := [36505666720559772230927]

private theorem v5_29_119_0 : prune 5 [119,29] [135] hints5_29_119_0 = [] := by decide +kernel

private def g5_29_119 : Guide := .node (hints5_29_119_0) []

private theorem p5_29_119 : sweep 5 (fun _ => false) 2 g5_29_119 [135] [119,29] = true := by
  apply node_checked (good := []) v5_29_119_0
  exact rfl

private def hints5_29_0 : List ℕ := [214074024127352841716611,192268658627862232450505,191236956010816362816387,202126538156645001503619,0]

private theorem v5_29_0 : prune 5 [29] [30,31,38,39,40] hints5_29_0 = [40] := by decide +kernel

private def hints5_29_1 : List ℕ := [147512876399545898001005,202305002221013486576515,147512290934274061542275,147512875436874140525443,165728432286315471465810]

private theorem v5_29_1 : prune 5 [29] [41,44,46,50,52] hints5_29_1 = [] := by decide +kernel

private def hints5_29_2 : List ℕ := [171277579167194206217091,147516862008652289044529,149584206617084280218499,40521759339926466110339,84245839109134356358019]

private theorem v5_29_2 : prune 5 [29] [54,57,58,62,63] hints5_29_2 = [] := by decide +kernel

private def hints5_29_3 : List ℕ := [147503108015390299550957,128172266802531061769091,40584482327489334256515,192491333336892760171395,106492612306447180276611]

private theorem v5_29_3 : prune 5 [29] [65,70,71,72,74] hints5_29_3 = [] := by decide +kernel

private def hints5_29_4 : List ℕ := [147503142615520199353219,7607192267350668118127876511523425,0,121681643559115406994201,160563493538230287770499]

private theorem v5_29_4 : prune 5 [29] [77,79,80,86,89] hints5_29_4 = [80] := by decide +kernel

private def hints5_29_5 : List ℕ := [133524565922720646996867,89595396164933357708163,84937085026096437306243,91025951722192295994243,85051778197836075410307]

private theorem v5_29_5 : prune 5 [29] [91,92,97,99,100] hints5_29_5 = [] := by decide +kernel

private def hints5_29_6 : List ℕ := [208466216111074209211267,25658981205218555884929,74865198790390748050965,46835844780223187690371,9541219635608127827897]

private theorem v5_29_6 : prune 5 [29] [102,103,105,109,110] hints5_29_6 = [] := by decide +kernel

private def hints5_29_7 : List ℕ := [15026627146404607075203,0,25843450269532810945411,20526386982552437826435,26199500433287199630211]

private theorem v5_29_7 : prune 5 [29] [117,119,120,121,122] hints5_29_7 = [119] := by decide +kernel

private def hints5_29_8 : List ℕ := [31480496859805322617731,128467632665598108672899,10089929207007694320285,10121153309885332235139,31988556940968243012483]

private theorem v5_29_8 : prune 5 [29] [123,124,125,129,132] hints5_29_8 = [] := by decide +kernel

private def hints5_29_9 : List ℕ := [111919447430256709641091,48037899825039658492803,0,10484904548188419826563,31971947665542500623235]

private theorem v5_29_9 : prune 5 [29] [133,134,135,138,141] hints5_29_9 = [135] := by decide +kernel

private def hints5_29_10 : List ℕ := [10705643980324357317507,21445571666498756060035]

private theorem v5_29_10 : prune 5 [29] [145,146] hints5_29_10 = [] := by decide +kernel

private def g5_29 : Guide := .node (hints5_29_0 ++ hints5_29_1 ++ hints5_29_2 ++ hints5_29_3 ++ hints5_29_4 ++ hints5_29_5 ++ hints5_29_6 ++ hints5_29_7 ++ hints5_29_8 ++ hints5_29_9 ++ hints5_29_10) [(40,g5_29_40), (80,g5_29_80), (119,g5_29_119)]

private theorem p5_29 : sweep 5 (fun _ => false) 3 g5_29 [30,31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [29] = true := by
  apply node_checked (good := [40,80,119,135]) (join_pruning (by decide) v5_29_0 (join_pruning (by decide) v5_29_1 (join_pruning (by decide) v5_29_2 (join_pruning (by decide) v5_29_3 (join_pruning (by decide) v5_29_4 (join_pruning (by decide) v5_29_5 (join_pruning (by decide) v5_29_6 (join_pruning (by decide) v5_29_7 (join_pruning (by decide) v5_29_8 (join_pruning (by decide) v5_29_9 v5_29_10))))))))))
  exact (check_cons p5_29_40 (check_cons p5_29_80 (check_cons p5_29_119 (check_cons rfl rfl))))

private def hints5_30_38_0 : List ℕ := [202088977408837366153834,191227206204196596441706]

private theorem v5_30_38_0 : prune 5 [38,30] [40,57] hints5_30_38_0 = [] := by decide +kernel

private def g5_30_38 : Guide := .node (hints5_30_38_0) []

private theorem p5_30_38 : sweep 5 (fun _ => false) 2 g5_30_38 [40,57] [38,30] = true := by
  apply node_checked (good := []) v5_30_38_0
  exact rfl

private def hints5_30_40_0 : List ℕ := [207580230284498833000922]

private theorem v5_30_40_0 : prune 5 [40,30] [57] hints5_30_40_0 = [] := by decide +kernel

private def g5_30_40 : Guide := .node (hints5_30_40_0) []

private theorem p5_30_40 : sweep 5 (fun _ => false) 2 g5_30_40 [57] [40,30] = true := by
  apply node_checked (good := []) v5_30_40_0
  exact rfl

private def hints5_30_0 : List ℕ := [192268657581127104012466,0,196696650610905918808538,0,143086283741812158243138]

private theorem v5_30_0 : prune 5 [30] [31,38,39,40,41] hints5_30_0 = [38,40] := by decide +kernel

private def hints5_30_1 : List ℕ := [186034432703427892495395,214079397255980309758274,171140693155470234616130,214076248754956153545026,170135318019315527894798]

private theorem v5_30_1 : prune 5 [30] [44,46,50,52,54] hints5_30_1 = [] := by decide +kernel

private def hints5_30_2 : List ℕ := [0,191973520136703789154626,213815229931458305081666,208428781946724368433474,1172077674519411068140044610]

private theorem v5_30_2 : prune 5 [30] [57,58,62,63,65] hints5_30_2 = [57] := by decide +kernel

private def hints5_30_3 : List ℕ := [203261873841224268562754,62281162152048360800578,12830165646867370849507033792834,106492072355353685311810,143078626438224962306370]

private theorem v5_30_3 : prune 5 [30] [70,71,72,74,77] hints5_30_3 = [] := by decide +kernel

private def hints5_30_4 : List ℕ := [214058360625079254171970,214077563656642422964838,85091336463395031531842,1753571738253109301045150018,57608200645489531732290]

private theorem v5_30_4 : prune 5 [30] [79,80,86,89,91] hints5_30_4 = [] := by decide +kernel

private def hints5_30_5 : List ℕ := [144414106828979927712066,79006424093179113554242,208347243171787576623426,213771253255568253698370,80229918125969648050790]

private theorem v5_30_5 : prune 5 [30] [92,97,99,100,102] hints5_30_5 = [] := by decide +kernel

private def hints5_30_6 : List ℕ := [213874682924386837774658,74871828023154218025282,14885541380762599866690,214074268242000133407042,58551800787119054700866]

private theorem v5_30_6 : prune 5 [30] [103,105,109,110,117] hints5_30_6 = [] := by decide +kernel

private def hints5_30_7 : List ℕ := [830255612634025684210860354,149867223139770797572418,31398864547002264502594,53314288554196672463170,42507112962147707175234]

private theorem v5_30_7 : prune 5 [30] [119,120,121,122,123] hints5_30_7 = [] := by decide +kernel

private def hints5_30_8 : List ℕ := [1052406836928146168213193026,567298530241893038174290242,64011437428111473557826,26714790271865570115906,21079843282119487045954]

private theorem v5_30_8 : prune 5 [30] [124,125,129,132,133] hints5_30_8 = [] := by decide +kernel

private def hints5_30_9 : List ℕ := [393526474942339762933776706,217447511834002095652782402,1069666340402432197761094697282,10592333347938333016386,87700634945338425394118978]

private theorem v5_30_9 : prune 5 [30] [134,135,138,141,145] hints5_30_9 = [] := by decide +kernel

private def hints5_30_10 : List ℕ := [214058635700567108927810]

private theorem v5_30_10 : prune 5 [30] [146] hints5_30_10 = [] := by decide +kernel

private def g5_30 : Guide := .node (hints5_30_0 ++ hints5_30_1 ++ hints5_30_2 ++ hints5_30_3 ++ hints5_30_4 ++ hints5_30_5 ++ hints5_30_6 ++ hints5_30_7 ++ hints5_30_8 ++ hints5_30_9 ++ hints5_30_10) [(38,g5_30_38), (40,g5_30_40)]

private theorem p5_30 : sweep 5 (fun _ => false) 3 g5_30 [31,38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [30] = true := by
  apply node_checked (good := [38,40,57]) (join_pruning (by decide) v5_30_0 (join_pruning (by decide) v5_30_1 (join_pruning (by decide) v5_30_2 (join_pruning (by decide) v5_30_3 (join_pruning (by decide) v5_30_4 (join_pruning (by decide) v5_30_5 (join_pruning (by decide) v5_30_6 (join_pruning (by decide) v5_30_7 (join_pruning (by decide) v5_30_8 (join_pruning (by decide) v5_30_9 v5_30_10))))))))))
  exact (check_cons p5_30_38 (check_cons p5_30_40 (check_cons rfl rfl)))

private def hints5_31_0 : List ℕ := [192275310930476670797257,202126538156467641140681,192277304656238887903707,192268657174857551693267,224003075729709640336841]

private theorem v5_31_0 : prune 5 [31] [38,39,40,41,44] hints5_31_0 = [] := by decide +kernel

private def hints5_31_1 : List ℕ := [196944222250399568570571,180831676909617331979721,83271485150924008664110,170132564695954908399049,192264223068194084636105]

private theorem v5_31_1 : prune 5 [31] [46,50,52,54,57] hints5_31_1 = [] := by decide +kernel

private def hints5_31_2 : List ℕ := [18531240708355852414907,40525740521810296456649,83691121735654507693513,24092402621823252507123,192268657354058684319177]

private theorem v5_31_2 : prune 5 [31] [58,62,63,65,70] hints5_31_2 = [] := by decide +kernel

private def hints5_31_3 : List ℕ := [40584472206443393205705,136729564906314706601417,106491297255178618160585,45949083206363381384649,19201304698607252424137]

private theorem v5_31_3 : prune 5 [31] [71,72,74,77,79] hints5_31_3 = [] := by decide +kernel

private def hints5_31_4 : List ℕ := [13741069489628690138569,137848925434765784008137,24836901683423123943622,136745308912818633462105,136744009236748288280009]

private theorem v5_31_4 : prune 5 [31] [80,86,89,91,92] hints5_31_4 = [] := by decide +kernel

private def hints5_31_5 : List ℕ := [136747294680315688727347,79590222236482715403721,85051778036991562237385,192268659763088660776393,57312277531598477931759]

private theorem v5_31_5 : prune 5 [31] [97,99,100,102,103] hints5_31_5 = [] := by decide +kernel

private def hints5_31_6 : List ℕ := [192266907213571997451721,14884241179879593887177,9535213053034481993161,15026626985698539488713,192255116789747541493193]

private theorem v5_31_6 : prune 5 [31] [105,109,110,117,119] hints5_31_6 = [] := by decide +kernel

private def hints5_31_7 : List ℕ := [192255122430791947797961,31398864452253537420745,41974568378015871026633,31480496699099255031241,192256472373235380012489]

private theorem v5_31_7 : prune 5 [31] [120,121,122,123,124] hints5_31_7 = [] := by decide +kernel

private def hints5_31_8 : List ℕ := [192253198256306281661897,10121153149179264648649,192253869292650759865801,111919447269550642054601,21126545515389017277897]

private theorem v5_31_8 : prune 5 [31] [125,129,132,133,134] hints5_31_8 = [] := by decide +kernel

private def hints5_31_9 : List ℕ := [26549888273059625453001,58616868699825768121801,192274153505372436579785,192268657174857557554711,21445571505792688473545]

private theorem v5_31_9 : prune 5 [31] [135,138,141,145,146] hints5_31_9 = [] := by decide +kernel

private def g5_31 : Guide := .node (hints5_31_0 ++ hints5_31_1 ++ hints5_31_2 ++ hints5_31_3 ++ hints5_31_4 ++ hints5_31_5 ++ hints5_31_6 ++ hints5_31_7 ++ hints5_31_8 ++ hints5_31_9) []

private theorem p5_31 : sweep 5 (fun _ => false) 3 g5_31 [38,39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [31] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_31_0 (join_pruning (by decide) v5_31_1 (join_pruning (by decide) v5_31_2 (join_pruning (by decide) v5_31_3 (join_pruning (by decide) v5_31_4 (join_pruning (by decide) v5_31_5 (join_pruning (by decide) v5_31_6 (join_pruning (by decide) v5_31_7 (join_pruning (by decide) v5_31_8 v5_31_9)))))))))
  exact rfl

private def hints5_38_57_0 : List ℕ := [100388136192619503624841,106497949552945178149627,67628106404752161047291,67627439872182535023959,26549761142658016281339]

private theorem v5_38_57_0 : prune 5 [57,38] [65,74,79,80,135] hints5_38_57_0 = [] := by decide +kernel

private def g5_38_57 : Guide := .node (hints5_38_57_0) []

private theorem p5_38_57 : sweep 5 (fun _ => false) 2 g5_38_57 [65,74,79,80,135] [57,38] = true := by
  apply node_checked (good := []) v5_38_57_0
  exact rfl

private def hints5_38_65_0 : List ℕ := [202068575550541351839084,19187554803784857118809,202067310281480586461947,26551084552158219666171]

private theorem v5_38_65_0 : prune 5 [65,38] [74,79,80,135] hints5_38_65_0 = [] := by decide +kernel

private def g5_38_65 : Guide := .node (hints5_38_65_0) []

private theorem p5_38_65 : sweep 5 (fun _ => false) 2 g5_38_65 [74,79,80,135] [65,38] = true := by
  apply node_checked (good := []) v5_38_65_0
  exact rfl

private def hints5_38_74_0 : List ℕ := [202067976976960946397988,202088977342837479661938,26834563874245485069051]

private theorem v5_38_74_0 : prune 5 [74,38] [79,80,135] hints5_38_74_0 = [] := by decide +kernel

private def g5_38_74 : Guide := .node (hints5_38_74_0) []

private theorem p5_38_74 : sweep 5 (fun _ => false) 2 g5_38_74 [79,80,135] [74,38] = true := by
  apply node_checked (good := []) v5_38_74_0
  exact rfl

private def hints5_38_79_0 : List ℕ := [202067976976960946397410,26551084479090155651835]

private theorem v5_38_79_0 : prune 5 [79,38] [80,135] hints5_38_79_0 = [] := by decide +kernel

private def g5_38_79 : Guide := .node (hints5_38_79_0) []

private theorem p5_38_79 : sweep 5 (fun _ => false) 2 g5_38_79 [80,135] [79,38] = true := by
  apply node_checked (good := []) v5_38_79_0
  exact rfl

private def hints5_38_80_0 : List ℕ := [26551087042562793997051]

private theorem v5_38_80_0 : prune 5 [80,38] [135] hints5_38_80_0 = [] := by decide +kernel

private def g5_38_80 : Guide := .node (hints5_38_80_0) []

private theorem p5_38_80 : sweep 5 (fun _ => false) 2 g5_38_80 [135] [80,38] = true := by
  apply node_checked (good := []) v5_38_80_0
  exact rfl

private def hints5_38_0 : List ℕ := [202126538560696467022008,207587433382004977000778,191342966238724452058289,202311664577003240874898,191538766037897128665714]

private theorem v5_38_0 : prune 5 [38] [39,40,41,44,46] hints5_38_0 = [] := by decide +kernel

private def hints5_38_1 : List ℕ := [180839654475125735293691,202088977092276264698619,202088977251578014558534,0,191235648691628507989476]

private theorem v5_38_1 : prune 5 [38] [50,52,54,57,58] hints5_38_1 = [57] := by decide +kernel

private def hints5_38_2 : List ℕ := [191223894216375913743099,202088977987163101135611,0,128192646888711348880123,40584472206659952378619]

private theorem v5_38_2 : prune 5 [38] [62,63,65,70,71] hints5_38_2 = [65] := by decide +kernel

private def hints5_38_3 : List ℕ := [191242287001800391852795,0,191372202423196563604219,0,0]

private theorem v5_38_3 : prune 5 [38] [72,74,77,79,80] hints5_38_3 = [74,79,80] := by decide +kernel

private def hints5_38_4 : List ℕ := [85101051696305316365051,202088977110381766443771,57614077843003245396731,144425781673791307973371,202075277800416494551803]

private theorem v5_38_4 : prune 5 [38] [86,89,91,92,97] hints5_38_4 = [] := by decide +kernel

private def hints5_38_5 : List ℕ := [79590223210436073423611,100670104730724823167475,80231891420037736104699,31104343521132141937403,122400369249656475550459]

private theorem v5_38_5 : prune 5 [38] [99,100,102,103,105] hints5_38_5 = [] := by decide +kernel

private def hints5_38_6 : List ℕ := [20403914594170348045051,20352981034109648831227,15040318740706613592827,101349562968460229149435,192523257581954639921915]

private theorem v5_38_6 : prune 5 [38] [109,110,117,119,120] hints5_38_6 = [] := by decide +kernel

private def hints5_38_7 : List ℕ := [31421027478199887004411,202088979757190661866235,47633337780160629900027,128467632178732357714683,69250309746764349506299]

private theorem v5_38_7 : prune 5 [38] [121,122,123,124,125] hints5_38_7 = [] := by decide +kernel

private def hints5_38_8 : List ℕ := [64011437428199045792507,31988557754215533445883,21090850797040112829179,48037900638286948926203,0]

private theorem v5_38_8 : prune 5 [38] [129,132,133,134,135] hints5_38_8 = [135] := by decide +kernel

private def hints5_38_9 : List ℕ := [10484905361535031378683,31974429800607131435771,10705644793571647750907,58906676148272066265851]

private theorem v5_38_9 : prune 5 [38] [138,141,145,146] hints5_38_9 = [] := by decide +kernel

private def g5_38 : Guide := .node (hints5_38_0 ++ hints5_38_1 ++ hints5_38_2 ++ hints5_38_3 ++ hints5_38_4 ++ hints5_38_5 ++ hints5_38_6 ++ hints5_38_7 ++ hints5_38_8 ++ hints5_38_9) [(57,g5_38_57), (65,g5_38_65), (74,g5_38_74), (79,g5_38_79), (80,g5_38_80)]

private theorem p5_38 : sweep 5 (fun _ => false) 3 g5_38 [39,40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [38] = true := by
  apply node_checked (good := [57,65,74,79,80,135]) (join_pruning (by decide) v5_38_0 (join_pruning (by decide) v5_38_1 (join_pruning (by decide) v5_38_2 (join_pruning (by decide) v5_38_3 (join_pruning (by decide) v5_38_4 (join_pruning (by decide) v5_38_5 (join_pruning (by decide) v5_38_6 (join_pruning (by decide) v5_38_7 (join_pruning (by decide) v5_38_8 v5_38_9)))))))))
  exact (check_cons p5_38_57 (check_cons p5_38_65 (check_cons p5_38_74 (check_cons p5_38_79 (check_cons p5_38_80 (check_cons rfl rfl))))))

private def hints5_39_0 : List ℕ := [202126538560607746761614,202115864777770831423074,202311669003284263003746,196686058069275999749157,235073086636795304871533]

private theorem v5_39_0 : prune 5 [39] [40,41,44,46,50] hints5_39_0 = [] := by decide +kernel

private def hints5_39_1 : List ℕ := [202126537113051109680738,196693895465617304823394,93637822033654346115691,196695886056623492908642,196688670090618341182835]

private theorem v5_39_1 : prune 5 [39] [52,54,57,58,62] hints5_39_1 = [] := by decide +kernel

private def hints5_39_2 : List ℕ := [196689400873160198039138,202126538156469846255202,196690615727404215980532,40584472206659953600098,192497998664302344250978]

private theorem v5_39_2 : prune 5 [39] [63,65,70,71,72] hints5_39_2 = [] := by decide +kernel

private def hints5_39_3 : List ℕ := [202126537363878057846370,45933398441565967111673,202126536967504116033122,176522456191614576207458,202126538156714390955618]

private theorem v5_39_3 : prune 5 [39] [74,77,79,80,86] hints5_39_3 = [] := by decide +kernel

private def hints5_39_4 : List ℕ := [202126537131331348571746,57596370396804158301794,144425122633589324490338,202126538156754052294242,89860317288642821989986]

private theorem v5_39_4 : prune 5 [39] [89,91,92,97,99] hints5_39_4 = [] := by decide +kernel

private def hints5_39_5 : List ℕ := [202126538156783445976674,202120620426577274752075,69347537878677800592994,196687495850516017859807,202126537459173114488418]

private theorem v5_39_5 : prune 5 [39] [100,102,103,105,109] hints5_39_5 = [] := by decide +kernel

private def hints5_39_6 : List ℕ := [96279784226293745952354,202126538101100604270178,101371085590637582198370,202126538156487639584707,202126538422157999580770]

private theorem v5_39_6 : prune 5 [39] [110,117,119,120,121] hints5_39_6 = [] := by decide +kernel

private def hints5_39_7 : List ℕ := [202126539777855836628578,202126538024684546139746,36918161797096408852066,10096595913922720802402,10133489402070139905634]

private theorem v5_39_7 : prune 5 [39] [122,123,124,125,129] hints5_39_7 = [] := by decide +kernel

private def hints5_39_8 : List ℕ := [15593725647888167183970,202126539385330185512546,21127748870001032668770,26551091627671640843874,58611533560053585651298]

private theorem v5_39_8 : prune 5 [39] [132,133,134,135,138] hints5_39_8 = [] := by decide +kernel

private def hints5_39_9 : List ℕ := [202126540027306674246607,53520231463435005306466,85654459639837044221538]

private theorem v5_39_9 : prune 5 [39] [141,145,146] hints5_39_9 = [] := by decide +kernel

private def g5_39 : Guide := .node (hints5_39_0 ++ hints5_39_1 ++ hints5_39_2 ++ hints5_39_3 ++ hints5_39_4 ++ hints5_39_5 ++ hints5_39_6 ++ hints5_39_7 ++ hints5_39_8 ++ hints5_39_9) []

private theorem p5_39 : sweep 5 (fun _ => false) 3 g5_39 [40,41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [39] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_39_0 (join_pruning (by decide) v5_39_1 (join_pruning (by decide) v5_39_2 (join_pruning (by decide) v5_39_3 (join_pruning (by decide) v5_39_4 (join_pruning (by decide) v5_39_5 (join_pruning (by decide) v5_39_6 (join_pruning (by decide) v5_39_7 (join_pruning (by decide) v5_39_8 v5_39_9)))))))))
  exact rfl

private def hints5_40_46_0 : List ℕ := [196962777341431545349012,224151983803353341379476,101370455248744310653844,196962780318995907240852,69250309670378030252948]

private theorem v5_40_46_0 : prune 5 [46,40] [65,89,119,124,125] hints5_40_46_0 = [] := by decide +kernel

private def hints5_40_46_1 : List ℕ := [21127118528259894543252,26550461286071366599572,21422266433439247369108,21459159921586666472340]

private theorem v5_40_46_1 : prune 5 [46,40] [134,135,145,146] hints5_40_46_1 = [] := by decide +kernel

private def g5_40_46 : Guide := .node (hints5_40_46_0 ++ hints5_40_46_1) []

private theorem p5_40_46 : sweep 5 (fun _ => false) 2 g5_40_46 [65,89,119,124,125,134,135,145,146] [46,40] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_40_46_0 v5_40_46_1)
  exact rfl

private def hints5_40_65_0 : List ℕ := [207563719749065045714145,25791489182232470473385,207590097022523169833870,10097259874753785103246,21128412830832096969614]

private theorem v5_40_65_0 : prune 5 [65,40] [89,119,124,125,134] hints5_40_65_0 = [] := by decide +kernel

private def hints5_40_65_1 : List ℕ := [26551755588502705144718,53520895424266069607310,21460454224158868898702]

private theorem v5_40_65_1 : prune 5 [65,40] [135,145,146] hints5_40_65_1 = [] := by decide +kernel

private def g5_40_65 : Guide := .node (hints5_40_65_0 ++ hints5_40_65_1) []

private theorem p5_40_65 : sweep 5 (fun _ => false) 2 g5_40_65 [89,119,124,125,134,135,145,146] [65,40] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_40_65_0 v5_40_65_1)
  exact rfl

private def hints5_40_89_0 : List ℕ := [160585798212825197839246,36918825769315646047118,207565795908493256435529,48037900719897911493518,207585575419559780928910]

private theorem v5_40_89_0 : prune 5 [89,40] [119,124,125,134,135] hints5_40_89_0 = [] := by decide +kernel

private def hints5_40_89_1 : List ℕ := [10705644875182610318222,21460454235221359971157]

private theorem v5_40_89_1 : prune 5 [89,40] [145,146] hints5_40_89_1 = [] := by decide +kernel

private def g5_40_89 : Guide := .node (hints5_40_89_0 ++ hints5_40_89_1) []

private theorem p5_40_89 : sweep 5 (fun _ => false) 2 g5_40_89 [119,124,125,134,135,145,146] [89,40] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_40_89_0 v5_40_89_1)
  exact rfl

private def hints5_40_119_0 : List ℕ := [36918825943038483235726,10097260184313148597219,48037900719919117894542,69495778217688566973711,53520895609051397869387]

private theorem v5_40_119_0 : prune 5 [119,40] [124,125,134,135,145] hints5_40_119_0 = [] := by decide +kernel

private def hints5_40_119_1 : List ℕ := [16110898627568427189675]

private theorem v5_40_119_1 : prune 5 [119,40] [146] hints5_40_119_1 = [] := by decide +kernel

private def g5_40_119 : Guide := .node (hints5_40_119_0 ++ hints5_40_119_1) []

private theorem p5_40_119 : sweep 5 (fun _ => false) 2 g5_40_119 [124,125,134,135,145,146] [119,40] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_40_119_0 v5_40_119_1)
  exact rfl

private def hints5_40_124_0 : List ℕ := [36918828735472335962384,21107581913284600136590,36918828183843180643214,21402729818463952962446,21439623306611372065678]

private theorem v5_40_124_0 : prune 5 [124,40] [125,134,135,145,146] hints5_40_124_0 = [] := by decide +kernel

private def g5_40_124 : Guide := .node (hints5_40_124_0) []

private theorem p5_40_124 : sweep 5 (fun _ => false) 2 g5_40_124 [125,134,135,145,146] [124,40] = true := by
  apply node_checked (good := []) v5_40_124_0
  exact rfl

private def hints5_40_125_0 : List ℕ := [48043775493004390245791,10097262300343810769761,21406676532464555918222,16094014239236205052814]

private theorem v5_40_125_0 : prune 5 [125,40] [134,135,145,146] hints5_40_125_0 = [] := by decide +kernel

private def g5_40_125 : Guide := .node (hints5_40_125_0) []

private theorem p5_40_125 : sweep 5 (fun _ => false) 2 g5_40_125 [134,135,145,146] [125,40] = true := by
  apply node_checked (good := []) v5_40_125_0
  exact rfl

private def hints5_40_134_0 : List ℕ := [26551758014092730810650,10701688419261890429838,393526570619398557027910648]

private theorem v5_40_134_0 : prune 5 [134,40] [135,145,146] hints5_40_134_0 = [] := by decide +kernel

private def g5_40_134 : Guide := .node (hints5_40_134_0) []

private theorem p5_40_134 : sweep 5 (fun _ => false) 2 g5_40_134 [135,145,146] [134,40] = true := by
  apply node_checked (good := []) v5_40_134_0
  exact rfl

private def hints5_40_135_0 : List ℕ := [53520897849856095273830,21438357795048703656846]

private theorem v5_40_135_0 : prune 5 [135,40] [145,146] hints5_40_135_0 = [] := by decide +kernel

private def g5_40_135 : Guide := .node (hints5_40_135_0) []

private theorem p5_40_135 : sweep 5 (fun _ => false) 2 g5_40_135 [145,146] [135,40] = true := by
  apply node_checked (good := []) v5_40_135_0
  exact rfl

private def hints5_40_145_0 : List ℕ := [21441649926118006964516]

private theorem v5_40_145_0 : prune 5 [145,40] [146] hints5_40_145_0 = [] := by decide +kernel

private def g5_40_145 : Guide := .node (hints5_40_145_0) []

private theorem p5_40_145 : sweep 5 (fun _ => false) 2 g5_40_145 [146] [145,40] = true := by
  apply node_checked (good := []) v5_40_145_0
  exact rfl

private def hints5_40_0 : List ℕ := [207586121613024110429361,202309703978917229814384,0,171140693155450497532814,165750886361703375537944]

private theorem v5_40_0 : prune 5 [40] [41,44,46,50,52] hints5_40_0 = [46] := by decide +kernel

private def hints5_40_1 : List ℕ := [170135316887016100660110,207571021453523795691994,207579464337858870741630,127898167774113982579598,208436654238873014502286]

private theorem v5_40_1 : prune 5 [40] [54,57,58,62,63] hints5_40_1 = [] := by decide +kernel

private def hints5_40_2 : List ℕ := [0,1665200652116273215116411790,62281162152048360801166,197920168794972506030990,207567700384149119554478]

private theorem v5_40_2 : prune 5 [40] [65,70,71,72,74] hints5_40_2 = [65] := by decide +kernel

private def hints5_40_3 : List ℕ := [191372202423196570878862,207565106711133491943053,176523784674291184632718,138781747987144618672748,0]

private theorem v5_40_3 : prune 5 [40] [77,79,80,86,89] hints5_40_3 = [89] := by decide +kernel

private def hints5_40_4 : List ℕ := [207569795124411571372942,89594131384416269881136,207572407534381948208014,208347244925961543091086,74682802307628778652558]

private theorem v5_40_4 : prune 5 [40] [91,92,97,99,100] hints5_40_4 = [] := by decide +kernel

private def hints5_40_5 : List ℕ := [208471683887371613561742,207565895172973288082508,74871828984127383143310,207564579966027466015630,96280447970295265362830]

private theorem v5_40_5 : prune 5 [40] [102,103,105,109,110] hints5_40_5 = [] := by decide +kernel

private def hints5_40_6 : List ℕ := [58575303165371873756046,0,106775594457061729502094,31767800389449620652942,53314288554225826268046]

private theorem v5_40_6 : prune 5 [40] [117,119,120,121,122] hints5_40_6 = [119] := by decide +kernel

private def hints5_40_7 : List ℕ := [42507112962041677611918,0,0,64011439015180073698190,26714790271982878851982]

private theorem v5_40_7 : prune 5 [40] [123,124,125,129,132] hints5_40_7 = [124,125] := by decide +kernel

private def hints5_40_8 : List ℕ := [21091520651409598448526,0,0,16013053751663860908942,31975100695664372745102]

private theorem v5_40_8 : prune 5 [40] [133,134,135,138,141] hints5_40_8 = [134,135] := by decide +kernel

private def hints5_40_9 : List ℕ := [0,0]

private theorem v5_40_9 : prune 5 [40] [145,146] hints5_40_9 = [145,146] := by decide +kernel

private def g5_40 : Guide := .node (hints5_40_0 ++ hints5_40_1 ++ hints5_40_2 ++ hints5_40_3 ++ hints5_40_4 ++ hints5_40_5 ++ hints5_40_6 ++ hints5_40_7 ++ hints5_40_8 ++ hints5_40_9) [(46,g5_40_46), (65,g5_40_65), (89,g5_40_89), (119,g5_40_119), (124,g5_40_124), (125,g5_40_125), (134,g5_40_134), (135,g5_40_135), (145,g5_40_145)]

private theorem p5_40 : sweep 5 (fun _ => false) 3 g5_40 [41,44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [40] = true := by
  apply node_checked (good := [46,65,89,119,124,125,134,135,145,146]) (join_pruning (by decide) v5_40_0 (join_pruning (by decide) v5_40_1 (join_pruning (by decide) v5_40_2 (join_pruning (by decide) v5_40_3 (join_pruning (by decide) v5_40_4 (join_pruning (by decide) v5_40_5 (join_pruning (by decide) v5_40_6 (join_pruning (by decide) v5_40_7 (join_pruning (by decide) v5_40_8 v5_40_9)))))))))
  exact (check_cons p5_40_46 (check_cons p5_40_65 (check_cons p5_40_89 (check_cons p5_40_119 (check_cons p5_40_124 (check_cons p5_40_125 (check_cons p5_40_134 (check_cons p5_40_135 (check_cons p5_40_145 (check_cons rfl rfl))))))))))

private def hints5_41_0 : List ℕ := [224005062551767878870631,191341754850689050166449,191342965356356244481355,165748906053850858153137,109254297264026251831200]

private theorem v5_41_0 : prune 5 [41] [44,46,50,52,54] hints5_41_0 = [] := by decide +kernel

private def hints5_41_1 : List ℕ := [136770377157984281618777,191963080462519534961841,77699290947908684367025,35099043934404557024481,191330585923652366558385]

private theorem v5_41_1 : prune 5 [41] [57,58,62,63,65] hints5_41_1 = [] := by decide +kernel

private def hints5_41_2 : List ℕ := [191331918989142068225201,13405672903653028817094,191184354043751646553265,8166797586788611666716,24387601596176825509041]

private theorem v5_41_2 : prune 5 [41] [70,71,72,74,77] hints5_41_2 = [] := by decide +kernel

private def hints5_41_3 : List ℕ := [13837388044266208897810,13735187857961490244785,191344484032102431909041,191332662083080584357041,147808650224769917398685]

private theorem v5_41_3 : prune 5 [41] [79,80,86,89,91] hints5_41_3 = [] := by decide +kernel

private def hints5_41_4 : List ℕ := [191348330106184206312625,191349658668074280608945,89859000934648954414257,100668792961842751661233,192312217520031804089521]

private theorem v5_41_4 : prune 5 [41] [92,97,99,100,102] hints5_41_4 = [] := by decide +kernel

private def hints5_41_5 : List ℕ := [191336625250752670393521,68081822338197235315369,46831173165283831853999,9541219712171970585777,191340606432823265911985]

private theorem v5_41_5 : prune 5 [41] [103,105,109,110,117] hints5_41_5 = [] := by decide +kernel

private def hints5_41_6 : List ℕ := [191342966238724459212593,25848798998876810306737,20536136625344910604065,191356301477524652090545,191339980432475061413041]

private theorem v5_41_6 : prune 5 [41] [119,120,121,122,123] hints5_41_6 = [] := by decide +kernel

private def hints5_41_7 : List ℕ := [36916845443102541276337,10095279559928853226673,10132173048076272329905,15592409293894299608241,191351126841552803390641]

private theorem v5_41_7 : prune 5 [41] [124,125,129,132,133] hints5_41_7 = [] := by decide +kernel

private def hints5_41_8 : List ℕ := [21126432516007165093041,26549775273677773268145,191349843315659002799281,191351815892295791076529,53518915109441137730737]

private theorem v5_41_8 : prune 5 [41] [134,135,138,141,145] hints5_41_8 = [] := by decide +kernel

private def hints5_41_9 : List ℕ := [85643122696368728454245]

private theorem v5_41_9 : prune 5 [41] [146] hints5_41_9 = [] := by decide +kernel

private def g5_41 : Guide := .node (hints5_41_0 ++ hints5_41_1 ++ hints5_41_2 ++ hints5_41_3 ++ hints5_41_4 ++ hints5_41_5 ++ hints5_41_6 ++ hints5_41_7 ++ hints5_41_8 ++ hints5_41_9) []

private theorem p5_41 : sweep 5 (fun _ => false) 3 g5_41 [44,46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [41] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_41_0 (join_pruning (by decide) v5_41_1 (join_pruning (by decide) v5_41_2 (join_pruning (by decide) v5_41_3 (join_pruning (by decide) v5_41_4 (join_pruning (by decide) v5_41_5 (join_pruning (by decide) v5_41_6 (join_pruning (by decide) v5_41_7 (join_pruning (by decide) v5_41_8 v5_41_9)))))))))
  exact rfl

private def hints5_44_74_0 : List ℕ := [0]

private theorem v5_44_74_0 : prune 5 [74,44] [77] hints5_44_74_0 = [77] := by decide +kernel

private def g5_44_74 : Guide := .node (hints5_44_74_0) []

private theorem p5_44_74 : sweep 5 (fun _ => false) 2 g5_44_74 [77] [74,44] = true := by
  apply node_checked (good := [77]) v5_44_74_0
  exact (check_cons rfl rfl)

private def hints5_44_0 : List ℕ := [224005061249886373863762,202309068813118744249959,202309703902529013646524,170135317682905353610730,186025224375509694842471]

private theorem v5_44_0 : prune 5 [44] [46,50,52,54,57] hints5_44_0 = [] := by decide +kernel

private def hints5_44_1 : List ℕ := [224005061096986886358631,202309703819429793294960,202297209953440764332802,186027758222999085181990,224005062551640968955495]

private theorem v5_44_1 : prune 5 [44] [58,62,63,65,70] hints5_44_1 = [] := by decide +kernel

private def hints5_44_2 : List ℕ := [40593627786483000264295,202309705510489012995687,0,0,224005062551767862388327]

private theorem v5_44_2 : prune 5 [44] [71,72,74,77,79] hints5_44_2 = [74,77] := by decide +kernel

private def hints5_44_3 : List ℕ := [8422507241922955637976,137848925435012552915018,160581990963598515668583,191890062661650430084711,202309704705341154716012]

private theorem v5_44_3 : prune 5 [44] [80,86,89,91,92] hints5_44_3 = [] := by decide +kernel

private def hints5_44_4 : List ℕ := [186026610456151578109543,224005061118732037490279,224005062551767894632039,186027760072691377041648,202290128286013018834535]

private theorem v5_44_4 : prune 5 [44] [97,99,100,102,103] hints5_44_4 = [] := by decide +kernel

private def hints5_44_5 : List ℕ := [122403044310319580808807,14890783570532064962151,224005060082992105784935,202288831249379660367463,224005060323785130608231]

private theorem v5_44_5 : prune 5 [44] [105,109,110,117,119] hints5_44_5 = [] := by decide +kernel

private def hints5_44_6 : List ℕ := [48131818868556344129022,58355949129056878560871,202292118877341515220583,47656837566121191900775,224005062552014365099623]

private theorem v5_44_6 : prune 5 [44] [120,121,122,123,124] hints5_44_6 = [] := by decide +kernel

private def hints5_44_7 : List ℕ := [69276421620692933117543,224005062551790892582503,26590655834129030678119,202300657702157901596263,224005062551869074409063]

private theorem v5_44_7 : prune 5 [44] [125,129,132,133,134] hints5_44_7 = [] := by decide +kernel

private def hints5_44_8 : List ℕ := [26553762345981611574887,10502446642939877361255,202309705370115997664871,21425567493490356225639,85657130357969438700500]

private theorem v5_44_8 : prune 5 [44] [135,138,141,145,146] hints5_44_8 = [] := by decide +kernel

private def g5_44 : Guide := .node (hints5_44_0 ++ hints5_44_1 ++ hints5_44_2 ++ hints5_44_3 ++ hints5_44_4 ++ hints5_44_5 ++ hints5_44_6 ++ hints5_44_7 ++ hints5_44_8) [(74,g5_44_74)]

private theorem p5_44 : sweep 5 (fun _ => false) 3 g5_44 [46,50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [44] = true := by
  apply node_checked (good := [74,77]) (join_pruning (by decide) v5_44_0 (join_pruning (by decide) v5_44_1 (join_pruning (by decide) v5_44_2 (join_pruning (by decide) v5_44_3 (join_pruning (by decide) v5_44_4 (join_pruning (by decide) v5_44_5 (join_pruning (by decide) v5_44_6 (join_pruning (by decide) v5_44_7 v5_44_8))))))))
  exact (check_cons p5_44_74 (check_cons rfl rfl))

private def hints5_46_0 : List ℕ := [171140693155489691485946,165748928574627490302131,191533540492985626756858,1568983886281811586388346618,191530796596750029768454]

private theorem v5_46_0 : prune 5 [46] [50,52,54,57,58] hints5_46_0 = [] := by decide +kernel

private def hints5_46_1 : List ℕ := [127896208708276078790394,56938777140298241558266,1568982802616662049244858106,203269605869774475904762,99320877675816203962106]

private theorem v5_46_1 : prune 5 [46] [62,63,65,70,71] hints5_46_1 = [] := by decide +kernel

private def hints5_46_2 : List ℕ := [191537436106498487633658,191526220785046561703992,99320247094902544880154,113436117133714012600289018,191526222294215473039098]

private theorem v5_46_2 : prune 5 [46] [72,74,77,79,80] hints5_46_2 = [] := by decide +kernel

private def hints5_46_3 : List ℕ := [85088509398409063746474,160587820155470545176314,46165878190670346234074,89589514955673904827747,78997232716380876064506]

private theorem v5_46_3 : prune 5 [46] [86,89,91,92,97] hints5_46_3 = [] := by decide +kernel

private def hints5_46_4 : List ℕ := [79602633458484762134266,85062869193518858455702,192312239890226285922042,191517227828945035740922,74871826905557494417146]

private theorem v5_46_4 : prune 5 [46] [99,100,102,103,105] hints5_46_4 = [] := by decide +kernel

private def hints5_46_5 : List ℕ := [14873792271637318223610,9530646403101392589486,191515931278236492515066,101369790511085940131578,48112262544303886976762]

private theorem v5_46_5 : prune 5 [46] [109,110,117,119,120] hints5_46_5 = [] := by decide +kernel

private def hints5_46_6 : List ℕ := [31398864075839458002682,26199500194351465383674,31493524838933705017082,191541430799434807989907,69250309589367028205306]

private theorem v5_46_6 : prune 5 [46] [121,122,123,124,125] hints5_46_6 = [] := by decide +kernel

private def hints5_46_7 : List ℕ := [10132195444020358170362,31988557596818212144890,191527759015087548679930,48037900480889627625210,26549798948353882212090]

private theorem v5_46_7 : prune 5 [46] [129,132,133,134,135] hints5_46_7 = [] := by decide +kernel

private def hints5_46_8 : List ℕ := [58610241026970873513722,191536284971296951650042,10705644636174326449914,21442308026257498097402]

private theorem v5_46_8 : prune 5 [46] [138,141,145,146] hints5_46_8 = [] := by decide +kernel

private def g5_46 : Guide := .node (hints5_46_0 ++ hints5_46_1 ++ hints5_46_2 ++ hints5_46_3 ++ hints5_46_4 ++ hints5_46_5 ++ hints5_46_6 ++ hints5_46_7 ++ hints5_46_8) []

private theorem p5_46 : sweep 5 (fun _ => false) 3 g5_46 [50,52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [46] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_46_0 (join_pruning (by decide) v5_46_1 (join_pruning (by decide) v5_46_2 (join_pruning (by decide) v5_46_3 (join_pruning (by decide) v5_46_4 (join_pruning (by decide) v5_46_5 (join_pruning (by decide) v5_46_6 (join_pruning (by decide) v5_46_7 v5_46_8))))))))
  exact rfl

private def hints5_50_0 : List ℕ := [235070486369822681024544,170135317682906155403296,180823242546655417288736,149589635230770412127426,235064023067171357149216]

private theorem v5_50_0 : prune 5 [50] [52,54,57,58,62] hints5_50_0 = [] := by decide +kernel

private def hints5_50_1 : List ℕ := [56936799098586290980777,235070485487985632954400,171140693155342921975840,40584472206659959605280,18821228055268798090430]

private theorem v5_50_1 : prune 5 [50] [63,65,70,71,72] hints5_50_1 = [] := by decide +kernel

private def hints5_50_2 : List ℕ := [180825803659353188994530,180820664813034707306528,19188889629651875664089,235070485333651083446304,235063367632426309732384]

private theorem v5_50_2 : prune 5 [50] [74,77,79,80,86] hints5_50_2 = [] := by decide +kernel

private def hints5_50_3 : List ℕ := [180818017258920254641815,191890062661758452451360,106459786781966190512202,78997233680985102752559,208366221187688363935776]

private theorem v5_50_3 : prune 5 [50] [89,91,92,97,99] hints5_50_3 = [] := by decide +kernel

private def hints5_50_4 : List ℕ := [85051778694018962296461,235070487337431172648762,213875347707258935396384,74877778649008305555488,180816801059148616124448]

private theorem v5_50_4 : prune 5 [50] [100,102,103,105,109] hints5_50_4 = [] := by decide +kernel

private def hints5_50_5 : List ℕ := [171130248038423962535968,235070485352895019960352,171140693155375402666016,171125034947874611742752,235050919683155914344480]

private theorem v5_50_5 : prune 5 [50] [110,117,119,120,121] hints5_50_5 = [] := by decide +kernel

private def hints5_50_6 : List ℕ := [26216449351881902737440,47633337463307679254560,128491818712624019228704,69277769836343881844768,64011438616607108581408]

private theorem v5_50_6 : prune 5 [50] [122,123,124,125,129] hints5_50_6 = [] := by decide +kernel

private def hints5_50_7 : List ℕ := [32015346889364203849760,21088255541679754790944,21131770348164951263264,26555113105913472829472,10484905044875689805856]

private theorem v5_50_7 : prune 5 [50] [132,133,134,135,138] hints5_50_7 = [] := by decide +kernel

private def hints5_50_8 : List ℕ := [10617126226287207598112,0,171140693155756715231264]

private theorem v5_50_8 : prune 5 [50] [141,145,146] hints5_50_8 = [145] := by decide +kernel

private def g5_50 : Guide := .node (hints5_50_0 ++ hints5_50_1 ++ hints5_50_2 ++ hints5_50_3 ++ hints5_50_4 ++ hints5_50_5 ++ hints5_50_6 ++ hints5_50_7 ++ hints5_50_8) []

private theorem p5_50 : sweep 5 (fun _ => false) 3 g5_50 [52,54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [50] = true := by
  apply node_checked (good := [145]) (join_pruning (by decide) v5_50_0 (join_pruning (by decide) v5_50_1 (join_pruning (by decide) v5_50_2 (join_pruning (by decide) v5_50_3 (join_pruning (by decide) v5_50_4 (join_pruning (by decide) v5_50_5 (join_pruning (by decide) v5_50_6 (join_pruning (by decide) v5_50_7 v5_50_8))))))))
  exact (check_cons rfl rfl)

private def hints5_52_57_0 : List ℕ := [137687452881282278302345,0,67628106404752186329267,165737920530785328171187,69250308787215642134707]

private theorem v5_52_57_0 : prune 5 [57,52] [65,74,79,119,125] hints5_52_57_0 = [74] := by decide +kernel

private def hints5_52_57_1 : List ℕ := [26543228196439895050419,10705643834022940379315,21445571520197339121843]

private theorem v5_52_57_1 : prune 5 [57,52] [135,145,146] hints5_52_57_1 = [] := by decide +kernel

private def g5_52_57 : Guide := .node (hints5_52_57_0 ++ hints5_52_57_1) []

private theorem p5_52_57 : sweep 5 (fun _ => false) 2 g5_52_57 [65,74,79,119,125,135,145,146] [57,52] = true := by
  apply node_checked (good := [74]) (join_pruning (by decide) v5_52_57_0 v5_52_57_1)
  exact (check_cons rfl rfl)

private def hints5_52_65_0 : List ℕ := [0,19187554803991967066201,25791489182193826556585,69250307094408707705011,165728787205343469897907]

private theorem v5_52_65_0 : prune 5 [65,52] [74,79,119,125,135] hints5_52_65_0 = [74] := by decide +kernel

private def hints5_52_65_1 : List ℕ := [165732079336671077730483,165736001971946517432499]

private theorem v5_52_65_1 : prune 5 [65,52] [145,146] hints5_52_65_1 = [] := by decide +kernel

private def g5_52_65 : Guide := .node (hints5_52_65_0 ++ hints5_52_65_1) []

private theorem p5_52_65 : sweep 5 (fun _ => false) 2 g5_52_65 [74,79,119,125,135,145,146] [65,52] = true := by
  apply node_checked (good := [74]) (join_pruning (by decide) v5_52_65_0 v5_52_65_1)
  exact (check_cons rfl rfl)

private def hints5_52_74_0 : List ℕ := [106476949187205159871268,101359409713779018041523,69262074791328421513395,26834566056226312947891,10705643368821342341299]

private theorem v5_52_74_0 : prune 5 [74,52] [79,119,125,135,145] hints5_52_74_0 = [] := by decide +kernel

private def hints5_52_74_1 : List ℕ := [21442305945265897474227]

private theorem v5_52_74_1 : prune 5 [74,52] [146] hints5_52_74_1 = [] := by decide +kernel

private def g5_52_74 : Guide := .node (hints5_52_74_0 ++ hints5_52_74_1) []

private theorem p5_52_74 : sweep 5 (fun _ => false) 2 g5_52_74 [79,119,125,135,145,146] [74,52] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_52_74_0 v5_52_74_1)
  exact rfl

private def hints5_52_79_0 : List ℕ := [101349560243036546058419,69250307021340666415283,165728787052560835594419,10705642068147964659891,21445569754322363402419]

private theorem v5_52_79_0 : prune 5 [79,52] [119,125,135,145,146] hints5_52_79_0 = [] := by decide +kernel

private def g5_52_79 : Guide := .node (hints5_52_79_0) []

private theorem p5_52_79 : sweep 5 (fun _ => false) 2 g5_52_79 [119,125,135,145,146] [79,52] = true := by
  apply node_checked (good := []) v5_52_79_0
  exact rfl

private def hints5_52_119_0 : List ℕ := [165726778592898064442339,69490671135672484914447,165732079521417766793035,165732737046963362882987]

private theorem v5_52_119_0 : prune 5 [119,52] [125,135,145,146] hints5_52_119_0 = [] := by decide +kernel

private def g5_52_119 : Guide := .node (hints5_52_119_0) []

private theorem p5_52_119 : sweep 5 (fun _ => false) 2 g5_52_119 [125,135,145,146] [119,52] = true := by
  apply node_checked (good := []) v5_52_119_0
  exact rfl

private def hints5_52_125_0 : List ℕ := [165726781025461049123681,21406676532238461437406,21455348059178217244851]

private theorem v5_52_125_0 : prune 5 [125,52] [135,145,146] hints5_52_125_0 = [] := by decide +kernel

private def g5_52_125 : Guide := .node (hints5_52_125_0) []

private theorem p5_52_125 : sweep 5 (fun _ => false) 2 g5_52_125 [135,145,146] [125,52] = true := by
  apply node_checked (good := []) v5_52_125_0
  exact rfl

private def hints5_52_135_0 : List ℕ := [165732081762222464197478,165728787724088881711283]

private theorem v5_52_135_0 : prune 5 [135,52] [145,146] hints5_52_135_0 = [] := by decide +kernel

private def g5_52_135 : Guide := .node (hints5_52_135_0) []

private theorem p5_52_135 : sweep 5 (fun _ => false) 2 g5_52_135 [145,146] [135,52] = true := by
  apply node_checked (good := []) v5_52_135_0
  exact rfl

private def hints5_52_145_0 : List ℕ := [165732080253692510888227]

private theorem v5_52_145_0 : prune 5 [145,52] [146] hints5_52_145_0 = [] := by decide +kernel

private def g5_52_145 : Guide := .node (hints5_52_145_0) []

private theorem p5_52_145 : sweep 5 (fun _ => false) 2 g5_52_145 [146] [145,52] = true := by
  apply node_checked (good := []) v5_52_145_0
  exact rfl

private def hints5_52_0 : List ℕ := [170135317682886557272243,0,191973518454460271642803,213813373894277020935656,165750992035130534529203]

private theorem v5_52_0 : prune 5 [52] [54,57,58,62,63] hints5_52_0 = [57] := by decide +kernel

private def hints5_52_1 : List ℕ := [0,203266458283543592601779,122748242649369486674099,197916903441151076337118,0]

private theorem v5_52_1 : prune 5 [52] [65,70,71,72,74] hints5_52_1 = [65,74] := by decide +kernel

private def hints5_52_2 : List ℕ := [165731228160740289415347,0,176500124195111029862500,85091237384193522665651,160580693926905832965598]

private theorem v5_52_2 : prune 5 [52] [77,79,80,86,89] hints5_52_2 = [79] := by decide +kernel

private def hints5_52_3 : List ℕ := [165732579565238303589854,165738543686852577069235,78997231588084352641248,165750981771289078794419,85051778685184618425852]

private theorem v5_52_3 : prune 5 [52] [91,92,97,99,100] hints5_52_3 = [] := by decide +kernel

private def hints5_52_4 : List ℕ := [165750996961756523268275,213875347707258930727091,74877119444303364491443,165732038666906411993267,96256275276132571836635]

private theorem v5_52_4 : prune 5 [52] [102,103,105,109,110] hints5_52_4 = [] := by decide +kernel

private def hints5_52_5 : List ℕ := [165732696194729414494387,0,48122142346772749486259,31398864075810258552286,53314288554225821550771]

private theorem v5_52_5 : prune 5 [52] [117,119,120,121,122] hints5_52_5 = [119] := by decide +kernel

private def hints5_52_6 : List ℕ := [42507112962041672894643,128483356130144196495539,0,165733362654377008957619,26714790271756784371166]

private theorem v5_52_6 : prune 5 [52] [123,124,125,129,132] hints5_52_6 = [125] := by decide +kernel

private def hints5_52_7 : List ℕ := [42890463710941262383283,48037898867768362260415,0,165726828653960169031859,165729451583979752786099]

private theorem v5_52_7 : prune 5 [52] [133,134,135,138,141] hints5_52_7 = [135] := by decide +kernel

private def hints5_52_8 : List ℕ := [0,0]

private theorem v5_52_8 : prune 5 [52] [145,146] hints5_52_8 = [145,146] := by decide +kernel

private def g5_52 : Guide := .node (hints5_52_0 ++ hints5_52_1 ++ hints5_52_2 ++ hints5_52_3 ++ hints5_52_4 ++ hints5_52_5 ++ hints5_52_6 ++ hints5_52_7 ++ hints5_52_8) [(57,g5_52_57), (65,g5_52_65), (74,g5_52_74), (79,g5_52_79), (119,g5_52_119), (125,g5_52_125), (135,g5_52_135), (145,g5_52_145)]

private theorem p5_52 : sweep 5 (fun _ => false) 3 g5_52 [54,57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [52] = true := by
  apply node_checked (good := [57,65,74,79,119,125,135,145,146]) (join_pruning (by decide) v5_52_0 (join_pruning (by decide) v5_52_1 (join_pruning (by decide) v5_52_2 (join_pruning (by decide) v5_52_3 (join_pruning (by decide) v5_52_4 (join_pruning (by decide) v5_52_5 (join_pruning (by decide) v5_52_6 (join_pruning (by decide) v5_52_7 v5_52_8))))))))
  exact (check_cons p5_52_57 (check_cons p5_52_65 (check_cons p5_52_74 (check_cons p5_52_79 (check_cons p5_52_119 (check_cons p5_52_125 (check_cons p5_52_135 (check_cons p5_52_145 (check_cons rfl rfl)))))))))

private def hints5_54_0 : List ℕ := [1393748516005193981636182940,149589635217026519220574,213813375664117203143570,170135318330125106217884,170135317682887155418012]

private theorem v5_54_0 : prune 5 [54] [57,58,62,63,65] hints5_54_0 = [] := by decide +kernel

private def hints5_54_1 : List ℕ := [203266994675528675304348,62281163747960409001294,159292526267921220207534,0,10688575329042854848145063740316]

private theorem v5_54_1 : prune 5 [54] [70,71,72,74,77] hints5_54_1 = [74] := by decide +kernel

private def hints5_54_2 : List ℕ := [1304752383620991098404127644,159270865628662372716298,164785761901726340977302,160579902827257996526492,170122904654781179204981]

private theorem v5_54_2 : prune 5 [54] [79,80,86,89,91] hints5_54_2 = [] := by decide +kernel

private def hints5_54_3 : List ℕ := [144421881080395209083698,78997233031940708473063,91041668272891715142556,100666204137556185097116,208468976504314772295190]

private theorem v5_54_3 : prune 5 [54] [92,97,99,100,102] hints5_54_3 = [] := by decide +kernel

private def hints5_54_4 : List ℕ := [31121976988340646855580,74877655922414856979356,14887518460860606063516,96275879048013279367242,58551801028461876233116]

private theorem v5_54_4 : prune 5 [54] [103,105,109,110,117] hints5_54_4 = [] := by decide +kernel

private def hints5_54_5 : List ℕ := [1393625745663580845248938908,48122144496769914389404,31786061766308264428444,26215143307911464764316,31490913861080391893916]

private theorem v5_54_5 : prune 5 [54] [119,120,121,122,123] hints5_54_5 = [] := by decide +kernel

private def hints5_54_6 : List ℕ := [128465019776370606621596,69250309270617722471324,10129584223754326131612,31988557278068906410908,170129535639035485635484]

private theorem v5_54_6 : prune 5 [54] [124,125,129,132,133] hints5_54_6 = [] := by decide +kernel

private def hints5_54_7 : List ℕ := [21123843691763400721308,170135318672073225899986,10484904885289083224988,31970530099865224188154,10705644317425020715932]

private theorem v5_54_7 : prune 5 [54] [134,135,138,141,145] hints5_54_7 = [] := by decide +kernel

private def hints5_54_8 : List ℕ := [21455885085275862877084]

private theorem v5_54_8 : prune 5 [54] [146] hints5_54_8 = [] := by decide +kernel

private def g5_54 : Guide := .node (hints5_54_0 ++ hints5_54_1 ++ hints5_54_2 ++ hints5_54_3 ++ hints5_54_4 ++ hints5_54_5 ++ hints5_54_6 ++ hints5_54_7 ++ hints5_54_8) []

private theorem p5_54 : sweep 5 (fun _ => false) 3 g5_54 [57,58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [54] = true := by
  apply node_checked (good := [74]) (join_pruning (by decide) v5_54_0 (join_pruning (by decide) v5_54_1 (join_pruning (by decide) v5_54_2 (join_pruning (by decide) v5_54_3 (join_pruning (by decide) v5_54_4 (join_pruning (by decide) v5_54_5 (join_pruning (by decide) v5_54_6 (join_pruning (by decide) v5_54_7 v5_54_8))))))))
  exact (check_cons rfl rfl)

private def hints5_57_65_0 : List ℕ := [100403876209587432137353,136765117202613388649097,100403876209737017860745,136782251639103372862089,74869143783658494108297]

private theorem v5_57_65_0 : prune 5 [65,57] [74,79,89,102,105] hints5_57_65_0 = [] := by decide +kernel

private def hints5_57_65_1 : List ℕ := [9715243715316338598537,100403876209677425123977,10084178596790529630857,21115331552868841497225,26538674310539449672329]

private theorem v5_57_65_1 : prune 5 [65,57] [117,119,125,134,135] hints5_57_65_1 = [] := by decide +kernel

private def hints5_57_65_2 : List ℕ := [53507814146302814134921]

private theorem v5_57_65_2 : prune 5 [65,57] [145] hints5_57_65_2 = [] := by decide +kernel

private def g5_57_65 : Guide := .node (hints5_57_65_0 ++ hints5_57_65_1 ++ hints5_57_65_2) []

private theorem p5_57_65 : sweep 5 (fun _ => false) 2 g5_57_65 [74,79,89,102,105,117,119,125,134,135,145] [65,57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_57_65_0 (join_pruning (by decide) v5_57_65_1 v5_57_65_2))
  exact rfl

private def hints5_57_74_105_0 : List ℕ := [26834565095487097835009]

private theorem v5_57_74_105_0 : prune 5 [105,74,57] [135] hints5_57_74_105_0 = [] := by decide +kernel

private def g5_57_74_105 : Guide := .node (hints5_57_74_105_0) []

private theorem p5_57_74_105 : sweep 5 (fun _ => false) 1 g5_57_74_105 [135] [105,74,57] = true := by
  apply node_checked (good := []) v5_57_74_105_0
  exact rfl

private def hints5_57_74_0 : List ℕ := [13851753657827563586340,160587821837115934802141,208461207459460910822167,0,106476441098503571703140]

private theorem v5_57_74_0 : prune 5 [74,57] [79,89,102,105,117] hints5_57_74_0 = [105] := by decide +kernel

private def hints5_57_74_1 : List ℕ := [101359409714012963276132,69262074791562366748004,21330301422767138473316,0,10705643369055287575908]

private theorem v5_57_74_1 : prune 5 [74,57] [119,125,134,135,145] hints5_57_74_1 = [135] := by decide +kernel

private def g5_57_74 : Guide := .node (hints5_57_74_0 ++ hints5_57_74_1) [(105,g5_57_74_105)]

private theorem p5_57_74 : sweep 5 (fun _ => false) 2 g5_57_74 [79,89,102,105,117,119,125,134,135,145] [74,57] = true := by
  apply node_checked (good := [105,135]) (join_pruning (by decide) v5_57_74_0 v5_57_74_1)
  exact (check_cons p5_57_74_105 (check_cons rfl rfl))

private def hints5_57_79_0 : List ℕ := [160562151305465621294422,13851755107533656878445,74871826416342934523393,15017340563897259044182,36489350665695177125206]

private theorem v5_57_79_0 : prune 5 [79,57] [89,102,105,117,119] hints5_57_79_0 = [] := by decide +kernel

private def hints5_57_79_1 : List ℕ := [10073613152143099211094,21104766108221411077462,26528108865892019252566,53497248701655383715158]

private theorem v5_57_79_1 : prune 5 [79,57] [125,134,135,145] hints5_57_79_1 = [] := by decide +kernel

private def g5_57_79 : Guide := .node (hints5_57_79_0 ++ hints5_57_79_1) []

private theorem p5_57_79 : sweep 5 (fun _ => false) 2 g5_57_79 [89,102,105,117,119,125,134,135,145] [79,57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_57_79_0 v5_57_79_1)
  exact rfl

private def hints5_57_89_0 : List ℕ := [24846013293090125834192,122392395954689258039673,15023906812174369853521,160564915485550599898468,67642459543919302027081]

private theorem v5_57_89_0 : prune 5 [89,57] [102,105,117,119,125] hints5_57_89_0 = [] := by decide +kernel

private def hints5_57_89_1 : List ℕ := [48037898634877721544036,160563699513651209866638,10705642790162420368740]

private theorem v5_57_89_1 : prune 5 [89,57] [134,135,145] hints5_57_89_1 = [] := by decide +kernel

private def g5_57_89 : Guide := .node (hints5_57_89_0 ++ hints5_57_89_1) []

private theorem p5_57_89 : sweep 5 (fun _ => false) 2 g5_57_89 [102,105,117,119,125,134,135,145] [89,57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_57_89_0 v5_57_89_1)
  exact rfl

private def hints5_57_102_0 : List ℕ := [122392397237504897732097,208450043036180691477322,208452664131163821107753,208456661439750650344215,48060767220543446725399]

private theorem v5_57_102_0 : prune 5 [102,57] [105,117,119,125,134] hints5_57_102_0 = [] := by decide +kernel

private def hints5_57_102_1 : List ℕ := [208451448905812015461176,80231889367778509337367]

private theorem v5_57_102_1 : prune 5 [102,57] [135,145] hints5_57_102_1 = [] := by decide +kernel

private def g5_57_102 : Guide := .node (hints5_57_102_0 ++ hints5_57_102_1) []

private theorem p5_57_102 : sweep 5 (fun _ => false) 2 g5_57_102 [105,117,119,125,134,135,145] [102,57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_57_102_0 v5_57_102_1)
  exact rfl

private def hints5_57_105_0 : List ℕ := [122377534490041207524865,122380156283058056506881,74865342531402753412609,48037899450715346865665,26830705510606441319937]

private theorem v5_57_105_0 : prune 5 [105,57] [117,119,125,134,135] hints5_57_105_0 = [] := by decide +kernel

private def hints5_57_105_1 : List ℕ := [74859501362686053879297]

private theorem v5_57_105_1 : prune 5 [105,57] [145] hints5_57_105_1 = [] := by decide +kernel

private def g5_57_105 : Guide := .node (hints5_57_105_0 ++ hints5_57_105_1) []

private theorem p5_57_105 : sweep 5 (fun _ => false) 2 g5_57_105 [117,119,125,134,135,145] [105,57] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_57_105_0 v5_57_105_1)
  exact rfl

private def hints5_57_117_0 : List ℕ := [101354669077114661175705,37374333199907480888676,48042469004421966554468,15038461416063397299616,10705642006084884325732]

private theorem v5_57_117_0 : prune 5 [117,57] [119,125,134,135,145] hints5_57_117_0 = [] := by decide +kernel

private def g5_57_117 : Guide := .node (hints5_57_117_0) []

private theorem p5_57_117 : sweep 5 (fun _ => false) 2 g5_57_117 [119,125,134,135,145] [117,57] = true := by
  apply node_checked (good := []) v5_57_117_0
  exact rfl

private def hints5_57_119_0 : List ℕ := [10080179400399805866979,48037898170758069183844,69493249921653993669903,10705642326168510959435]

private theorem v5_57_119_0 : prune 5 [119,57] [125,134,135,145] hints5_57_119_0 = [] := by decide +kernel

private def g5_57_119 : Guide := .node (hints5_57_119_0) []

private theorem p5_57_119 : sweep 5 (fun _ => false) 2 g5_57_119 [125,134,135,145] [119,57] = true := by
  apply node_checked (good := []) v5_57_119_0
  exact rfl

private def hints5_57_125_0 : List ℕ := [69257334388860043863455,10094734004309237465953,21406676532210032403812]

private theorem v5_57_125_0 : prune 5 [125,57] [134,135,145] hints5_57_125_0 = [] := by decide +kernel

private def g5_57_125 : Guide := .node (hints5_57_125_0) []

private theorem p5_57_125 : sweep 5 (fun _ => false) 2 g5_57_125 [134,135,145] [125,57] = true := by
  apply node_checked (good := []) v5_57_125_0
  exact rfl

private def hints5_57_134_0 : List ℕ := [26549229718058157506842,10701688419007366915428]

private theorem v5_57_134_0 : prune 5 [134,57] [135,145] hints5_57_134_0 = [] := by decide +kernel

private def g5_57_134 : Guide := .node (hints5_57_134_0) []

private theorem p5_57_134 : sweep 5 (fun _ => false) 2 g5_57_134 [135,145] [134,57] = true := by
  apply node_checked (good := []) v5_57_134_0
  exact rfl

private def hints5_57_135_0 : List ℕ := [53518369553821521970022]

private theorem v5_57_135_0 : prune 5 [135,57] [145] hints5_57_135_0 = [] := by decide +kernel

private def g5_57_135 : Guide := .node (hints5_57_135_0) []

private theorem p5_57_135 : sweep 5 (fun _ => false) 2 g5_57_135 [145] [135,57] = true := by
  apply node_checked (good := []) v5_57_135_0
  exact rfl

private def hints5_57_0 : List ℕ := [67642465159674922453322,127881087055157718190994,208418265637091552928245,0,203254483340286226278452]

private theorem v5_57_0 : prune 5 [57] [58,62,63,65,70] hints5_57_0 = [65] := by decide +kernel

private def hints5_57_1 : List ℕ := [100403876292560849323077,197920009083976290829520,0,192663476182941843622817,0]

private theorem v5_57_1 : prune 5 [57] [71,72,74,77,79] hints5_57_1 = [74,79] := by decide +kernel

private def hints5_57_2 : List ℕ := [67627439872133904010583,67642459376949974405344,0,133540957835122879270822,67642459376950379484242]

private theorem v5_57_2 : prune 5 [57] [80,86,89,91,92] hints5_57_2 = [89] := by decide +kernel

private def hints5_57_3 : List ℕ := [137694753874279140161329,79590221207026843552840,197611904322668996629269,0,213875347707277746333028]

private theorem v5_57_3 : prune 5 [57] [97,99,100,102,103] hints5_57_3 = [102] := by decide +kernel

private def hints5_57_4 : List ℕ := [0,20403914904123785123025,149493576909997288588644,0,0]

private theorem v5_57_4 : prune 5 [57] [105,109,110,117,119] hints5_57_4 = [105,117,119] := by decide +kernel

private def hints5_57_5 : List ℕ := [1227712282081216034973541732,258768457835160783155062116,53314288553951438529892,42507112959261713327460,128467630337050408871268]

private theorem v5_57_5 : prune 5 [57] [120,121,122,123,124] hints5_57_5 = [] := by decide +kernel

private def hints5_57_6 : List ℕ := [0,80177363640577076008165,26714790271728336277165,42872806450417951008100,0]

private theorem v5_57_6 : prune 5 [57] [125,129,132,133,134] hints5_57_6 = [125,134] := by decide +kernel

private def hints5_57_7 : List ℕ := [0,16013053751409337394532,31976517629002342240361,0,21442308026199857653092]

private theorem v5_57_7 : prune 5 [57] [135,138,141,145,146] hints5_57_7 = [135,145] := by decide +kernel

private def g5_57 : Guide := .node (hints5_57_0 ++ hints5_57_1 ++ hints5_57_2 ++ hints5_57_3 ++ hints5_57_4 ++ hints5_57_5 ++ hints5_57_6 ++ hints5_57_7) [(65,g5_57_65), (74,g5_57_74), (79,g5_57_79), (89,g5_57_89), (102,g5_57_102), (105,g5_57_105), (117,g5_57_117), (119,g5_57_119), (125,g5_57_125), (134,g5_57_134), (135,g5_57_135)]

private theorem p5_57 : sweep 5 (fun _ => false) 3 g5_57 [58,62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [57] = true := by
  apply node_checked (good := [65,74,79,89,102,105,117,119,125,134,135,145]) (join_pruning (by decide) v5_57_0 (join_pruning (by decide) v5_57_1 (join_pruning (by decide) v5_57_2 (join_pruning (by decide) v5_57_3 (join_pruning (by decide) v5_57_4 (join_pruning (by decide) v5_57_5 (join_pruning (by decide) v5_57_6 v5_57_7)))))))
  exact (check_cons p5_57_65 (check_cons p5_57_74 (check_cons p5_57_79 (check_cons p5_57_89 (check_cons p5_57_102 (check_cons p5_57_105 (check_cons p5_57_117 (check_cons p5_57_119 (check_cons p5_57_125 (check_cons p5_57_134 (check_cons p5_57_135 (check_cons rfl rfl))))))))))))

private def hints5_58_0 : List ℕ := [191973519336259340878176,208418264837629222504778,149589635217036634917194,149589635217231870067634,40599536509194110355786]

private theorem v5_58_0 : prune 5 [58] [62,63,65,70,71] hints5_58_0 = [] := by decide +kernel

private def hints5_58_1 : List ℕ := [191198755207753251326282,191973518299969617611098,46539388264717341346122,149589635217027510487370,191973630972973448759626]

private theorem v5_58_1 : prune 5 [58] [72,74,77,79,80] hints5_58_1 = [] := by decide +kernel

private def hints5_58_2 : List ℕ := [191973631613104570894666,160587820155538719557962,191980242911101217327434,106461147586497090095434,191967187127514107210058]

private theorem v5_58_2 : prune 5 [58] [86,89,91,92,97] hints5_58_2 = [] := by decide +kernel

private def hints5_58_3 : List ℕ := [191966535133946098309061,85062923908644981614922,191973520387136953436490,191960615747836601878858,74875146058551040854346]

private theorem v5_58_3 : prune 5 [58] [99,100,102,103,105] hints5_58_3 = [] := by decide +kernel

private def hints5_58_4 : List ℕ := [14873792830189216909642,203368580140894085105994,191958653136073696135498,149589633722455596910922,106793187312570006948170]

private theorem v5_58_4 : prune 5 [58] [109,110,117,119,120] hints5_58_4 = [] := by decide +kernel

private def hints5_58_5 : List ℕ := [191960651700217562712394,191961942440556908955978,47633336032387913402698,128467632189569031391562,149574657066765962365258]

private theorem v5_58_5 : prune 5 [58] [121,122,123,124,125] hints5_58_5 = [] := by decide +kernel

private def hints5_58_6 : List ℕ := [149567436441964962040138,32004914677330065934666,21079843773864330481326,149589635324993794394442,0]

private theorem v5_58_6 : prune 5 [58] [129,132,133,134,135] hints5_58_6 = [135] := by decide +kernel

private def hints5_58_7 : List ℕ := [149573356329117140568394,149570103927542690793802,149572734029725075163466,58905442979811975678282]

private theorem v5_58_7 : prune 5 [58] [138,141,145,146] hints5_58_7 = [] := by decide +kernel

private def g5_58 : Guide := .node (hints5_58_0 ++ hints5_58_1 ++ hints5_58_2 ++ hints5_58_3 ++ hints5_58_4 ++ hints5_58_5 ++ hints5_58_6 ++ hints5_58_7) []

private theorem p5_58 : sweep 5 (fun _ => false) 3 g5_58 [62,63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [58] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_58_0 (join_pruning (by decide) v5_58_1 (join_pruning (by decide) v5_58_2 (join_pruning (by decide) v5_58_3 (join_pruning (by decide) v5_58_4 (join_pruning (by decide) v5_58_5 (join_pruning (by decide) v5_58_6 v5_58_7)))))))
  exact (check_cons rfl rfl)

private def hints5_62_0 : List ℕ := [127892839935058153455824,213813374448431738424210,213813411224994173455250,62281163110243664890770,192499427930413964888978]

private theorem v5_62_0 : prune 5 [62] [63,65,70,71,72] hints5_62_0 = [] := by decide +kernel

private def hints5_62_1 : List ℕ := [0,213813373654132096535442,13844543157839592082322,127873857897479316245394,85091336463385324817298]

private theorem v5_62_1 : prune 5 [62] [74,77,79,80,86] hints5_62_1 = [74] := by decide +kernel

private def hints5_62_2 : List ℕ := [24836902742795207462874,191890062661630968515474,127885823961914797396314,78997232394223959706514,79590221356885311903101]

private theorem v5_62_2 : prune 5 [62] [89,91,92,97,99] hints5_62_2 = [] := by decide +kernel

private def hints5_62_3 : List ℕ := [101319899853913659837330,127890923565338360990650,25647969510487242201033,127887769373359410547602,14873791949480401865618]

private theorem v5_62_3 : prune 5 [62] [100,102,103,105,109] hints5_62_3 = [] := by decide +kernel

private def hints5_62_4 : List ℕ := [149508023591629006605202,58551799994898709253010,101362021801689390812050,48122142346526524738450,31398864075800122788754]

private theorem v5_62_4 : prune 5 [62] [110,117,119,120,121] hints5_62_4 = [] := by decide +kernel

private def hints5_62_5 : List ℕ := [53314288553969731799954,47633336032280403807122,213813373840499317443474,69264686879238794283922,127874065411175019744146]

private theorem v5_62_5 : prune 5 [62] [122,123,124,125,129] hints5_62_5 = [] := by decide +kernel

private def hints5_62_6 : List ℕ := [213813373522740457016210,127886491960750260390802,213800342019668590758802,26837178144136685718418,213799043709741443091346]

private theorem v5_62_6 : prune 5 [62] [132,133,134,135,138] hints5_62_6 = [] := by decide +kernel

private def hints5_62_7 : List ℕ := [10604043840858373262226,213804295939348375571346,58897620227151723531154]

private theorem v5_62_7 : prune 5 [62] [141,145,146] hints5_62_7 = [] := by decide +kernel

private def g5_62 : Guide := .node (hints5_62_0 ++ hints5_62_1 ++ hints5_62_2 ++ hints5_62_3 ++ hints5_62_4 ++ hints5_62_5 ++ hints5_62_6 ++ hints5_62_7) []

private theorem p5_62 : sweep 5 (fun _ => false) 3 g5_62 [63,65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [62] = true := by
  apply node_checked (good := [74]) (join_pruning (by decide) v5_62_0 (join_pruning (by decide) v5_62_1 (join_pruning (by decide) v5_62_2 (join_pruning (by decide) v5_62_3 (join_pruning (by decide) v5_62_4 (join_pruning (by decide) v5_62_5 (join_pruning (by decide) v5_62_6 v5_62_7)))))))
  exact (check_cons rfl rfl)

private def hints5_63_74_0 : List ℕ := [101359409713915379819000,0]

private theorem v5_63_74_0 : prune 5 [74,63] [119,135] hints5_63_74_0 = [135] := by decide +kernel

private def g5_63_74 : Guide := .node (hints5_63_74_0) []

private theorem p5_63_74 : sweep 5 (fun _ => false) 2 g5_63_74 [119,135] [74,63] = true := by
  apply node_checked (good := [135]) v5_63_74_0
  exact (check_cons rfl rfl)

private def hints5_63_119_0 : List ℕ := [26678446839039902287119]

private theorem v5_63_119_0 : prune 5 [119,63] [135] hints5_63_119_0 = [] := by decide +kernel

private def g5_63_119 : Guide := .node (hints5_63_119_0) []

private theorem p5_63_119 : sweep 5 (fun _ => false) 2 g5_63_119 [135] [119,63] = true := by
  apply node_checked (good := []) v5_63_119_0
  exact rfl

private def hints5_63_0 : List ℕ := [208418264121964525035731,208418264837629222529076,1342854938617924995615670927,208434654640639272190459,0]

private theorem v5_63_0 : prune 5 [63] [65,70,71,72,74] hints5_63_0 = [74] := by decide +kernel

private def hints5_63_1 : List ℕ := [208434677158647395246584,208421528994662104108374,208412342604119249415656,56930936373416263937808,208438676355184886484755]

private theorem v5_63_1 : prune 5 [63] [77,79,80,86,89] hints5_63_1 = [] := by decide +kernel

private def hints5_63_2 : List ℕ := [191890062661640804831142,208418264837629248843832,208421682841165351555423,208436747557793133339128,100652385959018057872766]

private theorem v5_63_2 : prune 5 [63] [91,92,97,99,100] hints5_63_2 = [] := by decide +kernel

private def hints5_63_3 : List ℕ := [208473651732643833066263,31104341363937305892663,74882329133832797624413,20403914593963962147320,208412477321898834133496]

private theorem v5_63_3 : prune 5 [63] [102,103,105,109,110] hints5_63_3 = [] := by decide +kernel

private def hints5_63_4 : List ℕ := [208418461981233334821368,0,25832393932409430543163,31398864075762356036088,26199498026114541527544]

private theorem v5_63_4 : prune 5 [63] [117,119,120,121,122] hints5_63_4 = [119] := by decide +kernel

private def hints5_63_5 : List ℕ := [208416503401332913148281,1707342392455514398341571064,37398544477817472131576,208412549379492834905335,32012095290207899329016]

private theorem v5_63_5 : prune 5 [63] [123,124,125,129,132] hints5_63_5 = [] := by decide +kernel

private def hints5_63_6 : List ℕ := [42895674375610151051768,208413892750107634934264,0,15963428587095868416504,31971948733632228205048]

private theorem v5_63_6 : prune 5 [63] [133,134,135,138,141] hints5_63_6 = [135] := by decide +kernel

private def hints5_63_7 : List ℕ := [10724553194296053441016,21442308026180384170488]

private theorem v5_63_7 : prune 5 [63] [145,146] hints5_63_7 = [] := by decide +kernel

private def g5_63 : Guide := .node (hints5_63_0 ++ hints5_63_1 ++ hints5_63_2 ++ hints5_63_3 ++ hints5_63_4 ++ hints5_63_5 ++ hints5_63_6 ++ hints5_63_7) [(74,g5_63_74), (119,g5_63_119)]

private theorem p5_63 : sweep 5 (fun _ => false) 3 g5_63 [65,70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [63] = true := by
  apply node_checked (good := [74,119,135]) (join_pruning (by decide) v5_63_0 (join_pruning (by decide) v5_63_1 (join_pruning (by decide) v5_63_2 (join_pruning (by decide) v5_63_3 (join_pruning (by decide) v5_63_4 (join_pruning (by decide) v5_63_5 (join_pruning (by decide) v5_63_6 v5_63_7)))))))
  exact (check_cons p5_63_74 (check_cons p5_63_119 (check_cons rfl rfl)))

private def hints5_65_71_0 : List ℕ := [192480930024983909482857,62281162393016544887145,40586423699957334483897,29567061167822263738729,40586468422257342005609]

private theorem v5_65_71_0 : prune 5 [71,65] [72,74,77,79,80] hints5_65_71_0 = [] := by decide +kernel

private def hints5_65_71_1 : List ℕ := [62294251285622414156137,62279795140961554293097,208348566334409382330729,25648576943412119978345,62281162390267757409195]

private theorem v5_65_71_1 : prune 5 [71,65] [91,92,99,103,105] hints5_65_71_1 = [] := by decide +kernel

private def hints5_65_71_2 : List ℕ := [40606837082409517916521,15023252356955418247529,62281162390267776803177,62281165288955034845545,10079524945201258414441]

private theorem v5_65_71_2 : prune 5 [71,65] [109,117,119,124,125] hints5_65_71_2 = [] := by decide +kernel

private def hints5_65_71_3 : List ℕ := [15576654679166704796009,21073784413132151177577,21110677901279570280809,26534020658950178455913,62281162390267799585129]

private theorem v5_65_71_3 : prune 5 [71,65] [132,133,134,135,145] hints5_65_71_3 = [] := by decide +kernel

private def hints5_65_71_4 : List ℕ := [85637388671115581833577]

private theorem v5_65_71_4 : prune 5 [71,65] [146] hints5_65_71_4 = [] := by decide +kernel

private def g5_65_71 : Guide := .node (hints5_65_71_0 ++ hints5_65_71_1 ++ hints5_65_71_2 ++ hints5_65_71_3 ++ hints5_65_71_4) []

private theorem p5_65_71 : sweep 5 (fun _ => false) 2 g5_65_71 [72,74,77,79,80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [71,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_71_0 (join_pruning (by decide) v5_65_71_1 (join_pruning (by decide) v5_65_71_2 (join_pruning (by decide) v5_65_71_3 v5_65_71_4))))
  exact rfl

private def hints5_65_72_0 : List ℕ := [191183011339297480376540,191187734741773061513873,19039980851294791977049,191183731199552908330200,133540957110889543419668]

private theorem v5_65_72_0 : prune 5 [72,65] [74,77,79,80,91] hints5_65_72_0 = [] := by decide +kernel

private def hints5_65_72_1 : List ℕ := [144424450545985256466196,79602591870969863375364,57687859911402916054804,74880225388100218160916,14873791073719389161236]

private theorem v5_65_72_1 : prune 5 [72,65] [92,99,103,105,109] hints5_65_72_1 = [] := by decide +kernel

private def hints5_65_72_2 : List ℕ := [15038987612986432718612,191184379796338304518825,191209388209782128281364,10095260201232272885524,15592389935197719267092]

private theorem v5_65_72_2 : prune 5 [72,65] [117,119,124,125,132] hints5_65_72_2 = [] := by decide +kernel

private def hints5_65_72_3 : List ℕ := [21089519669163165648660,144055515664511036720916,26549755914981192926996,53518895750744557389588,191212099376757805319956]

private theorem v5_65_72_3 : prune 5 [72,65] [133,134,135,145,146] hints5_65_72_3 = [] := by decide +kernel

private def g5_65_72 : Guide := .node (hints5_65_72_0 ++ hints5_65_72_1 ++ hints5_65_72_2 ++ hints5_65_72_3) []

private theorem p5_65_72 : sweep 5 (fun _ => false) 2 g5_65_72 [74,77,79,80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [72,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_72_0 (join_pruning (by decide) v5_65_72_1 (join_pruning (by decide) v5_65_72_2 v5_65_72_3)))
  exact rfl

private def hints5_65_74_105_0 : List ℕ := [74861341870149612774764,26830704701131932206444]

private theorem v5_65_74_105_0 : prune 5 [105,74,65] [119,135] hints5_65_74_105_0 = [] := by decide +kernel

private def g5_65_74_105 : Guide := .node (hints5_65_74_105_0) []

private theorem p5_65_74_105 : sweep 5 (fun _ => false) 1 g5_65_74_105 [119,135] [105,74,65] = true := by
  apply node_checked (good := []) v5_65_74_105_0
  exact rfl

private def hints5_65_74_119_0 : List ℕ := [106479061212487785506156]

private theorem v5_65_74_119_0 : prune 5 [119,74,65] [135] hints5_65_74_119_0 = [] := by decide +kernel

private def g5_65_74_119 : Guide := .node (hints5_65_74_119_0) []

private theorem p5_65_74_119 : sweep 5 (fun _ => false) 1 g5_65_74_119 [135] [119,74,65] = true := by
  apply node_checked (good := []) v5_65_74_119_0
  exact rfl

private def hints5_65_74_0 : List ℕ := [191372202176434384126609,928612230256843935003435541284,106479544058247348322674,133530531852247006233964,106485541892586811622773]

private theorem v5_65_74_0 : prune 5 [74,65] [77,79,80,91,92] hints5_65_74_0 = [] := by decide +kernel

private def hints5_65_74_1 : List ℕ := [106484321416852555008516,106478403710061519734124,0,20403914594170347095404,58562963302273148159340]

private theorem v5_65_74_1 : prune 5 [74,65] [99,103,105,109,117] hints5_65_74_1 = [105] := by decide +kernel

private def hints5_65_74_2 : List ℕ := [0,128476123348779174364524,69262074791357409035628,31999651844377731040620,42872806369327329215852]

private theorem v5_65_74_2 : prune 5 [74,65] [119,124,125,132,133] hints5_65_74_2 = [119] := by decide +kernel

private def hints5_65_74_3 : List ℕ := [21330301422562180760940,0,10705643368850329863532,21442305945294884996460]

private theorem v5_65_74_3 : prune 5 [74,65] [134,135,145,146] hints5_65_74_3 = [135] := by decide +kernel

private def g5_65_74 : Guide := .node (hints5_65_74_0 ++ hints5_65_74_1 ++ hints5_65_74_2 ++ hints5_65_74_3) [(105,g5_65_74_105), (119,g5_65_74_119)]

private theorem p5_65_74 : sweep 5 (fun _ => false) 2 g5_65_74 [77,79,80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [74,65] = true := by
  apply node_checked (good := [105,119,135]) (join_pruning (by decide) v5_65_74_0 (join_pruning (by decide) v5_65_74_1 (join_pruning (by decide) v5_65_74_2 v5_65_74_3)))
  exact (check_cons p5_65_74_105 (check_cons p5_65_74_119 (check_cons rfl rfl)))

private def hints5_65_77_0 : List ℕ := [7836795951233766261393,8412719717066974495377,191906392719251006079633,144406791770973508403857,191372202182402797240977]

private theorem v5_65_77_0 : prune 5 [77,65] [79,80,91,92,99] hints5_65_77_0 = [] := by decide +kernel

private def hints5_65_77_1 : List ℕ := [25664335126980495835793,122399061049513384510097,14891436017286862840465,15039010540523794104977,25811908508922919854737]

private theorem v5_65_77_1 : prune 5 [77,65] [103,105,109,117,119] hints5_65_77_1 = [] := by decide +kernel

private def hints5_65_77_2 : List ℕ := [36899170523032218927761,10095283128769634271889,15592412862735080653457,21089542596700527035025,191384105766865191207569]

private theorem v5_65_77_2 : prune 5 [77,65] [124,125,132,133,134] hints5_65_77_2 = [] := by decide +kernel

private def hints5_65_77_3 : List ℕ := [26549778842518554313361,53518918678281918775953,58905370921984060981905]

private theorem v5_65_77_3 : prune 5 [77,65] [135,145,146] hints5_65_77_3 = [] := by decide +kernel

private def g5_65_77 : Guide := .node (hints5_65_77_0 ++ hints5_65_77_1 ++ hints5_65_77_2 ++ hints5_65_77_3) []

private theorem p5_65_77 : sweep 5 (fun _ => false) 2 g5_65_77 [79,80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [77,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_77_0 (join_pruning (by decide) v5_65_77_1 (join_pruning (by decide) v5_65_77_2 v5_65_77_3)))
  exact rfl

private def hints5_65_79_0 : List ℕ := [19074889694133336350946,148798468505533219021761,19187556730935630809177,13837999022616196360708,31103552739085338200153]

private theorem v5_65_79_0 : prune 5 [79,65] [80,91,92,99,103] hints5_65_79_0 = [] := by decide +kernel

private def hints5_65_79_1 : List ℕ := [74859229681924394633305,14944207501173956724825,15017991906810609191001,19187554803991966329513,19211946541801246738521]

private theorem v5_65_79_1 : prune 5 [79,65] [105,109,117,119,124] hints5_65_79_1 = [] := by decide +kernel

private def hints5_65_79_2 : List ℕ := [10074264495056449357913,15571394229021895739481,21068523962987342121049,21105417451134761224281,26528760208805369399385]

private theorem v5_65_79_2 : prune 5 [79,65] [125,132,133,134,135] hints5_65_79_2 = [] := by decide +kernel

private def hints5_65_79_3 : List ℕ := [53497900044568733861977,85632128220970772777049]

private theorem v5_65_79_3 : prune 5 [79,65] [145,146] hints5_65_79_3 = [] := by decide +kernel

private def g5_65_79 : Guide := .node (hints5_65_79_0 ++ hints5_65_79_1 ++ hints5_65_79_2 ++ hints5_65_79_3) []

private theorem p5_65_79 : sweep 5 (fun _ => false) 2 g5_65_79 [80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [79,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_79_0 (join_pruning (by decide) v5_65_79_1 (join_pruning (by decide) v5_65_79_2 v5_65_79_3)))
  exact rfl

private def hints5_65_80_0 : List ℕ := [57596369206033084739048,176511440386701366816232,79580210654428805499686,25647968557200996199912,176506756643088901500392]

private theorem v5_65_80_0 : prune 5 [80,65] [91,92,99,103,105] hints5_65_80_0 = [] := by decide +kernel

private def hints5_65_80_1 : List ℕ := [46819514727799206342120,15026625152814889987560,25790223670845850323625,176500339013619898543592,69250306939927341985256]

private theorem v5_65_80_1 : prune 5 [80,65] [109,117,119,124,125] hints5_65_80_1 = [] := by decide +kernel

private def hints5_65_80_2 : List ℕ := [31988554947378525924840,111919445436666992553448,48037897831449941405160,176501685589908482321896,176504977721236090154472]

private theorem v5_65_80_2 : prune 5 [80,65] [132,133,134,135,145] hints5_65_80_2 = [] := by decide +kernel

private def hints5_65_80_3 : List ℕ := [21445569672909038972392]

private theorem v5_65_80_3 : prune 5 [80,65] [146] hints5_65_80_3 = [] := by decide +kernel

private def g5_65_80 : Guide := .node (hints5_65_80_0 ++ hints5_65_80_1 ++ hints5_65_80_2 ++ hints5_65_80_3) []

private theorem p5_65_80 : sweep 5 (fun _ => false) 2 g5_65_80 [91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [80,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_80_0 (join_pruning (by decide) v5_65_80_1 (join_pruning (by decide) v5_65_80_2 v5_65_80_3)))
  exact rfl

private def hints5_65_91_0 : List ℕ := [191890063308596049915960,57593678051085257632260,31108241315081007449931,74880311531028098428838,20403914593896708229809]

private theorem v5_65_91_0 : prune 5 [91,65] [92,99,103,105,109] hints5_65_91_0 = [] := by decide +kernel

private def hints5_65_91_1 : List ℕ := [9710018189577927577417,69486739567965468150441,36916912227657171709862,191890062661533459335727,26586735546056492298150]

private theorem v5_65_91_1 : prune 5 [91,65] [117,119,124,125,132] hints5_65_91_1 = [] := by decide +kernel

private def hints5_65_91_2 : List ℕ := [21089605812091045916582,21110107485672708353958,26549842057909100662013,21421647205417817845724,21442308026160775278502]

private theorem v5_65_91_2 : prune 5 [91,65] [133,134,135,145,146] hints5_65_91_2 = [] := by decide +kernel

private def g5_65_91 : Guide := .node (hints5_65_91_0 ++ hints5_65_91_1 ++ hints5_65_91_2) []

private theorem p5_65_91 : sweep 5 (fun _ => false) 2 g5_65_91 [92,99,103,105,109,117,119,124,125,132,133,134,135,145,146] [91,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_91_0 (join_pruning (by decide) v5_65_91_1 v5_65_91_2))
  exact rfl

private def hints5_65_92_0 : List ℕ := [89580332116211260934660,25648014723524825493560,122386635939433375270880,89583107219758925679135,58551799989853428846238]

private theorem v5_65_92_0 : prune 5 [92,65] [99,103,105,109,117] hints5_65_92_0 = [] := by decide +kernel

private def hints5_65_92_1 : List ℕ := [25799483314181232855721,36896431041696792416924,69250308070254897573944,31988556077706081513528,144403685499236567265336]

private theorem v5_65_92_1 : prune 5 [92,65] [119,124,125,132,133] hints5_65_92_1 = [] := by decide +kernel

private def hints5_65_92_2 : List ℕ := [48037898961777496993848,144404352031981418098744,10705643117062195818552,58892945490641031311416]

private theorem v5_65_92_2 : prune 5 [92,65] [134,135,145,146] hints5_65_92_2 = [] := by decide +kernel

private def g5_65_92 : Guide := .node (hints5_65_92_0 ++ hints5_65_92_1 ++ hints5_65_92_2) []

private theorem p5_65_92 : sweep 5 (fun _ => false) 2 g5_65_92 [99,103,105,109,117,119,124,125,132,133,134,135,145,146] [92,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_92_0 (join_pruning (by decide) v5_65_92_1 v5_65_92_2))
  exact rfl

private def hints5_65_99_0 : List ℕ := [69329903714222854269444,90435654072725241768452,20403914594170347096580,58551799014007241894404,79582402309127333554692]

private theorem v5_65_99_0 : prune 5 [99,65] [103,105,109,117,119] hints5_65_99_0 = [] := by decide +kernel

private def hints5_65_99_1 : List ℕ := [36903205748327199705604,69260115725519502871044,15578767601306349638453,21187901705172364724740,48046361076493471877636]

private theorem v5_65_99_1 : prune 5 [99,65] [124,125,132,133,134] hints5_65_99_1 = [] := by decide +kernel

private def hints5_65_99_2 : List ℕ := [26832605391727487519236,21409262634056879344132,90435657381185318455812]

private theorem v5_65_99_2 : prune 5 [99,65] [135,145,146] hints5_65_99_2 = [] := by decide +kernel

private def g5_65_99 : Guide := .node (hints5_65_99_0 ++ hints5_65_99_1 ++ hints5_65_99_2) []

private theorem p5_65_99 : sweep 5 (fun _ => false) 2 g5_65_99 [103,105,109,117,119,124,125,132,133,134,135,145,146] [99,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_99_0 (join_pruning (by decide) v5_65_99_1 v5_65_99_2))
  exact rfl

private def hints5_65_103_0 : List ℕ := [74865350574125350551949,435541174531531951526518996,58922697488158028865748,69474235075080828807849,15499061938889472773217]

private theorem v5_65_103_0 : prune 5 [103,65] [105,109,117,119,124] hints5_65_103_0 = [] := by decide +kernel

private def hints5_65_103_1 : List ℕ := [10075053125298598612233,31988555125040300007636,42872805164873413664980,21106206081595085005012,213874789260905844122253]

private theorem v5_65_103_1 : prune 5 [103,65] [125,132,133,134,135] hints5_65_103_1 = [] := by decide +kernel

private def hints5_65_103_2 : List ℕ := [10705642164396414312660,25648017056138715109613]

private theorem v5_65_103_2 : prune 5 [103,65] [145,146] hints5_65_103_2 = [] := by decide +kernel

private def g5_65_103 : Guide := .node (hints5_65_103_0 ++ hints5_65_103_1 ++ hints5_65_103_2) []

private theorem p5_65_103 : sweep 5 (fun _ => false) 2 g5_65_103 [105,109,117,119,124,125,132,133,134,135,145,146] [103,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_103_0 (join_pruning (by decide) v5_65_103_1 v5_65_103_2))
  exact rfl

private def hints5_65_105_0 : List ℕ := [20410411016498227618193,74864034887516437514049,74860035826257675332265,128472263764261983068372,74865340857741095898065]

private theorem v5_65_105_0 : prune 5 [105,65] [109,117,119,124,125] hints5_65_105_0 = [] := by decide +kernel

private def hints5_65_105_1 : List ℕ := [32180259700412961431764,42879371346727385080020,48037899450728571117780,0,74859501362561087608633]

private theorem v5_65_105_1 : prune 5 [105,65] [132,133,134,135,145] hints5_65_105_1 = [135] := by decide +kernel

private def hints5_65_105_2 : List ℕ := [74859504920354830268363]

private theorem v5_65_105_2 : prune 5 [105,65] [146] hints5_65_105_2 = [] := by decide +kernel

private def g5_65_105 : Guide := .node (hints5_65_105_0 ++ hints5_65_105_1 ++ hints5_65_105_2) []

private theorem p5_65_105 : sweep 5 (fun _ => false) 2 g5_65_105 [109,117,119,124,125,132,133,134,135,145,146] [105,65] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_65_105_0 (join_pruning (by decide) v5_65_105_1 v5_65_105_2))
  exact (check_cons rfl rfl)

private def hints5_65_109_0 : List ℕ := [58921391283931461616893,69476928091661941770921,15497755734146757042388,10074412976476148867284,15571542710441595248852]

private theorem v5_65_109_0 : prune 5 [109,65] [117,119,124,125,132] hints5_65_109_0 = [] := by decide +kernel

private def hints5_65_109_1 : List ℕ := [21068672444679461703197,20403916042504496619732,26528908690225068908756,21400713837733771646197,58884497795874144526548]

private theorem v5_65_109_1 : prune 5 [109,65] [133,134,135,145,146] hints5_65_109_1 = [] := by decide +kernel

private def g5_65_109 : Guide := .node (hints5_65_109_0 ++ hints5_65_109_1) []

private theorem p5_65_109 : sweep 5 (fun _ => false) 2 g5_65_109 [117,119,124,125,132,133,134,135,145,146] [109,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_109_0 v5_65_109_1)
  exact rfl

private def hints5_65_117_125_0 : List ℕ := [37375715731230082310356]

private theorem v5_65_117_125_0 : prune 5 [125,117,65] [145] hints5_65_117_125_0 = [] := by decide +kernel

private def g5_65_117_125 : Guide := .node (hints5_65_117_125_0) []

private theorem p5_65_117_125 : sweep 5 (fun _ => false) 1 g5_65_117_125 [145] [125,117,65] = true := by
  apply node_checked (good := []) v5_65_117_125_0
  exact rfl

private def hints5_65_117_0 : List ℕ := [58552906657076742400681,58554469513739392622804,0,26718032863364339835092,42872805006482666588565]

private theorem v5_65_117_0 : prune 5 [117,65] [119,124,125,132,133] hints5_65_117_0 = [125] := by decide +kernel

private def hints5_65_117_1 : List ℕ := [48042469004560923992276,26681139366987088692640,0,58557153659157704974548]

private theorem v5_65_117_1 : prune 5 [117,65] [134,135,145,146] hints5_65_117_1 = [145] := by decide +kernel

private def g5_65_117 : Guide := .node (hints5_65_117_0 ++ hints5_65_117_1) [(125,g5_65_117_125)]

private theorem p5_65_117 : sweep 5 (fun _ => false) 2 g5_65_117 [119,124,125,132,133,134,135,145,146] [117,65] = true := by
  apply node_checked (good := [125,145]) (join_pruning (by decide) v5_65_117_0 v5_65_117_1)
  exact (check_cons p5_65_117_125 (check_cons rfl rfl))

private def hints5_65_119_0 : List ℕ := [128467629713627290902740,10074863231417907440297,31988555127178250586793,21069330107320622877353,21106225382753780271785]

private theorem v5_65_119_0 : prune 5 [119,65] [124,125,132,133,134] hints5_65_119_0 = [] := by decide +kernel

private def hints5_65_119_1 : List ℕ := [218539871461697361979566761,10705642166534385512267,58885155458425206172329]

private theorem v5_65_119_1 : prune 5 [119,65] [135,145,146] hints5_65_119_1 = [] := by decide +kernel

private def g5_65_119 : Guide := .node (hints5_65_119_0 ++ hints5_65_119_1) []

private theorem p5_65_119 : sweep 5 (fun _ => false) 2 g5_65_119 [124,125,132,133,134,135,145,146] [119,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_119_0 v5_65_119_1)
  exact rfl

private def hints5_65_124_0 : List ℕ := [69253584188844885573904,36920820852562394187020,128490458434456614396472,21107580966605084008660,128466364367608499773652]

private theorem v5_65_124_0 : prune 5 [124,65] [125,132,133,134,135] hints5_65_124_0 = [] := by decide +kernel

private def hints5_65_124_1 : List ℕ := [128465738367260295274708,58886514350736582746324]

private theorem v5_65_124_1 : prune 5 [124,65] [145,146] hints5_65_124_1 = [] := by decide +kernel

private def g5_65_124 : Guide := .node (hints5_65_124_0 ++ hints5_65_124_1) []

private theorem p5_65_124 : sweep 5 (fun _ => false) 2 g5_65_124 [125,132,133,134,135,145,146] [124,65] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_65_124_0 v5_65_124_1)
  exact rfl

private def hints5_65_125_0 : List ℕ := [26719338825359166178427,37375688709808579715284,69266659664655689393567,26682445337211747074913,0]

private theorem v5_65_125_0 : prune 5 [125,65] [132,133,134,135,145] hints5_65_125_0 = [145] := by decide +kernel

private def hints5_65_125_1 : List ℕ := [16090123129228281094356]

private theorem v5_65_125_1 : prune 5 [125,65] [146] hints5_65_125_1 = [] := by decide +kernel

private def g5_65_125 : Guide := .node (hints5_65_125_0 ++ hints5_65_125_1) []

private theorem p5_65_125 : sweep 5 (fun _ => false) 2 g5_65_125 [132,133,134,135,145,146] [125,65] = true := by
  apply node_checked (good := [145]) (join_pruning (by decide) v5_65_125_0 v5_65_125_1)
  exact (check_cons rfl rfl)

private def hints5_65_132_0 : List ℕ := [31989898483273765126422,48037913284015931687336,32174382665982429733076,0,26714790272053003002068]

private theorem v5_65_132_0 : prune 5 [132,65] [133,134,135,145,146] hints5_65_132_0 = [145] := by decide +kernel

private def g5_65_132 : Guide := .node (hints5_65_132_0) []

private theorem p5_65_132 : sweep 5 (fun _ => false) 2 g5_65_132 [133,134,135,145,146] [132,65] = true := by
  apply node_checked (good := [145]) v5_65_132_0
  exact (check_cons rfl rfl)

private def hints5_65_133_0 : List ℕ := [48037897941099096416468,42872806450417922376107,42871540938922631267319,0]

private theorem v5_65_133_0 : prune 5 [133,65] [134,135,145,146] hints5_65_133_0 = [146] := by decide +kernel

private def g5_65_133 : Guide := .node (hints5_65_133_0) []

private theorem p5_65_133 : sweep 5 (fun _ => false) 2 g5_65_133 [134,135,145,146] [133,65] = true := by
  apply node_checked (good := [146]) v5_65_133_0
  exact (check_cons rfl rfl)

private def hints5_65_134_0 : List ℕ := [48038561802362273038618,10701688419146324353236,48045776568965320573944]

private theorem v5_65_134_0 : prune 5 [134,65] [135,145,146] hints5_65_134_0 = [] := by decide +kernel

private def g5_65_134 : Guide := .node (hints5_65_134_0) []

private theorem p5_65_134 : sweep 5 (fun _ => false) 2 g5_65_134 [135,145,146] [134,65] = true := by
  apply node_checked (good := []) v5_65_134_0
  exact rfl

private def hints5_65_135_0 : List ℕ := [718223757528877914489733415782,21438355579640545910996]

private theorem v5_65_135_0 : prune 5 [135,65] [145,146] hints5_65_135_0 = [] := by decide +kernel

private def g5_65_135 : Guide := .node (hints5_65_135_0) []

private theorem p5_65_135 : sweep 5 (fun _ => false) 2 g5_65_135 [145,146] [135,65] = true := by
  apply node_checked (good := []) v5_65_135_0
  exact rfl

private def hints5_65_145_0 : List ℕ := [21442308026120640561444]

private theorem v5_65_145_0 : prune 5 [145,65] [146] hints5_65_145_0 = [] := by decide +kernel

private def g5_65_145 : Guide := .node (hints5_65_145_0) []

private theorem p5_65_145 : sweep 5 (fun _ => false) 2 g5_65_145 [146] [145,65] = true := by
  apply node_checked (good := []) v5_65_145_0
  exact rfl

private def hints5_65_0 : List ℕ := [203261872068242115560224,0,0,0,0]

private theorem v5_65_0 : prune 5 [65] [70,71,72,74,77] hints5_65_0 = [71,72,74,77] := by decide +kernel

private def hints5_65_1 : List ℕ := [0,0,85091237384193522666597,160587820155333699604001,0]

private theorem v5_65_1 : prune 5 [65] [79,80,86,89,91] hints5_65_1 = [79,80,91] := by decide +kernel

private def hints5_65_2 : List ℕ := [0,117479233907013631095425,0,74684788162360968847572,80231891435980692059520]

private theorem v5_65_2 : prune 5 [65] [92,97,99,100,102] hints5_65_2 = [92,99] := by decide +kernel

private def hints5_65_3 : List ℕ := [0,0,0,96273359304481779589332,0]

private theorem v5_65_3 : prune 5 [65] [103,105,109,110,117] hints5_65_3 = [103,105,109,117] := by decide +kernel

private def hints5_65_4 : List ℕ := [0,48122142346772749590740,258768457835160703937974357,26199500194351458394324,42507112962041672999124]

private theorem v5_65_4 : prune 5 [65] [119,120,121,122,123] hints5_65_4 = [119] := by decide +kernel

private def hints5_65_5 : List ℕ := [0,0,80177363640512108667092,0,0]

private theorem v5_65_5 : prune 5 [65] [124,125,129,132,133] hints5_65_5 = [124,125,132,133] := by decide +kernel

private def hints5_65_6 : List ℕ := [0,0,16013053751733448188116,87058635185630645224317140,0]

private theorem v5_65_6 : prune 5 [65] [134,135,138,141,145] hints5_65_6 = [134,135,145] := by decide +kernel

private def hints5_65_7 : List ℕ := [0]

private theorem v5_65_7 : prune 5 [65] [146] hints5_65_7 = [146] := by decide +kernel

private def g5_65 : Guide := .node (hints5_65_0 ++ hints5_65_1 ++ hints5_65_2 ++ hints5_65_3 ++ hints5_65_4 ++ hints5_65_5 ++ hints5_65_6 ++ hints5_65_7) [(71,g5_65_71), (72,g5_65_72), (74,g5_65_74), (77,g5_65_77), (79,g5_65_79), (80,g5_65_80), (91,g5_65_91), (92,g5_65_92), (99,g5_65_99), (103,g5_65_103), (105,g5_65_105), (109,g5_65_109), (117,g5_65_117), (119,g5_65_119), (124,g5_65_124), (125,g5_65_125), (132,g5_65_132), (133,g5_65_133), (134,g5_65_134), (135,g5_65_135), (145,g5_65_145)]

private theorem p5_65 : sweep 5 (fun _ => false) 3 g5_65 [70,71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [65] = true := by
  apply node_checked (good := [71,72,74,77,79,80,91,92,99,103,105,109,117,119,124,125,132,133,134,135,145,146]) (join_pruning (by decide) v5_65_0 (join_pruning (by decide) v5_65_1 (join_pruning (by decide) v5_65_2 (join_pruning (by decide) v5_65_3 (join_pruning (by decide) v5_65_4 (join_pruning (by decide) v5_65_5 (join_pruning (by decide) v5_65_6 v5_65_7)))))))
  exact (check_cons p5_65_71 (check_cons p5_65_72 (check_cons p5_65_74 (check_cons p5_65_77 (check_cons p5_65_79 (check_cons p5_65_80 (check_cons p5_65_91 (check_cons p5_65_92 (check_cons p5_65_99 (check_cons p5_65_103 (check_cons p5_65_105 (check_cons p5_65_109 (check_cons p5_65_117 (check_cons p5_65_119 (check_cons p5_65_124 (check_cons p5_65_125 (check_cons p5_65_132 (check_cons p5_65_133 (check_cons p5_65_134 (check_cons p5_65_135 (check_cons p5_65_145 (check_cons rfl rfl))))))))))))))))))))))

private def hints5_70_0 : List ℕ := [62279838094837886127438,128191315757812368443444,203259223714186373005970,203251905606665516296244,203261871915429662196226]

private theorem v5_70_0 : prune 5 [70] [71,72,74,77,79] hints5_70_0 = [] := by decide +kernel

private def hints5_70_1 : List ℕ := [128169653442661582701354,203256611784397582108724,203273585941887685397314,203261872567440475736116,203261871990441198914770]

private theorem v5_70_1 : prune 5 [70] [80,86,89,91,92] hints5_70_1 = [] := by decide +kernel

private def hints5_70_2 : List ℕ := [128177621040901519042612,203261873056833582606388,203272320584068203186418,203261873917934394353716,31104341363820012671801]

private theorem v5_70_2 : prune 5 [70] [97,99,100,102,103] hints5_70_2 = [] := by decide +kernel

private def hints5_70_3 : List ℕ := [1665115469074097734359681076,20403914594170349496372,203381718423905668900916,128175125260656766298164,1050053423895785939872458804]

private theorem v5_70_3 : prune 5 [70] [105,109,110,117,119] hints5_70_3 = [] := by decide +kernel

private def hints5_70_4 : List ℕ := [149886160776203887126580,203261872578438583232564,128171176005309988546612,42507112962041671788596,128487937969579311966260]

private theorem v5_70_4 : prune 5 [70] [120,121,122,123,124] hints5_70_4 = [] := by decide +kernel

private def hints5_70_5 : List ℕ := [203261872741147312334900,80177363640512107456564,203250132734888791451700,203248799427248766527540,203252091800736763947060]

private theorem v5_70_5 : prune 5 [70] [125,129,132,133,134] hints5_70_5 = [] := by decide +kernel

private def hints5_70_6 : List ℕ := [0,203247506099885395879988,203247525150734340270132,1665121259572815026347518004,203248844071532493182488]

private theorem v5_70_6 : prune 5 [70] [135,138,141,145,146] hints5_70_6 = [135] := by decide +kernel

private def g5_70 : Guide := .node (hints5_70_0 ++ hints5_70_1 ++ hints5_70_2 ++ hints5_70_3 ++ hints5_70_4 ++ hints5_70_5 ++ hints5_70_6) []

private theorem p5_70 : sweep 5 (fun _ => false) 3 g5_70 [71,72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [70] = true := by
  apply node_checked (good := [135]) (join_pruning (by decide) v5_70_0 (join_pruning (by decide) v5_70_1 (join_pruning (by decide) v5_70_2 (join_pruning (by decide) v5_70_3 (join_pruning (by decide) v5_70_4 (join_pruning (by decide) v5_70_5 v5_70_6))))))
  exact (check_cons rfl rfl)

private def hints5_71_0 : List ℕ := [192480930024954829966670,106479561355598512753998,191374125701618731696495,62281162393017098289811,40586467063212317412686]

private theorem v5_71_0 : prune 5 [71] [72,74,77,79,80] hints5_71_0 = [] := by decide +kernel

private def hints5_71_1 : List ℕ := [13409051175817316172587,160575444498283961224526,62277845002058569803269,13482863491507200574547,62281162153392865512782]

private theorem v5_71_1 : prune 5 [71] [86,89,91,92,97] hints5_71_1 = [] := by decide +kernel

private def hints5_71_2 : List ℕ := [90433541725110030420063,62281162153422259195214,192296462905578730261838,25648576943383040462158,62281162152048360805291]

private theorem v5_71_2 : prune 5 [71] [99,100,102,103,105] hints5_71_2 = [] := by decide +kernel

private def hints5_71_3 : List ℕ := [62281164882135732573721,62281164723227222838606,15023252356926338731342,36495262458724256812366,62281165127297746046286]

private theorem v5_71_3 : prune 5 [71] [109,110,117,119,120] hints5_71_3 = [] := by decide +kernel

private def hints5_71_4 : List ℕ := [20520382090891785112910,41955498704542284090702,31293280629938163256654,62281165288925955329358,10079524945172178898254]

private theorem v5_71_4 : prune 5 [71] [121,122,123,124,125] hints5_71_4 = [] := by decide +kernel

private def hints5_71_5 : List ℕ := [10116418433319598001486,15576654679137625279822,21073784413103071661390,21110677901250490764622,26534020658921098939726]

private theorem v5_71_5 : prune 5 [71] [129,132,133,134,135] hints5_71_5 = [] := by decide +kernel

private def hints5_71_6 : List ℕ := [58594461859028299648334,181744925295113266236750,62281162152048360805766,85637388671086502317390]

private theorem v5_71_6 : prune 5 [71] [138,141,145,146] hints5_71_6 = [] := by decide +kernel

private def g5_71 : Guide := .node (hints5_71_0 ++ hints5_71_1 ++ hints5_71_2 ++ hints5_71_3 ++ hints5_71_4 ++ hints5_71_5 ++ hints5_71_6) []

private theorem p5_71 : sweep 5 (fun _ => false) 3 g5_71 [72,74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [71] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_71_0 (join_pruning (by decide) v5_71_1 (join_pruning (by decide) v5_71_2 (join_pruning (by decide) v5_71_3 (join_pruning (by decide) v5_71_4 (join_pruning (by decide) v5_71_5 v5_71_6))))))
  exact rfl

private def hints5_72_0 : List ℕ := [106497945049335618994396,191389861039553778975527,191184397732171191848278,191183731199552908330200,85099721601675659570960]

private theorem v5_72_0 : prune 5 [72] [74,77,79,80,86] hints5_72_0 = [] := by decide +kernel

private def hints5_72_1 : List ℕ := [160584620574848948618448,133540957685374772365076,144414108342792418797332,117479234557660323637012,208347243171875083241236]

private theorem v5_72_1 : prune 5 [72] [89,91,92,97,99] hints5_72_1 = [] := by decide +kernel

private def hints5_72_2 : List ℕ := [85051778848453392770836,80231891436058838026004,69326663612425220114196,197911611711678508860624,20403914593846991398676]

private theorem v5_72_2 : prune 5 [72] [100,102,103,105,109] hints5_72_2 = [] := by decide +kernel

private def hints5_72_3 : List ℕ := [149493578751218928305940,58920736385474823751444,1621270893853094040947377360,106772910067592229537556,31398865263883842471700]

private theorem v5_72_3 : prune 5 [72] [110,117,119,120,121] hints5_72_3 = [] := by decide +kernel

private def hints5_72_4 : List ℕ := [53314288554225820485396,42505141179995576583956,128467632178182603392788,197905123829687743661264,101725133295405599016724]

private theorem v5_72_4 : prune 5 [72] [122,123,124,125,129] hints5_72_4 = [] := by decide +kernel

private def hints5_72_5 : List ℕ := [26714790271953076733716,42872806450445372344084,48037899773520988063508,197899911360062687266000,16013053751634058790676]

private theorem v5_72_5 : prune 5 [72] [132,133,134,135,138] hints5_72_5 = [] := by decide +kernel

private def hints5_72_6 : List ℕ := [10592334064819910985492,1621223042998966838370485456,21442307207938097268500]

private theorem v5_72_6 : prune 5 [72] [141,145,146] hints5_72_6 = [] := by decide +kernel

private def g5_72 : Guide := .node (hints5_72_0 ++ hints5_72_1 ++ hints5_72_2 ++ hints5_72_3 ++ hints5_72_4 ++ hints5_72_5 ++ hints5_72_6) []

private theorem p5_72 : sweep 5 (fun _ => false) 3 g5_72 [74,77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [72] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_72_0 (join_pruning (by decide) v5_72_1 (join_pruning (by decide) v5_72_2 (join_pruning (by decide) v5_72_3 (join_pruning (by decide) v5_72_4 (join_pruning (by decide) v5_72_5 v5_72_6))))))
  exact rfl

private def hints5_74_77_0 : List ℕ := [46232478152704376160774,160583821514748256821470,0,208348568742829864059102,74871828742744851415262]

private theorem v5_74_77_0 : prune 5 [77,74] [80,89,97,99,105] hints5_74_77_0 = [97] := by decide +kernel

private def hints5_74_77_1 : List ℕ := [101349562808766774706398,258768457837706662847774942,69250309587070895063262,217495805409848040845648094,10705644633878193307870]

private theorem v5_74_77_1 : prune 5 [77,74] [119,121,125,135,145] hints5_74_77_1 = [] := by decide +kernel

private def g5_74_77 : Guide := .node (hints5_74_77_0 ++ hints5_74_77_1) []

private theorem p5_74_77 : sweep 5 (fun _ => false) 2 g5_74_77 [80,89,97,99,105,119,121,125,135,145] [77,74] = true := by
  apply node_checked (good := [97]) (join_pruning (by decide) v5_74_77_0 v5_74_77_1)
  exact (check_cons rfl rfl)

private def hints5_74_80_0 : List ℕ := [106501966763910462505330,106475636059120959553906,79584191836499383044902,613404133444809149105635698,106479061456205656162674]

private theorem v5_74_80_0 : prune 5 [80,74] [89,97,99,105,119] hints5_74_80_0 = [] := by decide +kernel

private def hints5_74_80_1 : List ℕ := [31398863017569129660786,106475836878872458887538,26834563874420934115698,53508555805004945752434]

private theorem v5_74_80_1 : prune 5 [80,74] [121,125,135,145] hints5_74_80_1 = [] := by decide +kernel

private def g5_74_80 : Guide := .node (hints5_74_80_0 ++ hints5_74_80_1) []

private theorem p5_74_80 : sweep 5 (fun _ => false) 2 g5_74_80 [89,97,99,105,119,121,125,135,145] [80,74] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_74_80_0 v5_74_80_1)
  exact rfl

private def hints5_74_89_0 : List ℕ := [117479234725050267772137,208348569230974108467421,74884248642513500537053,160587820329057891025117,224131773364563355009245]

private theorem v5_74_89_0 : prune 5 [89,74] [97,99,105,119,121] hints5_74_89_0 = [] := by decide +kernel

private def hints5_74_89_1 : List ℕ := [10074954112598279726921,26553777715829286874510,10705645122022974587101]

private theorem v5_74_89_1 : prune 5 [89,74] [125,135,145] hints5_74_89_1 = [] := by decide +kernel

private def g5_74_89 : Guide := .node (hints5_74_89_0 ++ hints5_74_89_1) []

private theorem p5_74_89 : sweep 5 (fun _ => false) 2 g5_74_89 [97,99,105,119,121,125,135,145] [89,74] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_74_89_0 v5_74_89_1)
  exact rfl

private def hints5_74_97_0 : List ℕ := [91041668352460254327135,74867255914497632363181,84933264952432310085309,31583331032813505589599,69262074791328452700267]

private theorem v5_74_97_0 : prune 5 [97,74] [99,105,119,121,125] hints5_74_97_0 = [] := by decide +kernel

private def hints5_74_97_1 : List ℕ := [26684360393968283544394,10705643368950187929951]

private theorem v5_74_97_1 : prune 5 [97,74] [135,145] hints5_74_97_1 = [] := by decide +kernel

private def g5_74_97 : Guide := .node (hints5_74_97_0 ++ hints5_74_97_1) []

private theorem p5_74_97 : sweep 5 (fun _ => false) 2 g5_74_97 [99,105,119,121,125,135,145] [97,74] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_74_97_0 v5_74_97_1)
  exact rfl

private def hints5_74_99_0 : List ℕ := [208348567077059204719573,208350526142870475833565,208347242300751433236701,0,26846999297009490919645]

private theorem v5_74_99_0 : prune 5 [99,74] [105,119,121,125,135] hints5_74_99_0 = [125] := by decide +kernel

private def hints5_74_99_1 : List ℕ := [21423656539338882744541]

private theorem v5_74_99_1 : prune 5 [99,74] [145] hints5_74_99_1 = [] := by decide +kernel

private def g5_74_99 : Guide := .node (hints5_74_99_0 ++ hints5_74_99_1) []

private theorem p5_74_99 : sweep 5 (fun _ => false) 2 g5_74_99 [105,119,121,125,135,145] [99,74] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_74_99_0 v5_74_99_1)
  exact (check_cons rfl rfl)

private def hints5_74_105_125_0 : List ℕ := [69262076464843835812837]

private theorem v5_74_105_125_0 : prune 5 [125,105,74] [145] hints5_74_105_125_0 = [] := by decide +kernel

private def g5_74_105_125 : Guide := .node (hints5_74_105_125_0) []

private theorem p5_74_105_125 : sweep 5 (fun _ => false) 1 g5_74_105_125 [145] [125,105,74] = true := by
  apply node_checked (good := []) v5_74_105_125_0
  exact rfl

private def hints5_74_105_0 : List ℕ := [74871826434859401454709,74863392472572436742365,0,26830705510697578963165,0]

private theorem v5_74_105_0 : prune 5 [105,74] [119,121,125,135,145] hints5_74_105_0 = [125,145] := by decide +kernel

private def g5_74_105 : Guide := .node (hints5_74_105_0) [(125,g5_74_105_125)]

private theorem p5_74_105 : sweep 5 (fun _ => false) 2 g5_74_105 [119,121,125,135,145] [105,74] = true := by
  apply node_checked (good := [125,145]) v5_74_105_0
  exact (check_cons p5_74_105_125 (check_cons rfl rfl))

private def hints5_74_119_0 : List ℕ := [53286568743687466582237,101359409479641758147555,26834563815480332363023,10711483748120767737675]

private theorem v5_74_119_0 : prune 5 [119,74] [121,125,135,145] hints5_74_119_0 = [] := by decide +kernel

private def g5_74_119 : Guide := .node (hints5_74_119_0) []

private theorem p5_74_119 : sweep 5 (fun _ => false) 2 g5_74_119 [121,125,135,145] [119,74] = true := by
  apply node_checked (good := []) v5_74_119_0
  exact rfl

private def hints5_74_121_0 : List ℕ := [306229720014998675682558173,31398863017393687406709,10705643368863624659165]

private theorem v5_74_121_0 : prune 5 [121,74] [125,135,145] hints5_74_121_0 = [] := by decide +kernel

private def g5_74_121 : Guide := .node (hints5_74_121_0) []

private theorem p5_74_121 : sweep 5 (fun _ => false) 2 g5_74_121 [125,135,145] [121,74] = true := by
  apply node_checked (good := []) v5_74_121_0
  exact rfl

private def hints5_74_125_0 : List ℕ := [69262074791387138335585,21406677968617262874845]

private theorem v5_74_125_0 : prune 5 [125,74] [135,145] hints5_74_125_0 = [] := by decide +kernel

private def g5_74_125 : Guide := .node (hints5_74_125_0) []

private theorem p5_74_125 : sweep 5 (fun _ => false) 2 g5_74_125 [135,145] [125,74] = true := by
  apply node_checked (good := []) v5_74_125_0
  exact rfl

private def hints5_74_135_0 : List ℕ := [10705643368880059163494]

private theorem v5_74_135_0 : prune 5 [135,74] [145] hints5_74_135_0 = [] := by decide +kernel

private def g5_74_135 : Guide := .node (hints5_74_135_0) []

private theorem p5_74_135 : sweep 5 (fun _ => false) 2 g5_74_135 [145] [135,74] = true := by
  apply node_checked (good := []) v5_74_135_0
  exact rfl

private def hints5_74_0 : List ℕ := [0,7145503262740353721612154618660,0,106489460509696602538650,0]

private theorem v5_74_0 : prune 5 [74] [77,79,80,86,89] hints5_74_0 = [77,80,89] := by decide +kernel

private def hints5_74_1 : List ℕ := [133530533853419072630694,144414110119268473832830,0,0,106484989090341352288030]

private theorem v5_74_1 : prune 5 [74] [91,92,97,99,100] hints5_74_1 = [97,99] := by decide +kernel

private def hints5_74_2 : List ℕ := [80231890157052636836631,213884548642603933434077,0,53176514030747974697181,203368658787629787583408]

private theorem v5_74_2 : prune 5 [74] [102,103,105,109,110] hints5_74_2 = [105] := by decide +kernel

private def hints5_74_3 : List ℕ := [58562963302392877613277,0,149867223139770837360861,0,26199500194351462023389]

private theorem v5_74_3 : prune 5 [74] [117,119,120,121,122] hints5_74_3 = [119,121] := by decide +kernel

private def hints5_74_4 : List ℕ := [42507112962041676628189,128476123349142643212509,0,80177365076308874821853,26714791626231968760029]

private theorem v5_74_4 : prune 5 [74] [123,124,125,129,132] hints5_74_4 = [125] := by decide +kernel

private def hints5_74_5 : List ℕ := [42872806369603824976093,21330301422780358918365,0,16013053751733451817181,87058635186741220087496925]

private theorem v5_74_5 : prune 5 [74] [133,134,135,138,141] hints5_74_5 = [135] := by decide +kernel

private def hints5_74_6 : List ℕ := [0,21442305945698753380573]

private theorem v5_74_6 : prune 5 [74] [145,146] hints5_74_6 = [145] := by decide +kernel

private def g5_74 : Guide := .node (hints5_74_0 ++ hints5_74_1 ++ hints5_74_2 ++ hints5_74_3 ++ hints5_74_4 ++ hints5_74_5 ++ hints5_74_6) [(77,g5_74_77), (80,g5_74_80), (89,g5_74_89), (97,g5_74_97), (99,g5_74_99), (105,g5_74_105), (119,g5_74_119), (121,g5_74_121), (125,g5_74_125), (135,g5_74_135)]

private theorem p5_74 : sweep 5 (fun _ => false) 3 g5_74 [77,79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [74] = true := by
  apply node_checked (good := [77,80,89,97,99,105,119,121,125,135,145]) (join_pruning (by decide) v5_74_0 (join_pruning (by decide) v5_74_1 (join_pruning (by decide) v5_74_2 (join_pruning (by decide) v5_74_3 (join_pruning (by decide) v5_74_4 (join_pruning (by decide) v5_74_5 v5_74_6))))))
  exact (check_cons p5_74_77 (check_cons p5_74_80 (check_cons p5_74_89 (check_cons p5_74_97 (check_cons p5_74_99 (check_cons p5_74_105 (check_cons p5_74_119 (check_cons p5_74_121 (check_cons p5_74_125 (check_cons p5_74_135 (check_cons rfl rfl)))))))))))

private def hints5_77_97_0 : List ℕ := [84934492091001285112159]

private theorem v5_77_97_0 : prune 5 [97,77] [124] hints5_77_97_0 = [] := by decide +kernel

private def g5_77_97 : Guide := .node (hints5_77_97_0) []

private theorem p5_77_97 : sweep 5 (fun _ => false) 2 g5_77_97 [124] [97,77] = true := by
  apply node_checked (good := []) v5_77_97_0
  exact rfl

private def hints5_77_0 : List ℕ := [191372131879090346787185,176504126699786685541864,121680403312810019254032,1578476791054738996326802077,191906392719280368775078]

private theorem v5_77_0 : prune 5 [77] [79,80,86,89,91] hints5_77_0 = [] := by decide +kernel

private def hints5_77_1 : List ℕ := [144406792011532072955960,0,208348496685236359438559,100668796530712926483221,208471683645803855229719]

private theorem v5_77_1 : prune 5 [77] [92,97,99,100,102] hints5_77_1 = [97] := by decide +kernel

private def hints5_77_2 : List ℕ := [31104343361683362848991,74871828742745384722655,53165334222679173638525,203368658787629788804016,58551801506670492950751]

private theorem v5_77_2 : prune 5 [77] [103,105,109,110,117] hints5_77_2 = [] := by decide +kernel

private def hints5_77_3 : List ℕ := [830255618529098570025574623,48122142346468788396255,2119831206606492663200603087071,26199500194351458459871,47633315102470108782815]

private theorem v5_77_3 : prune 5 [77] [119,120,121,122,123] hints5_77_3 = [] := by decide +kernel

private def hints5_77_4 : List ℕ := [0,37374335827701860049119,64011438773738079953119,31988557594523149181151,42872807634356262838495]

private theorem v5_77_4 : prune 5 [77] [124,125,129,132,133] hints5_77_4 = [124] := by decide +kernel

private def hints5_77_5 : List ℕ := [21126437537922224922847,217495805409848040845648095,10484905202105848078559,10592334067568691290335,10705644633879263486175]

private theorem v5_77_5 : prune 5 [77] [134,135,138,141,145] hints5_77_5 = [] := by decide +kernel

private def hints5_77_6 : List ℕ := [21442307210686877573343]

private theorem v5_77_6 : prune 5 [77] [146] hints5_77_6 = [] := by decide +kernel

private def g5_77 : Guide := .node (hints5_77_0 ++ hints5_77_1 ++ hints5_77_2 ++ hints5_77_3 ++ hints5_77_4 ++ hints5_77_5 ++ hints5_77_6) [(97,g5_77_97)]

private theorem p5_77 : sweep 5 (fun _ => false) 3 g5_77 [79,80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [77] = true := by
  apply node_checked (good := [97,124]) (join_pruning (by decide) v5_77_0 (join_pruning (by decide) v5_77_1 (join_pruning (by decide) v5_77_2 (join_pruning (by decide) v5_77_3 (join_pruning (by decide) v5_77_4 (join_pruning (by decide) v5_77_5 v5_77_6))))))
  exact (check_cons p5_77_97 (check_cons rfl rfl))

private def hints5_79_89_0 : List ℕ := [90453299102997235287565,224130431207751521283414,224129773666812531216465,160587820329047617350998,10074264657999047436105]

private theorem v5_79_89_0 : prune 5 [89,79] [99,109,117,119,125] hints5_79_89_0 = [] := by decide +kernel

private def hints5_79_89_1 : List ℕ := [48037900966728002088278,26553777631667348491662,10705645122012700912982,85657145643832751868757]

private theorem v5_79_89_1 : prune 5 [89,79] [134,135,145,146] hints5_79_89_1 = [] := by decide +kernel

private def g5_79_89 : Guide := .node (hints5_79_89_0 ++ hints5_79_89_1) []

private theorem p5_79_89 : sweep 5 (fun _ => false) 2 g5_79_89 [99,109,117,119,125,134,135,145,146] [89,79] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_79_89_0 v5_79_89_1)
  exact rfl

private def hints5_79_99_0 : List ℕ := [53174482907110108179798,58551798940939194123671,90430393795292428946399,69260115725510583430486,21330301183409482280278]

private theorem v5_79_99_0 : prune 5 [99,79] [109,117,119,125,134] hints5_79_99_0 = [] := by decide +kernel

private def hints5_79_99_1 : List ℕ := [26699424943666477706582,10705643129697631382870,21442305706142186515798]

private theorem v5_79_99_1 : prune 5 [99,79] [135,145,146] hints5_79_99_1 = [] := by decide +kernel

private def g5_79_99 : Guide := .node (hints5_79_99_0 ++ hints5_79_99_1) []

private theorem p5_79_99 : sweep 5 (fun _ => false) 2 g5_79_99 [109,117,119,125,134,135,145,146] [99,79] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_79_99_0 v5_79_99_1)
  exact rfl

private def hints5_79_109_0 : List ℕ := [20403914182403268723965,101348902653140745727318,10074412976425884331350,21105565932504196197718,26528908690174804372822]

private theorem v5_79_109_0 : prune 5 [109,79] [117,119,125,134,135] hints5_79_109_0 = [] := by decide +kernel

private def hints5_79_109_1 : List ℕ := [21400713837683533337845,85632276702340207750486]

private theorem v5_79_109_1 : prune 5 [109,79] [145,146] hints5_79_109_1 = [] := by decide +kernel

private def g5_79_109 : Guide := .node (hints5_79_109_0 ++ hints5_79_109_1) []

private theorem p5_79_109 : sweep 5 (fun _ => false) 2 g5_79_109 [117,119,125,134,135,145,146] [109,79] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_79_109_0 v5_79_109_1)
  exact rfl

private def hints5_79_117_0 : List ℕ := [101348754334713888440729,37374333199819344358742,48042469004333830024534,58551798940939194123680,10705642005996747795798]

private theorem v5_79_117_0 : prune 5 [117,79] [119,125,134,135,145] hints5_79_117_0 = [] := by decide +kernel

private def hints5_79_117_1 : List ℕ := [58560418768474764389718]

private theorem v5_79_117_1 : prune 5 [117,79] [146] hints5_79_117_1 = [] := by decide +kernel

private def g5_79_117 : Guide := .node (hints5_79_117_0 ++ hints5_79_117_1) []

private theorem p5_79_117 : sweep 5 (fun _ => false) 2 g5_79_117 [119,125,134,135,145,146] [117,79] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_79_117_0 v5_79_117_1)
  exact rfl

private def hints5_79_119_0 : List ℕ := [10074264657999033132003,48037898170669932653910,26678446276552218559759,53500012079982322569035,58886461429249095681451]

private theorem v5_79_119_0 : prune 5 [119,79] [125,134,135,145,146] hints5_79_119_0 = [] := by decide +kernel

private def g5_79_119 : Guide := .node (hints5_79_119_0) []

private theorem p5_79_119 : sweep 5 (fun _ => false) 2 g5_79_119 [125,134,135,145,146] [119,79] = true := by
  apply node_checked (good := []) v5_79_119_0
  exact rfl

private def hints5_79_125_0 : List ℕ := [69251419646459271128479,69250307021340666413921,21406676532121895873878,21445569618503867477334]

private theorem v5_79_125_0 : prune 5 [125,79] [134,135,145,146] hints5_79_125_0 = [] := by decide +kernel

private def g5_79_125 : Guide := .node (hints5_79_125_0) []

private theorem p5_79_125 : sweep 5 (fun _ => false) 2 g5_79_125 [134,135,145,146] [125,79] = true := by
  apply node_checked (good := []) v5_79_125_0
  exact rfl

private def hints5_79_134_0 : List ℕ := [48038559942008489296154,10701688418919230385494,48045774708611536831480]

private theorem v5_79_134_0 : prune 5 [134,79] [135,145,146] hints5_79_134_0 = [] := by decide +kernel

private def g5_79_134 : Guide := .node (hints5_79_134_0) []

private theorem p5_79_134 : sweep 5 (fun _ => false) 2 g5_79_134 [135,145,146] [134,79] = true := by
  apply node_checked (good := []) v5_79_134_0
  exact rfl

private def hints5_79_135_0 : List ℕ := [26680522435980436357990,26823530728629370006870]

private theorem v5_79_135_0 : prune 5 [135,79] [145,146] hints5_79_135_0 = [] := by decide +kernel

private def g5_79_135 : Guide := .node (hints5_79_135_0) []

private theorem p5_79_135 : sweep 5 (fun _ => false) 2 g5_79_135 [145,146] [135,79] = true := by
  apply node_checked (good := []) v5_79_135_0
  exact rfl

private def hints5_79_145_0 : List ℕ := [53506010954429564109091]

private theorem v5_79_145_0 : prune 5 [145,79] [146] hints5_79_145_0 = [] := by decide +kernel

private def g5_79_145 : Guide := .node (hints5_79_145_0) []

private theorem p5_79_145 : sweep 5 (fun _ => false) 2 g5_79_145 [146] [145,79] = true := by
  apply node_checked (good := []) v5_79_145_0
  exact rfl

private def hints5_79_0 : List ℕ := [288644774620781447900586210,121676413044521294761302,0,1218957050704007572096730049,144402801743331867430230]

private theorem v5_79_0 : prune 5 [79] [80,86,89,91,92] hints5_79_0 = [89] := by decide +kernel

private def hints5_79_1 : List ℕ := [85483901171952542993061,0,213784991811943646014806,208450552113156996656493,213874681651632805424470]

private theorem v5_79_1 : prune 5 [79] [97,99,100,102,103] hints5_79_1 = [99] := by decide +kernel

private def hints5_79_2 : List ℕ := [613350006009132887650118998,0,9520211562727408849405,0,0]

private theorem v5_79_2 : prune 5 [79] [105,109,110,117,119] hints5_79_2 = [109,117,119] := by decide +kernel

private def hints5_79_3 : List ℕ := [48112261350234254650710,31398862700783212349543,26199500194351460822358,47633336032173974007126,128467629615221002644822]

private theorem v5_79_3 : prune 5 [79] [120,121,122,123,124] hints5_79_3 = [] := by decide +kernel

private def hints5_79_4 : List ℕ := [0,64011437427886122249558,26714790271640218807638,42872807406707630583126,0]

private theorem v5_79_4 : prune 5 [79] [125,129,132,133,134] hints5_79_4 = [125,134] := by decide +kernel

private def hints5_79_5 : List ℕ := [0,10484906013133181988182,10592333923718629076310,0,0]

private theorem v5_79_5 : prune 5 [79] [135,138,141,145,146] hints5_79_5 = [135,145,146] := by decide +kernel

private def g5_79 : Guide := .node (hints5_79_0 ++ hints5_79_1 ++ hints5_79_2 ++ hints5_79_3 ++ hints5_79_4 ++ hints5_79_5) [(89,g5_79_89), (99,g5_79_99), (109,g5_79_109), (117,g5_79_117), (119,g5_79_119), (125,g5_79_125), (134,g5_79_134), (135,g5_79_135), (145,g5_79_145)]

private theorem p5_79 : sweep 5 (fun _ => false) 3 g5_79 [80,86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [79] = true := by
  apply node_checked (good := [89,99,109,117,119,125,134,135,145,146]) (join_pruning (by decide) v5_79_0 (join_pruning (by decide) v5_79_1 (join_pruning (by decide) v5_79_2 (join_pruning (by decide) v5_79_3 (join_pruning (by decide) v5_79_4 v5_79_5)))))
  exact (check_cons p5_79_89 (check_cons p5_79_99 (check_cons p5_79_109 (check_cons p5_79_117 (check_cons p5_79_119 (check_cons p5_79_125 (check_cons p5_79_134 (check_cons p5_79_135 (check_cons p5_79_145 (check_cons rfl rfl))))))))))

private def hints5_80_105_0 : List ℕ := [176504978531037141429736]

private theorem v5_80_105_0 : prune 5 [105,80] [145] hints5_80_105_0 = [] := by decide +kernel

private def g5_80_105 : Guide := .node (hints5_80_105_0) []

private theorem p5_80_105 : sweep 5 (fun _ => false) 2 g5_80_105 [145] [105,80] = true := by
  apply node_checked (good := []) v5_80_105_0
  exact rfl

private def hints5_80_0 : List ℕ := [85093868454821573422568,160587820155314863500776,57596369206033084739048,176511441517000393911784,85491854449179881532904]

private theorem v5_80_0 : prune 5 [80] [86,89,91,92,97] hints5_80_0 = [] := by decide +kernel

private def hints5_80_1 : List ℕ := [79590220403823746845478,197611903519554818698728,208449885580676403719656,31104341363811093212648,0]

private theorem v5_80_1 : prune 5 [80] [99,100,102,103,105] hints5_80_1 = [105] := by decide +kernel

private def hints5_80_2 : List ℕ := [14873790996203840892392,203368656701863894347240,58551799994782362791400,176510819069733678247400,149867221933584545902056]

private theorem v5_80_2 : prune 5 [80] [109,110,117,119,120] hints5_80_2 = [] := by decide +kernel

private def hints5_80_3 : List ℕ := [258768457835160685101870568,26219088040522390768756,42507112959163660135912,128484671180843423788520,176506900703861889199592]

private theorem v5_80_3 : prune 5 [80] [121,122,123,124,125] hints5_80_3 = [] := by decide +kernel

private def hints5_80_4 : List ℕ := [64011437427876205587944,176502352150151861267944,21079843773855610072552,176504311298453139516904,176501688169923254316520]

private theorem v5_80_4 : prune 5 [80] [129,132,133,134,135] hints5_80_4 = [] := by decide +kernel

private def hints5_80_5 : List ℕ := [10484906013123265326568,176499740306459567746536,0,176501065164644723879400]

private theorem v5_80_5 : prune 5 [80] [138,141,145,146] hints5_80_5 = [145] := by decide +kernel

private def g5_80 : Guide := .node (hints5_80_0 ++ hints5_80_1 ++ hints5_80_2 ++ hints5_80_3 ++ hints5_80_4 ++ hints5_80_5) [(105,g5_80_105)]

private theorem p5_80 : sweep 5 (fun _ => false) 3 g5_80 [86,89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [80] = true := by
  apply node_checked (good := [105,145]) (join_pruning (by decide) v5_80_0 (join_pruning (by decide) v5_80_1 (join_pruning (by decide) v5_80_2 (join_pruning (by decide) v5_80_3 (join_pruning (by decide) v5_80_4 v5_80_5)))))
  exact (check_cons p5_80_105 (check_cons rfl rfl))

private def hints5_86_0 : List ℕ := [224142793737230892396304,164771954272078418543408,85091336463385726283536,78995878097665118045852,79590222012273436649408]

private theorem v5_86_0 : prune 5 [86] [89,91,92,97,99] hints5_86_0 = [] := by decide +kernel

private def hints5_86_1 : List ℕ := [85054343896046103561314,85091237384214056791824,25655827987901233229584,121683033896174703741740,121680439822897919291152]

private theorem v5_86_1 : prune 5 [86] [100,102,103,105,109] hints5_86_1 = [] := by decide +kernel

private def hints5_86_2 : List ℕ := [85077547409850097463056,15030503887428670975760,85079533497285767851792,106772910393312978923280,31398864228044258668304]

private theorem v5_86_2 : prune 5 [86] [110,117,119,120,121] hints5_86_2 = [] := by decide +kernel

private def hints5_86_3 : List ℕ := [26199500433200923012880,47633336581997993127696,122513713840243936990722,85077614963844508020496,10121152924969985896208]

private theorem v5_86_3 : prune 5 [86] [122,123,124,125,129] hints5_86_3 = [] := by decide +kernel

private def hints5_86_4 : List ℕ := [85078286000188986224400,111912805046780817305360,48045708681878172593936,26541273634181710081808,85091240202645617504068]

private theorem v5_86_4 : prune 5 [86] [132,133,134,135,138] hints5_86_4 = [] := by decide +kernel

private def hints5_86_5 : List ℕ := [10598818212247782813456,53505944927696199872272,21445571281583409721104]

private theorem v5_86_5 : prune 5 [86] [141,145,146] hints5_86_5 = [] := by decide +kernel

private def g5_86 : Guide := .node (hints5_86_0 ++ hints5_86_1 ++ hints5_86_2 ++ hints5_86_3 ++ hints5_86_4 ++ hints5_86_5) []

private theorem p5_86 : sweep 5 (fun _ => false) 3 g5_86 [89,91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [86] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_86_0 (join_pruning (by decide) v5_86_1 (join_pruning (by decide) v5_86_2 (join_pruning (by decide) v5_86_3 (join_pruning (by decide) v5_86_4 v5_86_5)))))
  exact rfl

private def hints5_89_105_0 : List ℕ := [47656854389651296134804,0,48037900966915712919188,74859502878886419932820]

private theorem v5_89_105_0 : prune 5 [105,89] [123,124,134,145] hints5_89_105_0 = [124] := by decide +kernel

private def g5_89_105 : Guide := .node (hints5_89_105_0) []

private theorem p5_89_105 : sweep 5 (fun _ => false) 2 g5_89_105 [123,124,134,145] [105,89] = true := by
  apply node_checked (good := [124]) v5_89_105_0
  exact (check_cons rfl rfl)

private def hints5_89_123_0 : List ℕ := [47656853032292482197140,47656853032292446275265,21404040612445498386068]

private theorem v5_89_123_0 : prune 5 [123,89] [124,134,145] hints5_89_123_0 = [] := by decide +kernel

private def g5_89_123 : Guide := .node (hints5_89_123_0) []

private theorem p5_89_123 : sweep 5 (fun _ => false) 2 g5_89_123 [124,134,145] [123,89] = true := by
  apply node_checked (good := []) v5_89_123_0
  exact rfl

private def hints5_89_124_0 : List ℕ := [48037900966738311685780,10705645122023010510484]

private theorem v5_89_124_0 : prune 5 [124,89] [134,145] hints5_89_124_0 = [] := by decide +kernel

private def g5_89_124 : Guide := .node (hints5_89_124_0) []

private theorem p5_89_124 : sweep 5 (fun _ => false) 2 g5_89_124 [134,145] [124,89] = true := by
  apply node_checked (good := []) v5_89_124_0
  exact rfl

private def hints5_89_134_0 : List ℕ := [10701688419292017862292]

private theorem v5_89_134_0 : prune 5 [134,89] [145] hints5_89_134_0 = [] := by decide +kernel

private def g5_89_134 : Guide := .node (hints5_89_134_0) []

private theorem p5_89_134 : sweep 5 (fun _ => false) 2 g5_89_134 [145] [134,89] = true := by
  apply node_checked (good := []) v5_89_134_0
  exact rfl

private def hints5_89_0 : List ℕ := [160587822644629375578022,144428473311586956652600,117479234725050267772137,160585893592522890159764,160586557218708752967327]

private theorem v5_89_0 : prune 5 [89] [91,92,97,99,100] hints5_89_0 = [] := by decide +kernel

private def hints5_89_1 : List ℕ := [208451239881525560534992,224131737412241449977941,0,224130431207761759081681,203384266178192550826928]

private theorem v5_89_1 : prune 5 [89] [102,103,105,109,110] hints5_89_1 = [105] := by decide +kernel

private def hints5_89_2 : List ℕ := [58577325281486186909777,160572835145557807998612,48122145301369713714836,258768481362127328780756628,53314288554196672467755]

private theorem v5_89_2 : prune 5 [89] [117,119,120,121,122] hints5_89_2 = [] := by decide +kernel

private def hints5_89_3 : List ℕ := [0,0,224129170348368020907849,80177366829480161846932,160564365434676745348756]

private theorem v5_89_3 : prune 5 [89] [123,124,125,129,132] hints5_89_3 = [123,124] := by decide +kernel

private def hints5_89_4 : List ℕ := [160563062334639815535867,0,160563701845511764086158,16013056218147207784084,31977122811897057650324]

private theorem v5_89_4 : prune 5 [89] [133,134,135,138,141] hints5_89_4 = [134] := by decide +kernel

private def hints5_89_5 : List ℕ := [0,21445572808197373332309]

private theorem v5_89_5 : prune 5 [89] [145,146] hints5_89_5 = [145] := by decide +kernel

private def g5_89 : Guide := .node (hints5_89_0 ++ hints5_89_1 ++ hints5_89_2 ++ hints5_89_3 ++ hints5_89_4 ++ hints5_89_5) [(105,g5_89_105), (123,g5_89_123), (124,g5_89_124), (134,g5_89_134)]

private theorem p5_89 : sweep 5 (fun _ => false) 3 g5_89 [91,92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [89] = true := by
  apply node_checked (good := [105,123,124,134,145]) (join_pruning (by decide) v5_89_0 (join_pruning (by decide) v5_89_1 (join_pruning (by decide) v5_89_2 (join_pruning (by decide) v5_89_3 (join_pruning (by decide) v5_89_4 v5_89_5)))))
  exact (check_cons p5_89_105 (check_cons p5_89_123 (check_cons p5_89_124 (check_cons p5_89_134 (check_cons rfl rfl)))))

private def hints5_91_119_0 : List ℕ := [69493861709000343864867,58885158766925441189291]

private theorem v5_91_119_0 : prune 5 [119,91] [121,146] hints5_91_119_0 = [] := by decide +kernel

private def g5_91_119 : Guide := .node (hints5_91_119_0) []

private theorem p5_91_119 : sweep 5 (fun _ => false) 2 g5_91_119 [121,146] [119,91] = true := by
  apply node_checked (good := []) v5_91_119_0
  exact rfl

private def hints5_91_121_0 : List ℕ := [21458540141060671456803]

private theorem v5_91_121_0 : prune 5 [121,91] [146] hints5_91_121_0 = [] := by decide +kernel

private def g5_91_121 : Guide := .node (hints5_91_121_0) []

private theorem p5_91_121 : sweep 5 (fun _ => false) 2 g5_91_121 [146] [121,91] = true := by
  apply node_checked (good := []) v5_91_121_0
  exact rfl

private def hints5_91_0 : List ℕ := [144424536688992120254520,84952233795312844304294,79602678014082633655531,85062914259959671997821,80229916852185427275686]

private theorem v5_91_0 : prune 5 [91] [92,97,99,100,102] hints5_91_0 = [] := by decide +kernel

private def hints5_91_1 : List ℕ := [191886829247465440724811,74873187802053897269158,20403914593896708229809,191885514196374257012646,58573389135530241585062]

private theorem v5_91_1 : prune 5 [91] [103,105,109,110,117] hints5_91_1 = [] := by decide +kernel

private def hints5_91_2 : List ℕ := [0,106793178305205908926374,0,191890064990339233763238,31493569469733523474827]

private theorem v5_91_2 : prune 5 [91] [119,120,121,122,123] hints5_91_2 = [119,121] := by decide +kernel

private def hints5_91_3 : List ℕ := [133522040064521899782054,37396527573250317011503,64011443285054426214310,31989899674928824479654,21089606621352412606374]

private theorem v5_91_3 : prune 5 [91] [124,125,129,132,133] hints5_91_3 = [] := by decide +kernel

private def hints5_91_4 : List ℕ := [48037898485357357068198,26549842057909100662013,58610283258379471974310,10592334481769861795510,10705644641595982376870]

private theorem v5_91_4 : prune 5 [91] [134,135,138,141,145] hints5_91_4 = [] := by decide +kernel

private def hints5_91_5 : List ℕ := [0]

private theorem v5_91_5 : prune 5 [91] [146] hints5_91_5 = [146] := by decide +kernel

private def g5_91 : Guide := .node (hints5_91_0 ++ hints5_91_1 ++ hints5_91_2 ++ hints5_91_3 ++ hints5_91_4 ++ hints5_91_5) [(119,g5_91_119), (121,g5_91_121)]

private theorem p5_91 : sweep 5 (fun _ => false) 3 g5_91 [92,97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [91] = true := by
  apply node_checked (good := [119,121,146]) (join_pruning (by decide) v5_91_0 (join_pruning (by decide) v5_91_1 (join_pruning (by decide) v5_91_2 (join_pruning (by decide) v5_91_3 (join_pruning (by decide) v5_91_4 v5_91_5)))))
  exact (check_cons p5_91_119 (check_cons p5_91_121 (check_cons rfl rfl)))

private def hints5_92_0 : List ℕ := [84938453257091407409208,90438933669305779684442,213773238797096427390204,106448650253817950438938,144404243945650759184440]

private theorem v5_92_0 : prune 5 [92] [97,99,100,102,103] hints5_92_0 = [] := by decide +kernel

private def hints5_92_1 : List ℕ := [122386635939433375270880,89583107219758925679135,144402275872758825420167,58551799989973151059614,144414106037794804641848]

private theorem v5_92_1 : prune 5 [92] [105,109,110,117,119] hints5_92_1 = [] := by decide +kernel

private def hints5_92_2 : List ℕ := [106775592949956450758740,31398863749856357298232,106448651061958996855048,47642486552347706175544,144414107537644350182044]

private theorem v5_92_2 : prune 5 [92] [120,121,122,123,124] hints5_92_2 = [] := by decide +kernel

private def hints5_92_3 : List ℕ := [69262070287876928614456,64011437428014188638264,31989898401752563101752,21079842484973579841592,48037899213135022174264]

private theorem v5_92_3 : prune 5 [92] [125,129,132,133,134] hints5_92_3 = [] := by decide +kernel

private def hints5_92_4 : List ℕ := [144404352283338943279160,106448651708471833988497,31962754955795747614776,10705643368419720998968,58895001303460682444856]

private theorem v5_92_4 : prune 5 [92] [135,138,141,145,146] hints5_92_4 = [] := by decide +kernel

private def g5_92 : Guide := .node (hints5_92_0 ++ hints5_92_1 ++ hints5_92_2 ++ hints5_92_3 ++ hints5_92_4) []

private theorem p5_92 : sweep 5 (fun _ => false) 3 g5_92 [97,99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [92] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_92_0 (join_pruning (by decide) v5_92_1 (join_pruning (by decide) v5_92_2 (join_pruning (by decide) v5_92_3 v5_92_4))))
  exact rfl

private def hints5_97_109_0 : List ℕ := [20411743597194909820729]

private theorem v5_97_109_0 : prune 5 [109,97] [117] hints5_97_109_0 = [] := by decide +kernel

private def g5_97_109 : Guide := .node (hints5_97_109_0) []

private theorem p5_97_109 : sweep 5 (fun _ => false) 2 g5_97_109 [117] [109,97] = true := by
  apply node_checked (good := []) v5_97_109_0
  exact rfl

private def hints5_97_0 : List ℕ := [91030575986578054033759,85491328823093415490325,117477141582595006128965,213881918540518594556255,117479234724875144520365]

private theorem v5_97_0 : prune 5 [97] [99,100,102,103,105] hints5_97_0 = [] := by decide +kernel

private def hints5_97_1 : List ℕ := [0,84931292375903974592863,0,84933264952540758009533,106772908395520567931231]

private theorem v5_97_1 : prune 5 [97] [109,110,117,119,120] hints5_97_1 = [109,117] := by decide +kernel

private def hints5_97_2 : List ℕ := [117472722608345032536415,26199498354839355937119,31480513853272130695519,117470759038887132574047,117477320783544198097003]

private theorem v5_97_2 : prune 5 [97] [121,122,123,124,125] hints5_97_2 = [] := by decide +kernel

private def hints5_97_3 : List ℕ := [10192971192180392323473,117470768046106753741151,117479235215277731607785,21112719573495940117883,117479234724875144522570]

private theorem v5_97_3 : prune 5 [97] [129,132,133,134,135] hints5_97_3 = [] := by decide +kernel

private def hints5_97_4 : List ℕ := [58597227641918101762399,31960129199364941132127,10713452289646666297695,58892375547097991459167]

private theorem v5_97_4 : prune 5 [97] [138,141,145,146] hints5_97_4 = [] := by decide +kernel

private def g5_97 : Guide := .node (hints5_97_0 ++ hints5_97_1 ++ hints5_97_2 ++ hints5_97_3 ++ hints5_97_4) [(109,g5_97_109)]

private theorem p5_97 : sweep 5 (fun _ => false) 3 g5_97 [99,100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [97] = true := by
  apply node_checked (good := [109,117]) (join_pruning (by decide) v5_97_0 (join_pruning (by decide) v5_97_1 (join_pruning (by decide) v5_97_2 (join_pruning (by decide) v5_97_3 v5_97_4))))
  exact (check_cons p5_97_109 (check_cons rfl rfl))

private def hints5_99_105_0 : List ℕ := [208348495173419289551835,74882320616930908480469,42516237252227139396565,128488558106309696070613,0]

private theorem v5_99_105_0 : prune 5 [105,99] [117,119,123,124,125] hints5_99_105_0 = [125] := by decide +kernel

private def hints5_99_105_1 : List ℕ := [48060754581022166221781,26846999057865744393173,74859502643513090139093]

private theorem v5_99_105_1 : prune 5 [105,99] [134,135,145] hints5_99_105_1 = [] := by decide +kernel

private def g5_99_105 : Guide := .node (hints5_99_105_0 ++ hints5_99_105_1) []

private theorem p5_99_105 : sweep 5 (fun _ => false) 2 g5_99_105 [117,119,123,124,125,134,135,145] [105,99] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_99_105_0 v5_99_105_1)
  exact (check_cons rfl rfl)

private def hints5_99_117_125_0 : List ℕ := [208348495173361438221727]

private theorem v5_99_117_125_0 : prune 5 [125,117,99] [134] hints5_99_117_125_0 = [] := by decide +kernel

private def g5_99_117_125 : Guide := .node (hints5_99_117_125_0) []

private theorem p5_99_117_125 : sweep 5 (fun _ => false) 1 g5_99_117_125 [134] [125,117,99] = true := by
  apply node_checked (good := []) v5_99_117_125_0
  exact rfl

private def hints5_99_117_0 : List ℕ := [69495871348536885969305,208341370478956157003011,208342031392017256719767,0,0]

private theorem v5_99_117_0 : prune 5 [117,99] [119,123,124,125,134] hints5_99_117_0 = [125,134] := by decide +kernel

private def hints5_99_117_1 : List ℕ := [26551850029180630862521,10724544187156661314967]

private theorem v5_99_117_1 : prune 5 [117,99] [135,145] hints5_99_117_1 = [] := by decide +kernel

private def g5_99_117 : Guide := .node (hints5_99_117_0 ++ hints5_99_117_1) [(125,g5_99_117_125)]

private theorem p5_99_117 : sweep 5 (fun _ => false) 2 g5_99_117 [119,123,124,125,134,135,145] [117,99] = true := by
  apply node_checked (good := [125,134]) (join_pruning (by decide) v5_99_117_0 v5_99_117_1)
  exact (check_cons p5_99_117_125 (check_cons rfl rfl))

private def hints5_99_119_125_0 : List ℕ := [26844377090892687860707]

private theorem v5_99_119_125_0 : prune 5 [125,119,99] [135] hints5_99_119_125_0 = [] := by decide +kernel

private def g5_99_119_125 : Guide := .node (hints5_99_119_125_0) []

private theorem p5_99_119_125 : sweep 5 (fun _ => false) 1 g5_99_119_125 [135] [125,119,99] = true := by
  apply node_checked (good := []) v5_99_119_125_0
  exact rfl

private def hints5_99_119_0 : List ℕ := [208341370402540092974339,128488558106309652084661,0,69476304972920862568256,0]

private theorem v5_99_119_0 : prune 5 [119,99] [123,124,125,134,135] hints5_99_119_0 = [125,135] := by decide +kernel

private def hints5_99_119_1 : List ℕ := [10724544187157723197259]

private theorem v5_99_119_1 : prune 5 [119,99] [145] hints5_99_119_1 = [] := by decide +kernel

private def g5_99_119 : Guide := .node (hints5_99_119_0 ++ hints5_99_119_1) [(125,g5_99_119_125)]

private theorem p5_99_119 : sweep 5 (fun _ => false) 2 g5_99_119 [123,124,125,134,135,145] [119,99] = true := by
  apply node_checked (good := [125,135]) (join_pruning (by decide) v5_99_119_0 v5_99_119_1)
  exact (check_cons p5_99_119_125 (check_cons rfl rfl))

private def hints5_99_123_0 : List ℕ := [36903203675561515115779,1706711101605973442490098947,208347243979362025891521,84804048488894061111123,21423656138576377505027]

private theorem v5_99_123_0 : prune 5 [123,99] [124,125,134,135,145] hints5_99_123_0 = [] := by decide +kernel

private def g5_99_123 : Guide := .node (hints5_99_123_0) []

private theorem p5_99_123 : sweep 5 (fun _ => false) 2 g5_99_123 [124,125,134,135,145] [123,99] = true := by
  apply node_checked (good := []) v5_99_123_0
  exact rfl

private def hints5_99_124_0 : List ℕ := [0,128488558106309678340021,26699424307580382033845,128465740921635399907253]

private theorem v5_99_124_0 : prune 5 [124,99] [125,134,135,145] hints5_99_124_0 = [125] := by decide +kernel

private def g5_99_124 : Guide := .node (hints5_99_124_0) []

private theorem p5_99_124 : sweep 5 (fun _ => false) 2 g5_99_124 [125,134,135,145] [124,99] = true := by
  apply node_checked (good := [125]) v5_99_124_0
  exact (check_cons rfl rfl)

private def hints5_99_125_0 : List ℕ := [208347243171789318595999,26846999057865744393057,0]

private theorem v5_99_125_0 : prune 5 [125,99] [134,135,145] hints5_99_125_0 = [145] := by decide +kernel

private def g5_99_125 : Guide := .node (hints5_99_125_0) []

private theorem p5_99_125 : sweep 5 (fun _ => false) 2 g5_99_125 [134,135,145] [125,99] = true := by
  apply node_checked (good := [145]) v5_99_125_0
  exact (check_cons rfl rfl)

private def hints5_99_134_0 : List ℕ := [48046361076711682547994,0]

private theorem v5_99_134_0 : prune 5 [134,99] [135,145] hints5_99_134_0 = [145] := by decide +kernel

private def g5_99_134 : Guide := .node (hints5_99_134_0) []

private theorem p5_99_134 : sweep 5 (fun _ => false) 2 g5_99_134 [135,145] [134,99] = true := by
  apply node_checked (good := [145]) v5_99_134_0
  exact (check_cons rfl rfl)

private def hints5_99_135_0 : List ℕ := [21423656300195136217958]

private theorem v5_99_135_0 : prune 5 [135,99] [145] hints5_99_135_0 = [] := by decide +kernel

private def g5_99_135 : Guide := .node (hints5_99_135_0) []

private theorem p5_99_135 : sweep 5 (fun _ => false) 2 g5_99_135 [145] [135,99] = true := by
  apply node_checked (good := []) v5_99_135_0
  exact rfl

private def hints5_99_0 : List ℕ := [1706802359481871160828783834,208473641046000428004119,213880016158816037118643,0,208344018594221178926289]

private theorem v5_99_0 : prune 5 [99] [100,102,103,105,109] hints5_99_0 = [105] := by decide +kernel

private def hints5_99_1 : List ℕ := [203368659664636399866800,0,0,106795187711596932658831,436630562264400197476575619]

private theorem v5_99_1 : prune 5 [99] [110,117,119,120,121] hints5_99_1 = [117,119] := by decide +kernel

private def hints5_99_2 : List ℕ := [53336522590606448260898,0,0,0,64035633914745283701427]

private theorem v5_99_2 : prune 5 [99] [122,123,124,125,129] hints5_99_2 = [123,124,125] := by decide +kernel

private def hints5_99_3 : List ℕ := [26736317477968919163701,208340100462721891609126,0,0,208344680470670695528097]

private theorem v5_99_3 : prune 5 [99] [132,133,134,135,138] hints5_99_3 = [134,135] := by decide +kernel

private def hints5_99_4 : List ℕ := [10592332554572619229307,0,16110993536925542939151]

private theorem v5_99_4 : prune 5 [99] [141,145,146] hints5_99_4 = [145] := by decide +kernel

private def g5_99 : Guide := .node (hints5_99_0 ++ hints5_99_1 ++ hints5_99_2 ++ hints5_99_3 ++ hints5_99_4) [(105,g5_99_105), (117,g5_99_117), (119,g5_99_119), (123,g5_99_123), (124,g5_99_124), (125,g5_99_125), (134,g5_99_134), (135,g5_99_135)]

private theorem p5_99 : sweep 5 (fun _ => false) 3 g5_99 [100,102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [99] = true := by
  apply node_checked (good := [105,117,119,123,124,125,134,135,145]) (join_pruning (by decide) v5_99_0 (join_pruning (by decide) v5_99_1 (join_pruning (by decide) v5_99_2 (join_pruning (by decide) v5_99_3 v5_99_4))))
  exact (check_cons p5_99_105 (check_cons p5_99_117 (check_cons p5_99_119 (check_cons p5_99_123 (check_cons p5_99_124 (check_cons p5_99_125 (check_cons p5_99_134 (check_cons p5_99_135 (check_cons rfl rfl)))))))))

private def hints5_100_0 : List ℕ := [213771252623290849751829,213784992069241284997909,74682802631240476701461,213784991827387274667416,149502796270234510955285]

private theorem v5_100_0 : prune 5 [100] [102,103,105,109,110] hints5_100_0 = [] := by decide +kernel

private def hints5_100_1 : List ℕ := [58562251733651784116758,69496533548165085074197,213771252623068256924437,830125187069225671537046293,26199500194351493065968]

private theorem v5_100_1 : prune 5 [100] [117,119,120,121,122] hints5_100_1 = [] := by decide +kernel

private def hints5_100_2 : List ℕ := [213766059182834862478101,213771252623349075576068,213769324849852352631573,213771251274103561548565,31989900000983963210517]

private theorem v5_100_2 : prune 5 [100] [123,124,125,129,132] hints5_100_2 = [] := by decide +kernel

private def hints5_100_3 : List ℕ := [213771252623224813695798,21127197767377107465160,1751230383352790146881236186,15964082003296315831061,31960143032870519616277]

private theorem v5_100_3 : prune 5 [100] [133,134,135,138,141] hints5_100_3 = [] := by decide +kernel

private def hints5_100_4 : List ℕ := [87860895162216013461891344,213768059338521846084373]

private theorem v5_100_4 : prune 5 [100] [145,146] hints5_100_4 = [] := by decide +kernel

private def g5_100 : Guide := .node (hints5_100_0 ++ hints5_100_1 ++ hints5_100_2 ++ hints5_100_3 ++ hints5_100_4) []

private theorem p5_100 : sweep 5 (fun _ => false) 3 g5_100 [102,103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [100] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_100_0 (join_pruning (by decide) v5_100_1 (join_pruning (by decide) v5_100_2 (join_pruning (by decide) v5_100_3 v5_100_4))))
  exact rfl

private def hints5_102_0 : List ℕ := [192292657141018783003415,208471682617985439293986,20403914594082342187799,192290024924091145970950,208471681018196020880202]

private theorem v5_102_0 : prune 5 [102] [103,105,109,110,117] hints5_102_0 = [] := by decide +kernel

private def hints5_102_1 : List ℕ := [208471681338153904564777,106793227844987425842577,31398864075928404945724,192292058405425775832034,47633336032408685964384]

private theorem v5_102_1 : prune 5 [102] [119,120,121,122,123] hints5_102_1 = [] := by decide +kernel

private def hints5_102_2 : List ℕ := [208471681344338918781719,80231891435729429345047,80194997947582084476876,0,208471681108289932112663]

private theorem v5_102_2 : prune 5 [102] [124,125,129,132,133] hints5_102_2 = [132] := by decide +kernel

private def hints5_102_3 : List ℕ := [48060769771423643611927,80231888965998143222584,80231891435817677501207,208471681270533939455978,80231891435808416477975]

private theorem v5_102_3 : prune 5 [102] [134,135,138,141,145] hints5_102_3 = [] := by decide +kernel

private def hints5_102_4 : List ℕ := [208471681672033783395095]

private theorem v5_102_4 : prune 5 [102] [146] hints5_102_4 = [] := by decide +kernel

private def g5_102 : Guide := .node (hints5_102_0 ++ hints5_102_1 ++ hints5_102_2 ++ hints5_102_3 ++ hints5_102_4) []

private theorem p5_102 : sweep 5 (fun _ => false) 3 g5_102 [103,105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [102] = true := by
  apply node_checked (good := [132]) (join_pruning (by decide) v5_102_0 (join_pruning (by decide) v5_102_1 (join_pruning (by decide) v5_102_2 (join_pruning (by decide) v5_102_3 v5_102_4))))
  exact (check_cons rfl rfl)

private def hints5_103_105_0 : List ℕ := [213875348339460269842829,10197541632219643994509,213874128673377440145805,213872830276774026322317,0]

private theorem v5_103_105_0 : prune 5 [105,103] [119,129,134,138,145] hints5_103_105_0 = [145] := by decide +kernel

private def g5_103_105 : Guide := .node (hints5_103_105_0) []

private theorem p5_103_105 : sweep 5 (fun _ => false) 2 g5_103_105 [119,129,134,138,145] [105,103] = true := by
  apply node_checked (good := [145]) v5_103_105_0
  exact (check_cons rfl rfl)

private def hints5_103_119_0 : List ℕ := [80170793201387253359879,213874127393545903023367,213872830685961372361991,69496547058865842220875]

private theorem v5_103_119_0 : prune 5 [119,103] [129,134,138,145] hints5_103_119_0 = [] := by decide +kernel

private def g5_103_119 : Guide := .node (hints5_103_119_0) []

private theorem p5_103_119 : sweep 5 (fun _ => false) 2 g5_103_119 [129,134,138,145] [119,103] = true := by
  apply node_checked (good := []) v5_103_119_0
  exact rfl

private def hints5_103_129_0 : List ℕ := [10111947900484781385707,10478985083655771187179,0]

private theorem v5_103_129_0 : prune 5 [129,103] [134,138,145] hints5_103_129_0 = [145] := by decide +kernel

private def g5_103_129 : Guide := .node (hints5_103_129_0) []

private theorem p5_103_129 : sweep 5 (fun _ => false) 2 g5_103_129 [134,138,145] [129,103] = true := by
  apply node_checked (good := [145]) v5_103_129_0
  exact (check_cons rfl rfl)

private def hints5_103_134_0 : List ℕ := [21106207368758596846286,213874127646768000140817]

private theorem v5_103_134_0 : prune 5 [134,103] [138,145] hints5_103_134_0 = [] := by decide +kernel

private def g5_103_134 : Guide := .node (hints5_103_134_0) []

private theorem p5_103_134 : sweep 5 (fun _ => false) 2 g5_103_134 [138,145] [134,103] = true := by
  apply node_checked (good := []) v5_103_134_0
  exact rfl

private def hints5_103_138_0 : List ℕ := [213872835113674949592593]

private theorem v5_103_138_0 : prune 5 [138,103] [145] hints5_103_138_0 = [] := by decide +kernel

private def g5_103_138 : Guide := .node (hints5_103_138_0) []

private theorem p5_103_138 : sweep 5 (fun _ => false) 2 g5_103_138 [145] [138,103] = true := by
  apply node_checked (good := []) v5_103_138_0
  exact rfl

private def hints5_103_0 : List ℕ := [0,14353244761545776216259413814789,203383015068877065311152,58945008401958986360337,0]

private theorem v5_103_0 : prune 5 [103] [105,109,110,117,119] hints5_103_0 = [105,119] := by decide +kernel

private def hints5_103_1 : List ℕ := [213884584592785874761359,31104342170931872098987,53314288553932662634274,48245897009081997878821,213873442765922878532705]

private theorem v5_103_1 : prune 5 [103] [120,121,122,123,124] hints5_103_1 = [] := by decide +kernel

private def hints5_103_2 : List ℕ := [213872780736777618074889,0,26736993017824829433361,213874122809466600859153,0]

private theorem v5_103_2 : prune 5 [103] [125,129,132,133,134] hints5_103_2 = [129,134] := by decide +kernel

private def hints5_103_3 : List ℕ := [213874789342211454084625,0,213875451290276761871889,0,58885804000294748698861]

private theorem v5_103_3 : prune 5 [103] [135,138,141,145,146] hints5_103_3 = [138,145] := by decide +kernel

private def g5_103 : Guide := .node (hints5_103_0 ++ hints5_103_1 ++ hints5_103_2 ++ hints5_103_3) [(105,g5_103_105), (119,g5_103_119), (129,g5_103_129), (134,g5_103_134), (138,g5_103_138)]

private theorem p5_103 : sweep 5 (fun _ => false) 3 g5_103 [105,109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [103] = true := by
  apply node_checked (good := [105,119,129,134,138,145]) (join_pruning (by decide) v5_103_0 (join_pruning (by decide) v5_103_1 (join_pruning (by decide) v5_103_2 v5_103_3)))
  exact (check_cons p5_103_105 (check_cons p5_103_119 (check_cons p5_103_129 (check_cons p5_103_134 (check_cons p5_103_138 (check_cons rfl rfl))))))

private def hints5_105_117_0 : List ℕ := [122386676084570171057985,53278053789721582151489,47644432104638539899873,58554469513495697598273,0]

private theorem v5_105_117_0 : prune 5 [117,105] [119,121,123,124,125] hints5_105_117_0 = [125] := by decide +kernel

private def hints5_105_117_1 : List ℕ := [64011446752836666304333,74858789793723478746945,21118013884300344207169,26688930594638534018881,74859501362464603285313]

private theorem v5_105_117_1 : prune 5 [117,105] [129,132,134,135,145] hints5_105_117_1 = [] := by decide +kernel

private def g5_105_117 : Guide := .node (hints5_105_117_0 ++ hints5_105_117_1) []

private theorem p5_105_117 : sweep 5 (fun _ => false) 2 g5_105_117 [119,121,123,124,125,129,132,134,135,145] [117,105] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_105_117_0 v5_105_117_1)
  exact (check_cons rfl rfl)

private def hints5_105_119_0 : List ℕ := [74863392472572435867445,42505753420205476717247,74861445637768624907381,74865342531200893756533,74869258990519520240757]

private theorem v5_105_119_0 : prune 5 [119,105] [121,123,124,125,129] hints5_105_119_0 = [] := by decide +kernel

private def hints5_105_119_1 : List ℕ := [74860131866451487663221,21118014204258223039605,26830706471454646592629,74859501362503650029387]

private theorem v5_105_119_1 : prune 5 [119,105] [132,134,135,145] hints5_105_119_1 = [] := by decide +kernel

private def g5_105_119 : Guide := .node (hints5_105_119_0 ++ hints5_105_119_1) []

private theorem p5_105_119 : sweep 5 (fun _ => false) 2 g5_105_119 [121,123,124,125,129,132,134,135,145] [119,105] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_105_119_0 v5_105_119_1)
  exact rfl

private def hints5_105_121_0 : List ℕ := [53280012855589271635765,128466959307302974693935,74863391681089553196853,10197541636531185689865,32174366079878313641781]

private theorem v5_105_121_0 : prune 5 [121,105] [123,124,125,129,132] hints5_105_121_0 = [] := by decide +kernel

private def hints5_105_121_1 : List ℕ := [21118014128167240247280,122379533054276206110837,175325831791990029106382645]

private theorem v5_105_121_1 : prune 5 [121,105] [134,135,145] hints5_105_121_1 = [] := by decide +kernel

private def g5_105_121 : Guide := .node (hints5_105_121_0 ++ hints5_105_121_1) []

private theorem p5_105_121 : sweep 5 (fun _ => false) 2 g5_105_121 [123,124,125,129,132,134,135,145] [121,105] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_105_121_0 v5_105_121_1)
  exact rfl

private def hints5_105_123_0 : List ℕ := [128468940107386618034101,0,48229575964208348661557,26716699798069926561589,47633336592602252093121]

private theorem v5_105_123_0 : prune 5 [123,105] [124,125,129,132,134] hints5_105_123_0 = [125] := by decide +kernel

private def hints5_105_123_1 : List ℕ := [42505120182947845759691,21403411982231173465909]

private theorem v5_105_123_1 : prune 5 [123,105] [135,145] hints5_105_123_1 = [] := by decide +kernel

private def g5_105_123 : Guide := .node (hints5_105_123_0 ++ hints5_105_123_1) []

private theorem p5_105_123 : sweep 5 (fun _ => false) 2 g5_105_123 [124,125,129,132,134,135,145] [123,105] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_105_123_0 v5_105_123_1)
  exact (check_cons rfl rfl)

private def hints5_105_124_0 : List ℕ := [128467688425615523225872,80174108341009350309813,31991158838146499183884,128465702338317995390901,26830703918054986135477]

private theorem v5_105_124_0 : prune 5 [124,105] [125,129,132,134,135] hints5_105_124_0 = [] := by decide +kernel

private def hints5_105_124_1 : List ℕ := [128464432570379385878453]

private theorem v5_105_124_1 : prune 5 [124,105] [145] hints5_105_124_1 = [] := by decide +kernel

private def g5_105_124 : Guide := .node (hints5_105_124_0 ++ hints5_105_124_1) []

private theorem p5_105_124 : sweep 5 (fun _ => false) 2 g5_105_124 [125,129,132,134,135,145] [124,105] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_105_124_0 v5_105_124_1)
  exact rfl

private def hints5_105_125_0 : List ℕ := [0,26719338907451573838971,69264017839040162637215,37388044717936559793713,74859500571011513232357]

private theorem v5_105_125_0 : prune 5 [125,105] [129,132,134,135,145] hints5_105_125_0 = [129] := by decide +kernel

private def g5_105_125 : Guide := .node (hints5_105_125_0) []

private theorem p5_105_125 : sweep 5 (fun _ => false) 2 g5_105_125 [129,132,134,135,145] [125,105] = true := by
  apply node_checked (good := [129]) v5_105_125_0
  exact (check_cons rfl rfl)

private def hints5_105_129_0 : List ℕ := [32180908940588686418197,64011446753071341151077,26829379780482422089525,80172162785970472527669]

private theorem v5_105_129_0 : prune 5 [129,105] [132,134,135,145] hints5_105_129_0 = [] := by decide +kernel

private def g5_105_129 : Guide := .node (hints5_105_129_0) []

private theorem p5_105_129 : sweep 5 (fun _ => false) 2 g5_105_129 [132,134,135,145] [129,105] = true := by
  apply node_checked (good := []) v5_105_129_0
  exact rfl

private def hints5_105_132_0 : List ℕ := [48037912961527453229480,26714141753481614665525,0]

private theorem v5_105_132_0 : prune 5 [132,105] [134,135,145] hints5_105_132_0 = [145] := by decide +kernel

private def g5_105_132 : Guide := .node (hints5_105_132_0) []

private theorem p5_105_132 : sweep 5 (fun _ => false) 2 g5_105_132 [134,135,145] [132,105] = true := by
  apply node_checked (good := [145]) v5_105_132_0
  exact (check_cons rfl rfl)

private def hints5_105_134_0 : List ℕ := [48050262154490279272730,74859490850778984744757]

private theorem v5_105_134_0 : prune 5 [134,105] [135,145] hints5_105_134_0 = [] := by decide +kernel

private def g5_105_134 : Guide := .node (hints5_105_134_0) []

private theorem p5_105_134 : sweep 5 (fun _ => false) 2 g5_105_134 [135,145] [134,105] = true := by
  apply node_checked (good := []) v5_105_134_0
  exact rfl

private def hints5_105_135_0 : List ℕ := [74859501362777191523174]

private theorem v5_105_135_0 : prune 5 [135,105] [145] hints5_105_135_0 = [] := by decide +kernel

private def g5_105_135 : Guide := .node (hints5_105_135_0) []

private theorem p5_105_135 : sweep 5 (fun _ => false) 2 g5_105_135 [145] [135,105] = true := by
  apply node_checked (good := []) v5_105_135_0
  exact rfl

private def hints5_105_0 : List ℕ := [122378191690240206741905,203366046295775395623856,0,0,149870488249676263298703]

private theorem v5_105_0 : prune 5 [105] [109,110,117,119,120] hints5_105_0 = [117,119] := by decide +kernel

private def hints5_105_1 : List ℕ := [0,26209315649827772430114,0,0,0]

private theorem v5_105_1 : prune 5 [105] [121,122,123,124,125] hints5_105_1 = [121,123,124,125] := by decide +kernel

private def hints5_105_2 : List ℕ := [0,0,42879371346727394816677,0,0]

private theorem v5_105_2 : prune 5 [105] [129,132,133,134,135] hints5_105_2 = [129,132,134,135] := by decide +kernel

private def hints5_105_3 : List ℕ := [613243561270082659573737157,87058635185630645267641585,0,21442306182643515307979]

private theorem v5_105_3 : prune 5 [105] [138,141,145,146] hints5_105_3 = [145] := by decide +kernel

private def g5_105 : Guide := .node (hints5_105_0 ++ hints5_105_1 ++ hints5_105_2 ++ hints5_105_3) [(117,g5_105_117), (119,g5_105_119), (121,g5_105_121), (123,g5_105_123), (124,g5_105_124), (125,g5_105_125), (129,g5_105_129), (132,g5_105_132), (134,g5_105_134), (135,g5_105_135)]

private theorem p5_105 : sweep 5 (fun _ => false) 3 g5_105 [109,110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [105] = true := by
  apply node_checked (good := [117,119,121,123,124,125,129,132,134,135,145]) (join_pruning (by decide) v5_105_0 (join_pruning (by decide) v5_105_1 (join_pruning (by decide) v5_105_2 v5_105_3)))
  exact (check_cons p5_105_117 (check_cons p5_105_119 (check_cons p5_105_121 (check_cons p5_105_123 (check_cons p5_105_124 (check_cons p5_105_125 (check_cons p5_105_129 (check_cons p5_105_132 (check_cons p5_105_134 (check_cons p5_105_135 (check_cons rfl rfl)))))))))))

private def hints5_109_117_0 : List ℕ := [58927383779193098806525,58920143868967515727101,26528908690497499038973,58921512963254203167989]

private theorem v5_109_117_0 : prune 5 [117,109] [119,129,135,145] hints5_109_117_0 = [] := by decide +kernel

private def g5_109_117 : Guide := .node (hints5_109_117_0) []

private theorem p5_109_117 : sweep 5 (fun _ => false) 2 g5_109_117 [119,129,135,145] [117,109] = true := by
  apply node_checked (good := []) v5_109_117_0
  exact rfl

private def hints5_109_119_0 : List ℕ := [10111306464623567971893,218539870804034703142298903,21410594817721508656373]

private theorem v5_109_119_0 : prune 5 [119,109] [129,135,145] hints5_109_119_0 = [] := by decide +kernel

private def g5_109_119 : Guide := .node (hints5_109_119_0) []

private theorem p5_109_119 : sweep 5 (fun _ => false) 2 g5_109_119 [129,135,145] [119,109] = true := by
  apply node_checked (good := []) v5_109_119_0
  exact rfl

private def hints5_109_129_0 : List ℕ := [26675226221080728909009,21399457415842999743733]

private theorem v5_109_129_0 : prune 5 [129,109] [135,145] hints5_109_129_0 = [] := by decide +kernel

private def g5_109_129 : Guide := .node (hints5_109_129_0) []

private theorem p5_109_129 : sweep 5 (fun _ => false) 2 g5_109_129 [135,145] [129,109] = true := by
  apply node_checked (good := []) v5_109_129_0
  exact rfl

private def hints5_109_135_0 : List ℕ := [26528908690479777633525]

private theorem v5_109_135_0 : prune 5 [135,109] [145] hints5_109_135_0 = [] := by decide +kernel

private def g5_109_135 : Guide := .node (hints5_109_135_0) []

private theorem p5_109_135 : sweep 5 (fun _ => false) 2 g5_109_135 [145] [135,109] = true := by
  apply node_checked (good := []) v5_109_135_0
  exact rfl

private def hints5_109_0 : List ℕ := [53169234259484988154111,0,0,25827257351870927742665,53278052187908586742757]

private theorem v5_109_0 : prune 5 [109] [110,117,119,120,121] hints5_109_0 = [117,119] := by decide +kernel

private def hints5_109_1 : List ℕ := [26199497399363751400657,48222279720907501610105,128465017545198852421557,37374333280075844072657,0]

private theorem v5_109_1 : prune 5 [109] [122,123,124,125,129] hints5_109_1 = [129] := by decide +kernel

private def hints5_109_2 : List ℕ := [31988555046897133204689,42872805086730280119837,21105565932731259335889,0,16013053182316128564433]

private theorem v5_109_2 : prune 5 [109] [132,133,134,135,138] hints5_109_2 = [135] := by decide +kernel

private def hints5_109_3 : List ℕ := [31952251448141099218129,0,21442304662697846895825]

private theorem v5_109_3 : prune 5 [109] [141,145,146] hints5_109_3 = [145] := by decide +kernel

private def g5_109 : Guide := .node (hints5_109_0 ++ hints5_109_1 ++ hints5_109_2 ++ hints5_109_3) [(117,g5_109_117), (119,g5_109_119), (129,g5_109_129), (135,g5_109_135)]

private theorem p5_109 : sweep 5 (fun _ => false) 3 g5_109 [110,117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [109] = true := by
  apply node_checked (good := [117,119,129,135,145]) (join_pruning (by decide) v5_109_0 (join_pruning (by decide) v5_109_1 (join_pruning (by decide) v5_109_2 v5_109_3)))
  exact (check_cons p5_109_117 (check_cons p5_109_119 (check_cons p5_109_129 (check_cons p5_109_135 (check_cons rfl rfl)))))

private def hints5_110_0 : List ℕ := [96273359306909658690480,96273359546924099904042,96268146221565963798070,96273359632914861110192,26199497319649151157222]

private theorem v5_110_0 : prune 5 [110] [117,119,120,121,122] hints5_110_0 = [] := by decide +kernel

private def hints5_110_1 : List ℕ := [203375155964016290911152,203368658787640652354480,0,80187798480701909005232,203368658787640786572208]

private theorem v5_110_1 : prune 5 [110] [123,124,125,129,132] hints5_110_1 = [125] := by decide +kernel

private def hints5_110_2 : List ℕ := [42888482127105253225392,96257686777702330533134,26544666705861388144304,15956236338404758975408,10606680160105285465008]

private theorem v5_110_2 : prune 5 [110] [133,134,135,138,141] hints5_110_2 = [] := by decide +kernel

private def hints5_110_3 : List ℕ := [203358214940173902304176,96257728045427590296496]

private theorem v5_110_3 : prune 5 [110] [145,146] hints5_110_3 = [] := by decide +kernel

private def g5_110 : Guide := .node (hints5_110_0 ++ hints5_110_1 ++ hints5_110_2 ++ hints5_110_3) []

private theorem p5_110 : sweep 5 (fun _ => false) 3 g5_110 [117,119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [110] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_110_0 (join_pruning (by decide) v5_110_1 (join_pruning (by decide) v5_110_2 v5_110_3)))
  exact (check_cons rfl rfl)

private def hints5_117_119_0 : List ℕ := [53281344571024315842971,58551858541959816741273,82534986712739400853431267,69471673673832791605657,26718032863500567642521]

private theorem v5_117_119_0 : prune 5 [119,117] [121,124,125,129,132] hints5_117_119_0 = [] := by decide +kernel

private def hints5_117_119_1 : List ℕ := [58927382995936890388889,69493249625733220860313,21405371677884355391307,16094044777891479224729]

private theorem v5_117_119_1 : prune 5 [119,117] [134,135,145,146] hints5_117_119_1 = [] := by decide +kernel

private def g5_117_119 : Guide := .node (hints5_117_119_0 ++ hints5_117_119_1) []

private theorem p5_117_119 : sweep 5 (fun _ => false) 2 g5_117_119 [121,124,125,129,132,134,135,145,146] [119,117] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_117_119_0 v5_117_119_1)
  exact rfl

private def hints5_117_121_0 : List ℕ := [53281344565526805258799,37379606841298486141633,31582064649936347702545,26569815536523602488269,53281344568100136790000]

private theorem v5_117_121_0 : prune 5 [121,117] [124,125,129,132,134] hints5_117_121_0 = [] := by decide +kernel

private def hints5_117_121_1 : List ℕ := [53276032634512378955893,10705615557816841595853,16092064902656577174031]

private theorem v5_117_121_1 : prune 5 [121,117] [135,145,146] hints5_117_121_1 = [] := by decide +kernel

private def g5_117_121 : Guide := .node (hints5_117_121_0 ++ hints5_117_121_1) []

private theorem p5_117_121 : sweep 5 (fun _ => false) 2 g5_117_121 [124,125,129,132,134,135,145,146] [121,117] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_117_121_0 v5_117_121_1)
  exact rfl

private def hints5_117_124_0 : List ℕ := [37377607316877132341520,37337444136255642187701,36895322452629651031308,58554469513594116552629,58554469513672059692448]

private theorem v5_117_124_0 : prune 5 [124,117] [125,129,132,134,135] hints5_117_124_0 = [] := by decide +kernel

private def hints5_117_124_1 : List ℕ := [21405370887894864017333,58557153984742581991349]

private theorem v5_117_124_1 : prune 5 [124,117] [145,146] hints5_117_124_1 = [] := by decide +kernel

private def g5_117_124 : Guide := .node (hints5_117_124_0 ++ hints5_117_124_1) []

private theorem p5_117_124 : sweep 5 (fun _ => false) 2 g5_117_124 [125,129,132,134,135,145,146] [124,117] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_117_124_0 v5_117_124_1)
  exact rfl

private def hints5_117_125_129_0 : List ℕ := [37375715731770191538565,16090123129348020402703]

private theorem v5_117_125_129_0 : prune 5 [129,125,117] [145,146] hints5_117_125_129_0 = [] := by decide +kernel

private def g5_117_125_129 : Guide := .node (hints5_117_125_129_0) []

private theorem p5_117_125_129 : sweep 5 (fun _ => false) 1 g5_117_125_129 [145,146] [129,125,117] = true := by
  apply node_checked (good := []) v5_117_125_129_0
  exact rfl

private def hints5_117_125_145_0 : List ℕ := [37375715731230131609892]

private theorem v5_117_125_145_0 : prune 5 [145,125,117] [146] hints5_117_125_145_0 = [] := by decide +kernel

private def g5_117_125_145 : Guide := .node (hints5_117_125_145_0) []

private theorem p5_117_125_145 : sweep 5 (fun _ => false) 1 g5_117_125_145 [146] [145,125,117] = true := by
  apply node_checked (good := []) v5_117_125_145_0
  exact rfl

private def hints5_117_125_0 : List ℕ := [0,26715447715264627516546,48037156679398258582943,26681139367283178349984,0]

private theorem v5_117_125_0 : prune 5 [125,117] [129,132,134,135,145] hints5_117_125_0 = [129,145] := by decide +kernel

private def hints5_117_125_1 : List ℕ := [0]

private theorem v5_117_125_1 : prune 5 [125,117] [146] hints5_117_125_1 = [146] := by decide +kernel

private def g5_117_125 : Guide := .node (hints5_117_125_0 ++ hints5_117_125_1) [(129,g5_117_125_129), (145,g5_117_125_145)]

private theorem p5_117_125 : sweep 5 (fun _ => false) 2 g5_117_125 [129,132,134,135,145,146] [125,117] = true := by
  apply node_checked (good := [129,145,146]) (join_pruning (by decide) v5_117_125_0 v5_117_125_1)
  exact (check_cons p5_117_125_129 (check_cons p5_117_125_145 (check_cons rfl rfl)))

private def hints5_117_129_0 : List ℕ := [26712119549798940451093,10110001705138019935077,26675230565251170248096,21405370489861993556357,16092708196633642695183]

private theorem v5_117_129_0 : prune 5 [129,117] [132,134,135,145,146] hints5_117_129_0 = [] := by decide +kernel

private def g5_117_129 : Guide := .node (hints5_117_129_0) []

private theorem p5_117_129 : sweep 5 (fun _ => false) 2 g5_117_129 [132,134,135,145,146] [129,117] = true := by
  apply node_checked (good := []) v5_117_129_0
  exact rfl

private def hints5_117_132_0 : List ℕ := [48042469004560938607016,26677235394805549835680,87673835420439621271742853,0]

private theorem v5_117_132_0 : prune 5 [132,117] [134,135,145,146] hints5_117_132_0 = [146] := by decide +kernel

private def g5_117_132 : Guide := .node (hints5_117_132_0) []

private theorem p5_117_132 : sweep 5 (fun _ => false) 2 g5_117_132 [134,135,145,146] [132,117] = true := by
  apply node_checked (good := [146]) v5_117_132_0
  exact (check_cons rfl rfl)

private def hints5_117_134_0 : List ℕ := [26528253089629290701082,10701688418911671290245,58557153658972029363192]

private theorem v5_117_134_0 : prune 5 [134,117] [135,145,146] hints5_117_134_0 = [] := by decide +kernel

private def g5_117_134 : Guide := .node (hints5_117_134_0) []

private theorem p5_117_134 : sweep 5 (fun _ => false) 2 g5_117_134 [135,145,146] [134,117] = true := by
  apply node_checked (good := []) v5_117_134_0
  exact rfl

private def hints5_117_135_0 : List ℕ := [26680522374134228632992,16088817807295162475936]

private theorem v5_117_135_0 : prune 5 [135,117] [145,146] hints5_117_135_0 = [] := by decide +kernel

private def g5_117_135 : Guide := .node (hints5_117_135_0) []

private theorem p5_117_135 : sweep 5 (fun _ => false) 2 g5_117_135 [145,146] [135,117] = true := by
  apply node_checked (good := []) v5_117_135_0
  exact rfl

private def hints5_117_145_0 : List ℕ := [0]

private theorem v5_117_145_0 : prune 5 [145,117] [146] hints5_117_145_0 = [146] := by decide +kernel

private def g5_117_145 : Guide := .node (hints5_117_145_0) []

private theorem p5_117_145 : sweep 5 (fun _ => false) 2 g5_117_145 [146] [145,117] = true := by
  apply node_checked (good := [146]) v5_117_145_0
  exact (check_cons rfl rfl)

private def hints5_117_0 : List ℕ := [0,48116256141699550590607,0,53314288554196672463695,395075065366485132210293125]

private theorem v5_117_0 : prune 5 [117] [119,120,121,122,123] hints5_117_0 = [119,121] := by decide +kernel

private def hints5_117_1 : List ℕ := [0,0,0,0,42872819165967259740565]

private theorem v5_117_1 : prune 5 [117] [124,125,129,132,133] hints5_117_1 = [124,125,129,132] := by decide +kernel

private def hints5_117_2 : List ℕ := [0,0,15945134965333255305735,58553866031312662867493,0]

private theorem v5_117_2 : prune 5 [117] [134,135,138,141,145] hints5_117_2 = [134,135,145] := by decide +kernel

private def hints5_117_3 : List ℕ := [0]

private theorem v5_117_3 : prune 5 [117] [146] hints5_117_3 = [146] := by decide +kernel

private def g5_117 : Guide := .node (hints5_117_0 ++ hints5_117_1 ++ hints5_117_2 ++ hints5_117_3) [(119,g5_117_119), (121,g5_117_121), (124,g5_117_124), (125,g5_117_125), (129,g5_117_129), (132,g5_117_132), (134,g5_117_134), (135,g5_117_135), (145,g5_117_145)]

private theorem p5_117 : sweep 5 (fun _ => false) 3 g5_117 [119,120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [117] = true := by
  apply node_checked (good := [119,121,124,125,129,132,134,135,145,146]) (join_pruning (by decide) v5_117_0 (join_pruning (by decide) v5_117_1 (join_pruning (by decide) v5_117_2 v5_117_3)))
  exact (check_cons p5_117_119 (check_cons p5_117_121 (check_cons p5_117_124 (check_cons p5_117_125 (check_cons p5_117_129 (check_cons p5_117_132 (check_cons p5_117_134 (check_cons p5_117_135 (check_cons p5_117_145 (check_cons rfl rfl))))))))))

private def hints5_119_121_0 : List ℕ := [42505141179850555974335,69474272406092665758255,0,69471672473736139351313,31989897609448915430349]

private theorem v5_119_121_0 : prune 5 [121,119] [123,124,125,129,132] hints5_119_121_0 = [125] := by decide +kernel

private def hints5_119_121_1 : List ℕ := [69473024915505984398460,21330939817708075198448,31583332640174423271541,53278052839213380516359,53280727574970782822219]

private theorem v5_119_121_1 : prune 5 [121,119] [133,134,135,138,145] hints5_119_121_1 = [] := by decide +kernel

private def hints5_119_121_2 : List ℕ := [16092064500774592439723]

private theorem v5_119_121_2 : prune 5 [121,119] [146] hints5_119_121_2 = [] := by decide +kernel

private def g5_119_121 : Guide := .node (hints5_119_121_0 ++ hints5_119_121_1 ++ hints5_119_121_2) []

private theorem p5_119_121 : sweep 5 (fun _ => false) 2 g5_119_121 [123,124,125,129,132,133,134,135,138,145,146] [121,119] = true := by
  apply node_checked (good := [125]) (join_pruning (by decide) v5_119_121_0 (join_pruning (by decide) v5_119_121_1 v5_119_121_2))
  exact (check_cons rfl rfl)

private def hints5_119_123_0 : List ℕ := [36897943471196722487999,48232160547090713797603,48224977306146981233343,26712786481636903019199,176099793552771753411263]

private theorem v5_119_123_0 : prune 5 [123,119] [124,125,129,132,133] hints5_119_123_0 = [] := by decide +kernel

private def hints5_119_123_1 : List ℕ := [42505142062603371538113,42505141179987726525119,15943175570212003506441,21403411816030030786379,58892360022743001391807]

private theorem v5_119_123_1 : prune 5 [123,119] [134,135,138,145,146] hints5_119_123_1 = [] := by decide +kernel

private def g5_119_123 : Guide := .node (hints5_119_123_0 ++ hints5_119_123_1) []

private theorem p5_119_123 : sweep 5 (fun _ => false) 2 g5_119_123 [124,125,129,132,133,134,135,138,145,146] [123,119] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_119_123_0 v5_119_123_1)
  exact rfl

private def hints5_119_124_0 : List ℕ := [128467632665476303291363,128471606557185880258485,31991158367555522495756,111919448568708725146748,128465702338102928349109]

private theorem v5_119_124_0 : prune 5 [124,119] [125,129,132,133,134] hints5_119_124_0 = [] := by decide +kernel

private def hints5_119_124_1 : List ℕ := [218539872817306464303883543,16013053751352721733557,10705642013175089377099,58886511067635306112427]

private theorem v5_119_124_1 : prune 5 [124,119] [135,138,145,146] hints5_119_124_1 = [] := by decide +kernel

private def g5_119_124 : Guide := .node (hints5_119_124_0 ++ hints5_119_124_1) []

private theorem p5_119_124 : sweep 5 (fun _ => false) 2 g5_119_124 [125,129,132,133,134,135,138,145,146] [124,119] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_119_124_0 v5_119_124_1)
  exact rfl

private def hints5_119_125_0 : List ℕ := [0,26723256957038073234409,21069331416045542302844,48047695102459934876643,26844377090892687860707]

private theorem v5_119_125_0 : prune 5 [125,119] [129,132,133,134,135] hints5_119_125_0 = [129] := by decide +kernel

private def hints5_119_125_1 : List ℕ := [15950359140920635483113,21410594663809721118539,16092748962007021347817]

private theorem v5_119_125_1 : prune 5 [125,119] [138,145,146] hints5_119_125_1 = [] := by decide +kernel

private def g5_119_125 : Guide := .node (hints5_119_125_0 ++ hints5_119_125_1) []

private theorem p5_119_125 : sweep 5 (fun _ => false) 2 g5_119_125 [129,132,133,134,135,138,145,146] [125,119] = true := by
  apply node_checked (good := [129]) (join_pruning (by decide) v5_119_125_0 v5_119_125_1)
  exact (check_cons rfl rfl)

private def hints5_119_129_0 : List ℕ := [32174382421379160367381,64012788508059743085692,21214990214956226970469,1800489215222861887416290583831,16013053028973550137736]

private theorem v5_119_129_0 : prune 5 [129,119] [132,133,134,135,138] hints5_119_129_0 = [] := by decide +kernel

private def hints5_119_129_1 : List ℕ := [10711483748092384603979,16094041987967212447147]

private theorem v5_119_129_1 : prune 5 [129,119] [145,146] hints5_119_129_1 = [] := by decide +kernel

private def g5_119_129 : Guide := .node (hints5_119_129_0 ++ hints5_119_129_1) []

private theorem p5_119_129 : sweep 5 (fun _ => false) 2 g5_119_129 [132,133,134,135,138,145,146] [129,119] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_119_129_0 v5_119_129_1)
  exact rfl

private def hints5_119_132_0 : List ℕ := [26566461150010982712444,26716750615672428954024,32174383305898233242895,15950359140920635483126,10711483748102182498123]

private theorem v5_119_132_0 : prune 5 [132,119] [133,134,135,138,145] hints5_119_132_0 = [] := by decide +kernel

private def hints5_119_132_1 : List ℕ := [0]

private theorem v5_119_132_1 : prune 5 [132,119] [146] hints5_119_132_1 = [146] := by decide +kernel

private def g5_119_132 : Guide := .node (hints5_119_132_0 ++ hints5_119_132_1) []

private theorem p5_119_132 : sweep 5 (fun _ => false) 2 g5_119_132 [133,134,135,138,145,146] [132,119] = true := by
  apply node_checked (good := [146]) (join_pruning (by decide) v5_119_132_0 v5_119_132_1)
  exact (check_cons rfl rfl)

private def hints5_119_133_0 : List ℕ := [21069331415987255551100,21190524398830243406972,21069332372747493082236,10702262202943696506699,21069331416172918563964]

private theorem v5_119_133_0 : prune 5 [133,119] [134,135,138,145,146] hints5_119_133_0 = [] := by decide +kernel

private def g5_119_133 : Guide := .node (hints5_119_133_0) []

private theorem p5_119_133 : sweep 5 (fun _ => false) 2 g5_119_133 [134,135,138,145,146] [133,119] = true := by
  apply node_checked (good := []) v5_119_133_0
  exact rfl

private def hints5_119_134_0 : List ℕ := [69476304014891613897999,21107531427049043772110,10701688418950728650571,3223769746742565019017902228907]

private theorem v5_119_134_0 : prune 5 [134,119] [135,138,145,146] hints5_119_134_0 = [] := by decide +kernel

private def g5_119_134 : Guide := .node (hints5_119_134_0) []

private theorem p5_119_134 : sweep 5 (fun _ => false) 2 g5_119_134 [135,138,145,146] [134,119] = true := by
  apply node_checked (good := []) v5_119_134_0
  exact rfl

private def hints5_119_135_0 : List ℕ := [69477592682758781756687,69473051779611662348107,16094041988231041737999]

private theorem v5_119_135_0 : prune 5 [135,119] [138,145,146] hints5_119_135_0 = [] := by decide +kernel

private def g5_119_135 : Guide := .node (hints5_119_135_0) []

private theorem p5_119_135 : sweep 5 (fun _ => false) 2 g5_119_135 [138,145,146] [135,119] = true := by
  apply node_checked (good := []) v5_119_135_0
  exact rfl

private def hints5_119_138_0 : List ℕ := [10700395885857678102347,16092748962007064044971]

private theorem v5_119_138_0 : prune 5 [138,119] [145,146] hints5_119_138_0 = [] := by decide +kernel

private def g5_119_138 : Guide := .node (hints5_119_138_0) []

private theorem p5_119_138 : sweep 5 (fun _ => false) 2 g5_119_138 [145,146] [138,119] = true := by
  apply node_checked (good := []) v5_119_138_0
  exact rfl

private def hints5_119_145_0 : List ℕ := [58885158766860995751755]

private theorem v5_119_145_0 : prune 5 [145,119] [146] hints5_119_145_0 = [] := by decide +kernel

private def g5_119_145 : Guide := .node (hints5_119_145_0) []

private theorem p5_119_145 : sweep 5 (fun _ => false) 2 g5_119_145 [146] [145,119] = true := by
  apply node_checked (good := []) v5_119_145_0
  exact rfl

private def hints5_119_0 : List ℕ := [149867223058956691142287,0,69473636362766239679021,0,0]

private theorem v5_119_0 : prune 5 [119] [120,121,122,123,124] hints5_119_0 = [121,123,124] := by decide +kernel

private def hints5_119_1 : List ℕ := [0,0,0,0,0]

private theorem v5_119_1 : prune 5 [119] [125,129,132,133,134] hints5_119_1 = [125,129,132,133,134] := by decide +kernel

private def hints5_119_2 : List ℕ := [0,0,87058635185630361598469832,0,0]

private theorem v5_119_2 : prune 5 [119] [135,138,141,145,146] hints5_119_2 = [135,138,145,146] := by decide +kernel

private def g5_119 : Guide := .node (hints5_119_0 ++ hints5_119_1 ++ hints5_119_2) [(121,g5_119_121), (123,g5_119_123), (124,g5_119_124), (125,g5_119_125), (129,g5_119_129), (132,g5_119_132), (133,g5_119_133), (134,g5_119_134), (135,g5_119_135), (138,g5_119_138), (145,g5_119_145)]

private theorem p5_119 : sweep 5 (fun _ => false) 3 g5_119 [120,121,122,123,124,125,129,132,133,134,135,138,141,145,146] [119] = true := by
  apply node_checked (good := [121,123,124,125,129,132,133,134,135,138,145,146]) (join_pruning (by decide) v5_119_0 (join_pruning (by decide) v5_119_1 v5_119_2))
  exact (check_cons p5_119_121 (check_cons p5_119_123 (check_cons p5_119_124 (check_cons p5_119_125 (check_cons p5_119_129 (check_cons p5_119_132 (check_cons p5_119_133 (check_cons p5_119_134 (check_cons p5_119_135 (check_cons p5_119_138 (check_cons p5_119_145 (check_cons rfl rfl))))))))))))

private def hints5_120_0 : List ℕ := [149867223139780928050831,53316927663578310369692,106774943555193633986191,10057899574105606829052448506560,149869802261447332455255]

private theorem v5_120_0 : prune 5 [120] [121,122,123,124,125] hints5_120_0 = [] := by decide +kernel

private def hints5_120_1 : List ℕ := [64023235503773845976719,149865255066715020191580,42872805167720876521103,48037911850470985557117,149867221944051936343695]

private theorem v5_120_1 : prune 5 [120] [129,132,133,134,135] hints5_120_1 = [] := by decide +kernel

private def hints5_120_2 : List ℕ := [149863305008135011374735,149862641864045012366991,149862656489798973757071,149867221868185647183503]

private theorem v5_120_2 : prune 5 [120] [138,141,145,146] hints5_120_2 = [] := by decide +kernel

private def g5_120 : Guide := .node (hints5_120_0 ++ hints5_120_1 ++ hints5_120_2) []

private theorem p5_120 : sweep 5 (fun _ => false) 3 g5_120 [121,122,123,124,125,129,132,133,134,135,138,141,145,146] [120] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_120_0 (join_pruning (by decide) v5_120_1 v5_120_2))
  exact rfl

private def hints5_121_124_0 : List ℕ := [37379608352417074250287,111482560433154706236684,31409967124532347445807,21402057350005574246959,21438952844761714041391]

private theorem v5_121_124_0 : prune 5 [124,121] [125,132,134,145,146] hints5_121_124_0 = [] := by decide +kernel

private def g5_121_124 : Guide := .node (hints5_121_124_0) []

private theorem p5_121_124 : sweep 5 (fun _ => false) 2 g5_121_124 [125,132,134,145,146] [124,121] = true := by
  apply node_checked (good := []) v5_121_124_0
  exact rfl

private def hints5_121_125_145_0 : List ℕ := [37375716048998991257892]

private theorem v5_121_125_145_0 : prune 5 [145,125,121] [146] hints5_121_125_145_0 = [] := by decide +kernel

private def g5_121_125_145 : Guide := .node (hints5_121_125_145_0) []

private theorem p5_121_125_145 : sweep 5 (fun _ => false) 1 g5_121_125_145 [146] [145,125,121] = true := by
  apply node_checked (good := []) v5_121_125_145_0
  exact rfl

private def hints5_121_125_0 : List ℕ := [26715448359019697775739,21326941811549743293855,0,0]

private theorem v5_121_125_0 : prune 5 [125,121] [132,134,145,146] hints5_121_125_0 = [145,146] := by decide +kernel

private def g5_121_125 : Guide := .node (hints5_121_125_0) [(145,g5_121_125_145)]

private theorem p5_121_125 : sweep 5 (fun _ => false) 2 g5_121_125 [132,134,145,146] [125,121] = true := by
  apply node_checked (good := [145,146]) v5_121_125_0
  exact (check_cons p5_121_125_145 (check_cons rfl rfl))

private def hints5_121_132_145_0 : List ℕ := [31989897283423634055459]

private theorem v5_121_132_145_0 : prune 5 [145,132,121] [146] hints5_121_132_145_0 = [] := by decide +kernel

private def g5_121_132_145 : Guide := .node (hints5_121_132_145_0) []

private theorem p5_121_132_145 : sweep 5 (fun _ => false) 1 g5_121_132_145 [146] [145,132,121] = true := by
  apply node_checked (good := []) v5_121_132_145_0
  exact rfl

private def hints5_121_132_0 : List ℕ := [21217588553915861696936,0,0]

private theorem v5_121_132_0 : prune 5 [132,121] [134,145,146] hints5_121_132_0 = [145,146] := by decide +kernel

private def g5_121_132 : Guide := .node (hints5_121_132_0) [(145,g5_121_132_145)]

private theorem p5_121_132 : sweep 5 (fun _ => false) 2 g5_121_132 [134,145,146] [132,121] = true := by
  apply node_checked (good := [145,146]) v5_121_132_0
  exact (check_cons p5_121_132_145 (check_cons rfl rfl))

private def hints5_121_134_0 : List ℕ := [21400799652369470695408,16088137359141149730800]

private theorem v5_121_134_0 : prune 5 [134,121] [145,146] hints5_121_134_0 = [] := by decide +kernel

private def g5_121_134 : Guide := .node (hints5_121_134_0) []

private theorem p5_121_134 : sweep 5 (fun _ => false) 2 g5_121_134 [145,146] [134,121] = true := by
  apply node_checked (good := []) v5_121_134_0
  exact rfl

private def hints5_121_145_0 : List ℕ := [21437729169313938661668]

private theorem v5_121_145_0 : prune 5 [145,121] [146] hints5_121_145_0 = [] := by decide +kernel

private def g5_121_145 : Guide := .node (hints5_121_145_0) []

private theorem p5_121_145 : sweep 5 (fun _ => false) 2 g5_121_145 [146] [145,121] = true := by
  apply node_checked (good := []) v5_121_145_0
  exact rfl

private def hints5_121_0 : List ℕ := [53314923242170509817634,48225009148524419304397,0,0,31582064649936347702545]

private theorem v5_121_0 : prune 5 [121] [122,123,124,125,129] hints5_121_0 = [124,125] := by decide +kernel

private def hints5_121_1 : List ℕ := [0,173501925129300613583381489,0,26530250847281375914101,16013053346153598925319]

private theorem v5_121_1 : prune 5 [121] [132,133,134,135,138] hints5_121_1 = [132,134] := by decide +kernel

private def hints5_121_2 : List ℕ := [86772012216073111753649121,0,0]

private theorem v5_121_2 : prune 5 [121] [141,145,146] hints5_121_2 = [145,146] := by decide +kernel

private def g5_121 : Guide := .node (hints5_121_0 ++ hints5_121_1 ++ hints5_121_2) [(124,g5_121_124), (125,g5_121_125), (132,g5_121_132), (134,g5_121_134), (145,g5_121_145)]

private theorem p5_121 : sweep 5 (fun _ => false) 3 g5_121 [122,123,124,125,129,132,133,134,135,138,141,145,146] [121] = true := by
  apply node_checked (good := [124,125,132,134,145,146]) (join_pruning (by decide) v5_121_0 (join_pruning (by decide) v5_121_1 v5_121_2))
  exact (check_cons p5_121_124 (check_cons p5_121_125 (check_cons p5_121_132 (check_cons p5_121_134 (check_cons p5_121_145 (check_cons rfl rfl))))))

private def hints5_122_125_0 : List ℕ := [21438314794826567270966]

private theorem v5_122_125_0 : prune 5 [125,122] [146] hints5_122_125_0 = [] := by decide +kernel

private def g5_122_125 : Guide := .node (hints5_122_125_0) []

private theorem p5_122_125 : sweep 5 (fun _ => false) 2 g5_122_125 [146] [125,122] = true := by
  apply node_checked (good := []) v5_122_125_0
  exact rfl

private def hints5_122_0 : List ℕ := [42507112962041712604962,53315594598088609907106,0,10121154128679781057656,26199500194351466087262]

private theorem v5_122_0 : prune 5 [122] [123,124,125,129,132] hints5_122_0 = [125] := by decide +kernel

private def hints5_122_1 : List ℕ := [26208038626690152548043,53316213982704499770348,26828073975301817628450,53312369785717752985378,15981388460019388643106]

private theorem v5_122_1 : prune 5 [122] [133,134,135,138,141] hints5_122_1 = [] := by decide +kernel

private def hints5_122_2 : List ℕ := [21404731217367605835554,0]

private theorem v5_122_2 : prune 5 [122] [145,146] hints5_122_2 = [146] := by decide +kernel

private def g5_122 : Guide := .node (hints5_122_0 ++ hints5_122_1 ++ hints5_122_2) [(125,g5_122_125)]

private theorem p5_122 : sweep 5 (fun _ => false) 3 g5_122 [123,124,125,129,132,133,134,135,138,141,145,146] [122] = true := by
  apply node_checked (good := [125,146]) (join_pruning (by decide) v5_122_0 (join_pruning (by decide) v5_122_1 v5_122_2))
  exact (check_cons p5_122_125 (check_cons rfl rfl))

private def hints5_123_124_0 : List ℕ := [42507112962041717367055,31992468921094401262860,42507112962149494204097,21403411982065829107637]

private theorem v5_123_124_0 : prune 5 [124,123] [125,132,134,145] hints5_123_124_0 = [] := by decide +kernel

private def g5_123_124 : Guide := .node (hints5_123_124_0) []

private theorem p5_123_124 : sweep 5 (fun _ => false) 2 g5_123_124 [125,132,134,145] [124,123] = true := by
  apply node_checked (good := []) v5_123_124_0
  exact rfl

private def hints5_123_125_0 : List ℕ := [26719339384985100436603,21330301982207972206273,87689629751335654743779578]

private theorem v5_123_125_0 : prune 5 [125,123] [132,134,145] hints5_123_125_0 = [] := by decide +kernel

private def g5_123_125 : Guide := .node (hints5_123_125_0) []

private theorem p5_123_125 : sweep 5 (fun _ => false) 2 g5_123_125 [132,134,145] [125,123] = true := by
  apply node_checked (good := []) v5_123_125_0
  exact rfl

private def hints5_123_132_0 : List ℕ := [21330300545919830263489,87673690422470760226007290]

private theorem v5_123_132_0 : prune 5 [132,123] [134,145] hints5_123_132_0 = [] := by decide +kernel

private def g5_123_132 : Guide := .node (hints5_123_132_0) []

private theorem p5_123_132 : sweep 5 (fun _ => false) 2 g5_123_132 [134,145] [132,123] = true := by
  apply node_checked (good := []) v5_123_132_0
  exact rfl

private def hints5_123_134_0 : List ℕ := [21403411982065842259660]

private theorem v5_123_134_0 : prune 5 [134,123] [145] hints5_123_134_0 = [] := by decide +kernel

private def g5_123_134 : Guide := .node (hints5_123_134_0) []

private theorem p5_123_134 : sweep 5 (fun _ => false) 2 g5_123_134 [145] [134,123] = true := by
  apply node_checked (good := []) v5_123_134_0
  exact rfl

private def hints5_123_0 : List ℕ := [0,0,48229576284570692765946,0,21071997142954427229018]

private theorem v5_123_0 : prune 5 [123] [124,125,129,132,133] hints5_123_0 = [124,125,132] := by decide +kernel

private def hints5_123_1 : List ℕ := [0,42505141179987736126155,130606495631342139558914313,10593619954872053389109,0]

private theorem v5_123_1 : prune 5 [123] [134,135,138,141,145] hints5_123_1 = [134,145] := by decide +kernel

private def hints5_123_2 : List ℕ := [21442305068447800711695]

private theorem v5_123_2 : prune 5 [123] [146] hints5_123_2 = [] := by decide +kernel

private def g5_123 : Guide := .node (hints5_123_0 ++ hints5_123_1 ++ hints5_123_2) [(124,g5_123_124), (125,g5_123_125), (132,g5_123_132), (134,g5_123_134)]

private theorem p5_123 : sweep 5 (fun _ => false) 3 g5_123 [124,125,129,132,133,134,135,138,141,145,146] [123] = true := by
  apply node_checked (good := [124,125,132,134,145]) (join_pruning (by decide) v5_123_0 (join_pruning (by decide) v5_123_1 v5_123_2))
  exact (check_cons p5_123_124 (check_cons p5_123_125 (check_cons p5_123_132 (check_cons p5_123_134 (check_cons rfl rfl)))))

private def hints5_124_125_0 : List ℕ := [0,128467688194661374402832,16090123528900802158864]

private theorem v5_124_125_0 : prune 5 [125,124] [135,145,146] hints5_124_125_0 = [135] := by decide +kernel

private def g5_124_125 : Guide := .node (hints5_124_125_0) []

private theorem p5_124_125 : sweep 5 (fun _ => false) 2 g5_124_125 [135,145,146] [125,124] = true := by
  apply node_checked (good := [135]) v5_124_125_0
  exact (check_cons rfl rfl)

private def hints5_124_135_0 : List ℕ := [718223757528877914785865704294,26533606273203165374157]

private theorem v5_124_135_0 : prune 5 [135,124] [145,146] hints5_124_135_0 = [] := by decide +kernel

private def g5_124_135 : Guide := .node (hints5_124_135_0) []

private theorem p5_124_135 : sweep 5 (fun _ => false) 2 g5_124_135 [145,146] [135,124] = true := by
  apply node_checked (good := []) v5_124_135_0
  exact rfl

private def hints5_124_145_0 : List ℕ := [21442304908859329126692]

private theorem v5_124_145_0 : prune 5 [145,124] [146] hints5_124_145_0 = [] := by decide +kernel

private def g5_124_145 : Guide := .node (hints5_124_145_0) []

private theorem p5_124_145 : sweep 5 (fun _ => false) 2 g5_124_145 [146] [145,124] = true := by
  apply node_checked (good := []) v5_124_145_0
  exact rfl

private def hints5_124_0 : List ℕ := [0,80174108341009357633461,128467030900353351124236,42883895269362607907384,1052417963885903386574854069]

private theorem v5_124_0 : prune 5 [124] [125,129,132,133,134] hints5_124_0 = [125] := by decide +kernel

private def hints5_124_1 : List ℕ := [0,128465080447788870858677,87058635185630381798242229,0,0]

private theorem v5_124_1 : prune 5 [124] [135,138,141,145,146] hints5_124_1 = [135,145,146] := by decide +kernel

private def g5_124 : Guide := .node (hints5_124_0 ++ hints5_124_1) [(125,g5_124_125), (135,g5_124_135), (145,g5_124_145)]

private theorem p5_124 : sweep 5 (fun _ => false) 3 g5_124 [125,129,132,133,134,135,138,141,145,146] [124] = true := by
  apply node_checked (good := [125,135,145,146]) (join_pruning (by decide) v5_124_0 v5_124_1)
  exact (check_cons p5_124_125 (check_cons p5_124_135 (check_cons p5_124_145 (check_cons rfl rfl))))

private def hints5_125_129_0 : List ℕ := [32174383465327381226619,64012788508059743085261,69261414758390043026847,219786279160038938746888613,16021560334207441494437]

private theorem v5_125_129_0 : prune 5 [129,125] [132,133,134,135,138] hints5_125_129_0 = [] := by decide +kernel

private def hints5_125_129_1 : List ℕ := [101717297835230083064229,175358262499465254065824165,37380918116117795731983]

private theorem v5_125_129_1 : prune 5 [129,125] [141,145,146] hints5_125_129_1 = [] := by decide +kernel

private def g5_125_129 : Guide := .node (hints5_125_129_0 ++ hints5_125_129_1) []

private theorem p5_125_129 : sweep 5 (fun _ => false) 2 g5_125_129 [132,133,134,135,138,141,145,146] [129,125] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_125_129_0 v5_125_129_1)
  exact rfl

private def hints5_125_132_138_0 : List ℕ := [1074707274915319073015592830075]

private theorem v5_125_132_138_0 : prune 5 [138,132,125] [145] hints5_125_132_138_0 = [] := by decide +kernel

private def g5_125_132_138 : Guide := .node (hints5_125_132_138_0) []

private theorem p5_125_132_138 : sweep 5 (fun _ => false) 1 g5_125_132_138 [145] [138,132,125] = true := by
  apply node_checked (good := []) v5_125_132_138_0
  exact rfl

private def hints5_125_132_0 : List ℕ := [21288773811488791118971,26719340821507166135711,32174377917503297561723,0,37374396176842571031675]

private theorem v5_125_132_0 : prune 5 [132,125] [133,134,135,138,141] hints5_125_132_0 = [138] := by decide +kernel

private def hints5_125_132_1 : List ℕ := [0,26715447715684986872969]

private theorem v5_125_132_1 : prune 5 [132,125] [145,146] hints5_125_132_1 = [145] := by decide +kernel

private def g5_125_132 : Guide := .node (hints5_125_132_0 ++ hints5_125_132_1) [(138,g5_125_132_138)]

private theorem p5_125_132 : sweep 5 (fun _ => false) 2 g5_125_132 [133,134,135,138,141,145,146] [132,125] = true := by
  apply node_checked (good := [138,145]) (join_pruning (by decide) v5_125_132_0 v5_125_132_1)
  exact (check_cons p5_125_132_138 (check_cons rfl rfl))

private def hints5_125_133_0 : List ℕ := [21079843296413135349151,21288773811508391715243,10517217345112280179556,37375688709808580974389,351230326287406646424806391]

private theorem v5_125_133_0 : prune 5 [133,125] [134,135,138,141,145] hints5_125_133_0 = [] := by decide +kernel

private def hints5_125_133_1 : List ℕ := [16090123294275438066191]

private theorem v5_125_133_1 : prune 5 [133,125] [146] hints5_125_133_1 = [] := by decide +kernel

private def g5_125_133 : Guide := .node (hints5_125_133_0 ++ hints5_125_133_1) []

private theorem p5_125_133 : sweep 5 (fun _ => false) 2 g5_125_133 [134,135,138,141,145,146] [133,125] = true := by
  apply node_checked (good := []) (join_pruning (by decide) v5_125_133_0 v5_125_133_1)
  exact rfl

private def hints5_125_134_0 : List ℕ := [144054988935194518955423,144062185448274539431327,15980746763043145721247,10707565616660042163615,0]

private theorem v5_125_134_0 : prune 5 [134,125] [135,138,141,145,146] hints5_125_134_0 = [146] := by decide +kernel

private def g5_125_134 : Guide := .node (hints5_125_134_0) []

private theorem p5_125_134 : sweep 5 (fun _ => false) 2 g5_125_134 [135,138,141,145,146] [134,125] = true := by
  apply node_checked (good := [146]) v5_125_134_0
  exact (check_cons rfl rfl)

private def hints5_125_135_0 : List ℕ := [26533572479162950361371,10663450265798233039279,37375715731542677177915,0]

private theorem v5_125_135_0 : prune 5 [135,125] [138,141,145,146] hints5_125_135_0 = [146] := by decide +kernel

private def g5_125_135 : Guide := .node (hints5_125_135_0) []

private theorem p5_125_135 : sweep 5 (fun _ => false) 2 g5_125_135 [138,141,145,146] [135,125] = true := by
  apply node_checked (good := [146]) v5_125_135_0
  exact (check_cons rfl rfl)

private def hints5_125_138_0 : List ℕ := [10094110262556283683102,0,16090123856214157818375]

private theorem v5_125_138_0 : prune 5 [138,125] [141,145,146] hints5_125_138_0 = [145] := by decide +kernel

private def g5_125_138 : Guide := .node (hints5_125_138_0) []

private theorem p5_125_138 : sweep 5 (fun _ => false) 2 g5_125_138 [141,145,146] [138,125] = true := by
  apply node_checked (good := [145]) v5_125_138_0
  exact (check_cons rfl rfl)

private def hints5_125_141_0 : List ℕ := [86772383848455181879910837,16087511041327350539111]

private theorem v5_125_141_0 : prune 5 [141,125] [145,146] hints5_125_141_0 = [] := by decide +kernel

private def g5_125_141 : Guide := .node (hints5_125_141_0) []

private theorem p5_125_141 : sweep 5 (fun _ => false) 2 g5_125_141 [145,146] [141,125] = true := by
  apply node_checked (good := []) v5_125_141_0
  exact rfl

private def hints5_125_145_0 : List ℕ := [0]

private theorem v5_125_145_0 : prune 5 [145,125] [146] hints5_125_145_0 = [146] := by decide +kernel

private def g5_125_145 : Guide := .node (hints5_125_145_0) []

private theorem p5_125_145 : sweep 5 (fun _ => false) 2 g5_125_145 [146] [145,125] = true := by
  apply node_checked (good := [146]) v5_125_145_0
  exact (check_cons rfl rfl)

private def hints5_125_0 : List ℕ := [0,0,0,0,0]

private theorem v5_125_0 : prune 5 [125] [129,132,133,134,135] hints5_125_0 = [129,132,133,134,135] := by decide +kernel

private def hints5_125_1 : List ℕ := [0,0,0,0]

private theorem v5_125_1 : prune 5 [125] [138,141,145,146] hints5_125_1 = [138,141,145,146] := by decide +kernel

private def g5_125 : Guide := .node (hints5_125_0 ++ hints5_125_1) [(129,g5_125_129), (132,g5_125_132), (133,g5_125_133), (134,g5_125_134), (135,g5_125_135), (138,g5_125_138), (141,g5_125_141), (145,g5_125_145)]

private theorem p5_125 : sweep 5 (fun _ => false) 3 g5_125 [129,132,133,134,135,138,141,145,146] [125] = true := by
  apply node_checked (good := [129,132,133,134,135,138,141,145,146]) (join_pruning (by decide) v5_125_0 v5_125_1)
  exact (check_cons p5_125_129 (check_cons p5_125_132 (check_cons p5_125_133 (check_cons p5_125_134 (check_cons p5_125_135 (check_cons p5_125_138 (check_cons p5_125_141 (check_cons p5_125_145 (check_cons rfl rfl)))))))))

private def hints5_129_135_0 : List ℕ := [11768093439412201992130971660002150,26681806553366255794703]

private theorem v5_129_135_0 : prune 5 [135,129] [145,146] hints5_129_135_0 = [] := by decide +kernel

private def g5_129_135 : Guide := .node (hints5_129_135_0) []

private theorem p5_129_135 : sweep 5 (fun _ => false) 2 g5_129_135 [145,146] [135,129] = true := by
  apply node_checked (good := []) v5_129_135_0
  exact rfl

private def hints5_129_145_0 : List ℕ := [21406037021673526518051]

private theorem v5_129_145_0 : prune 5 [145,129] [146] hints5_129_145_0 = [] := by decide +kernel

private def g5_129_145 : Guide := .node (hints5_129_145_0) []

private theorem p5_129_145 : sweep 5 (fun _ => false) 2 g5_129_145 [146] [145,129] = true := by
  apply node_checked (good := []) v5_129_145_0
  exact rfl

private def hints5_129_0 : List ℕ := [32180908940384481468693,174451560924490344693014951,80177363640512135299941,0,80177363645844260549000]

private theorem v5_129_0 : prune 5 [129] [132,133,134,135,138] hints5_129_0 = [135] := by decide +kernel

private def hints5_129_1 : List ℕ := [101717297834917884319541,0,0]

private theorem v5_129_1 : prune 5 [129] [141,145,146] hints5_129_1 = [145,146] := by decide +kernel

private def g5_129 : Guide := .node (hints5_129_0 ++ hints5_129_1) [(135,g5_129_135), (145,g5_129_145)]

private theorem p5_129 : sweep 5 (fun _ => false) 3 g5_129 [132,133,134,135,138,141,145,146] [129] = true := by
  apply node_checked (good := [135,145,146]) (join_pruning (by decide) v5_129_0 v5_129_1)
  exact (check_cons p5_129_135 (check_cons p5_129_145 (check_cons rfl rfl)))

private def hints5_132_133_0 : List ℕ := [48048983132176498622743,26825470900078386946326,10499249977979508130070,10702355822212949139734,131794353360106721346969878]

private theorem v5_132_133_0 : prune 5 [133,132] [134,135,138,145,146] hints5_132_133_0 = [] := by decide +kernel

private def g5_132_133 : Guide := .node (hints5_132_133_0) []

private theorem p5_132_133 : sweep 5 (fun _ => false) 2 g5_132_133 [134,135,138,145,146] [133,132] = true := by
  apply node_checked (good := []) v5_132_133_0
  exact rfl

private def hints5_132_134_0 : List ℕ := [48038561802658357920168,16014352061660596388268,0,96552771266774678851693762159926657448]

private theorem v5_132_134_0 : prune 5 [134,132] [135,138,145,146] hints5_132_134_0 = [145] := by decide +kernel

private def g5_132_134 : Guide := .node (hints5_132_134_0) []

private theorem p5_132_134 : sweep 5 (fun _ => false) 2 g5_132_134 [135,138,145,146] [134,132] = true := by
  apply node_checked (good := [145]) v5_132_134_0
  exact (check_cons rfl rfl)

private def hints5_132_135_145_0 : List ℕ := [32174360630539501986662]

private theorem v5_132_135_145_0 : prune 5 [145,135,132] [146] hints5_132_135_145_0 = [] := by decide +kernel

private def g5_132_135_145 : Guide := .node (hints5_132_135_145_0) []

private theorem p5_132_135_145 : sweep 5 (fun _ => false) 1 g5_132_135_145 [146] [145,135,132] = true := by
  apply node_checked (good := []) v5_132_135_145_0
  exact rfl

private def hints5_132_135_0 : List ℕ := [26533572479162951581979,0,0]

private theorem v5_132_135_0 : prune 5 [135,132] [138,145,146] hints5_132_135_0 = [145,146] := by decide +kernel

private def g5_132_135 : Guide := .node (hints5_132_135_0) [(145,g5_132_135_145)]

private theorem p5_132_135 : sweep 5 (fun _ => false) 2 g5_132_135 [138,145,146] [135,132] = true := by
  apply node_checked (good := [145,146]) v5_132_135_0
  exact (check_cons p5_132_135_145 (check_cons rfl rfl))

private def hints5_132_138_0 : List ℕ := [0,130574504442397719456179190]

private theorem v5_132_138_0 : prune 5 [138,132] [145,146] hints5_132_138_0 = [145] := by decide +kernel

private def g5_132_138 : Guide := .node (hints5_132_138_0) []

private theorem p5_132_138 : sweep 5 (fun _ => false) 2 g5_132_138 [145,146] [138,132] = true := by
  apply node_checked (good := [145]) v5_132_138_0
  exact (check_cons rfl rfl)

private def hints5_132_145_0 : List ℕ := [0]

private theorem v5_132_145_0 : prune 5 [145,132] [146] hints5_132_145_0 = [146] := by decide +kernel

private def g5_132_145 : Guide := .node (hints5_132_145_0) []

private theorem p5_132_145 : sweep 5 (fun _ => false) 2 g5_132_145 [146] [145,132] = true := by
  apply node_checked (good := [146]) v5_132_145_0
  exact (check_cons rfl rfl)

private def hints5_132_0 : List ℕ := [0,0,0,0,715660240916820374160820131637]

private theorem v5_132_0 : prune 5 [132] [133,134,135,138,141] hints5_132_0 = [133,134,135,138] := by decide +kernel

private def hints5_132_1 : List ℕ := [0,0]

private theorem v5_132_1 : prune 5 [132] [145,146] hints5_132_1 = [145,146] := by decide +kernel

private def g5_132 : Guide := .node (hints5_132_0 ++ hints5_132_1) [(133,g5_132_133), (134,g5_132_134), (135,g5_132_135), (138,g5_132_138), (145,g5_132_145)]

private theorem p5_132 : sweep 5 (fun _ => false) 3 g5_132 [133,134,135,138,141,145,146] [132] = true := by
  apply node_checked (good := [133,134,135,138,145,146]) (join_pruning (by decide) v5_132_0 v5_132_1)
  exact (check_cons p5_132_133 (check_cons p5_132_134 (check_cons p5_132_135 (check_cons p5_132_138 (check_cons p5_132_145 (check_cons rfl rfl))))))

private def hints5_133_0 : List ℕ := [48037897941040671232677,2877146158683329659282992243115,10517217345112280179556,42872183600053800654645,351203652295476062413169655]

private theorem v5_133_0 : prune 5 [133] [134,135,138,141,145] hints5_133_0 = [] := by decide +kernel

private def hints5_133_1 : List ℕ := [0]

private theorem v5_133_1 : prune 5 [133] [146] hints5_133_1 = [146] := by decide +kernel

private def g5_133 : Guide := .node (hints5_133_0 ++ hints5_133_1) []

private theorem p5_133 : sweep 5 (fun _ => false) 3 g5_133 [134,135,138,141,145,146] [133] = true := by
  apply node_checked (good := [146]) (join_pruning (by decide) v5_133_0 v5_133_1)
  exact (check_cons rfl rfl)

private def hints5_134_135_0 : List ℕ := [14746025228849276056323190300254490,48038561802658362736922,48038561802658363932954]

private theorem v5_134_135_0 : prune 5 [135,134] [141,145,146] hints5_134_135_0 = [] := by decide +kernel

private def g5_134_135 : Guide := .node (hints5_134_135_0) []

private theorem p5_134_135 : sweep 5 (fun _ => false) 2 g5_134_135 [141,145,146] [135,134] = true := by
  apply node_checked (good := []) v5_134_135_0
  exact rfl

private def hints5_134_141_0 : List ℕ := [10591007954772695622069,15980746763092138853223]

private theorem v5_134_141_0 : prune 5 [141,134] [145,146] hints5_134_141_0 = [] := by decide +kernel

private def g5_134_141 : Guide := .node (hints5_134_141_0) []

private theorem p5_134_141 : sweep 5 (fun _ => false) 2 g5_134_141 [145,146] [141,134] = true := by
  apply node_checked (good := []) v5_134_141_0
  exact rfl

private def hints5_134_145_0 : List ℕ := [3223769666495306156422562341880]

private theorem v5_134_145_0 : prune 5 [145,134] [146] hints5_134_145_0 = [] := by decide +kernel

private def g5_134_145 : Guide := .node (hints5_134_145_0) []

private theorem p5_134_145 : sweep 5 (fun _ => false) 2 g5_134_145 [146] [145,134] = true := by
  apply node_checked (good := []) v5_134_145_0
  exact rfl

private def hints5_134_0 : List ℕ := [0,393526474945498136792384206,0,0,0]

private theorem v5_134_0 : prune 5 [134] [135,138,141,145,146] hints5_134_0 = [135,141,145,146] := by decide +kernel

private def g5_134 : Guide := .node (hints5_134_0) [(135,g5_134_135), (141,g5_134_141), (145,g5_134_145)]

private theorem p5_134 : sweep 5 (fun _ => false) 3 g5_134 [135,138,141,145,146] [134] = true := by
  apply node_checked (good := [135,141,145,146]) v5_134_0
  exact (check_cons p5_134_135 (check_cons p5_134_141 (check_cons p5_134_145 (check_cons rfl rfl))))

private def hints5_135_141_0 : List ℕ := [53517745811650750759343,87360978644975997680081423]

private theorem v5_135_141_0 : prune 5 [141,135] [145,146] hints5_135_141_0 = [] := by decide +kernel

private def g5_135_141 : Guide := .node (hints5_135_141_0) []

private theorem p5_135_141 : sweep 5 (fun _ => false) 2 g5_135_141 [145,146] [141,135] = true := by
  apply node_checked (good := []) v5_135_141_0
  exact rfl

private def hints5_135_145_0 : List ℕ := [0]

private theorem v5_135_145_0 : prune 5 [145,135] [146] hints5_135_145_0 = [146] := by decide +kernel

private def g5_135_145 : Guide := .node (hints5_135_145_0) []

private theorem p5_135_145 : sweep 5 (fun _ => false) 2 g5_135_145 [146] [145,135] = true := by
  apply node_checked (good := [146]) v5_135_145_0
  exact (check_cons rfl rfl)

private def hints5_135_0 : List ℕ := [16015012817464163623195,0,0,0]

private theorem v5_135_0 : prune 5 [135] [138,141,145,146] hints5_135_0 = [141,145,146] := by decide +kernel

private def g5_135 : Guide := .node (hints5_135_0) [(141,g5_135_141), (145,g5_135_145)]

private theorem p5_135 : sweep 5 (fun _ => false) 3 g5_135 [138,141,145,146] [135] = true := by
  apply node_checked (good := [141,145,146]) v5_135_0
  exact (check_cons p5_135_141 (check_cons p5_135_145 (check_cons rfl rfl)))

private def hints5_138_145_0 : List ℕ := [10521832740479698002211]

private theorem v5_138_145_0 : prune 5 [145,138] [146] hints5_138_145_0 = [] := by decide +kernel

private def g5_138_145 : Guide := .node (hints5_138_145_0) []

private theorem p5_138_145 : sweep 5 (fun _ => false) 2 g5_138_145 [146] [145,138] = true := by
  apply node_checked (good := []) v5_138_145_0
  exact rfl

private def hints5_138_0 : List ℕ := [31971948733975811899678,0,0]

private theorem v5_138_0 : prune 5 [138] [141,145,146] hints5_138_0 = [145,146] := by decide +kernel

private def g5_138 : Guide := .node (hints5_138_0) [(145,g5_138_145)]

private theorem p5_138 : sweep 5 (fun _ => false) 3 g5_138 [141,145,146] [138] = true := by
  apply node_checked (good := [145,146]) v5_138_0
  exact (check_cons p5_138_145 (check_cons rfl rfl))

private def hints5_141_145_0 : List ℕ := [86922194923637502002881383]

private theorem v5_141_145_0 : prune 5 [145,141] [146] hints5_141_145_0 = [] := by decide +kernel

private def g5_141_145 : Guide := .node (hints5_141_145_0) []

private theorem p5_141_145 : sweep 5 (fun _ => false) 2 g5_141_145 [146] [145,141] = true := by
  apply node_checked (good := []) v5_141_145_0
  exact rfl

private def hints5_141_0 : List ℕ := [0,0]

private theorem v5_141_0 : prune 5 [141] [145,146] hints5_141_0 = [145,146] := by decide +kernel

private def g5_141 : Guide := .node (hints5_141_0) [(145,g5_141_145)]

private theorem p5_141 : sweep 5 (fun _ => false) 3 g5_141 [145,146] [141] = true := by
  apply node_checked (good := [145,146]) v5_141_0
  exact (check_cons p5_141_145 (check_cons rfl rfl))

private def hints5_145_0 : List ℕ := [0]

private theorem v5_145_0 : prune 5 [145] [146] hints5_145_0 = [146] := by decide +kernel

private def g5_145 : Guide := .node (hints5_145_0) []

private theorem p5_145 : sweep 5 (fun _ => false) 3 g5_145 [146] [145] = true := by
  apply node_checked (good := [146]) v5_145_0
  exact (check_cons rfl rfl)

private def guide5 : ℕ → Guide
  | 4 => g5_4
  | 5 => g5_5
  | 9 => g5_9
  | 12 => g5_12
  | 13 => g5_13
  | 15 => g5_15
  | 16 => g5_16
  | 18 => g5_18
  | 19 => g5_19
  | 20 => g5_20
  | 24 => g5_24
  | 29 => g5_29
  | 30 => g5_30
  | 31 => g5_31
  | 38 => g5_38
  | 39 => g5_39
  | 40 => g5_40
  | 41 => g5_41
  | 44 => g5_44
  | 46 => g5_46
  | 50 => g5_50
  | 52 => g5_52
  | 54 => g5_54
  | 57 => g5_57
  | 58 => g5_58
  | 62 => g5_62
  | 63 => g5_63
  | 65 => g5_65
  | 70 => g5_70
  | 71 => g5_71
  | 72 => g5_72
  | 74 => g5_74
  | 77 => g5_77
  | 79 => g5_79
  | 80 => g5_80
  | 86 => g5_86
  | 89 => g5_89
  | 91 => g5_91
  | 92 => g5_92
  | 97 => g5_97
  | 99 => g5_99
  | 100 => g5_100
  | 102 => g5_102
  | 103 => g5_103
  | 105 => g5_105
  | 109 => g5_109
  | 110 => g5_110
  | 117 => g5_117
  | 119 => g5_119
  | 120 => g5_120
  | 121 => g5_121
  | 122 => g5_122
  | 123 => g5_123
  | 124 => g5_124
  | 125 => g5_125
  | 129 => g5_129
  | 132 => g5_132
  | 133 => g5_133
  | 134 => g5_134
  | 135 => g5_135
  | 138 => g5_138
  | 141 => g5_141
  | 145 => g5_145
  | 146 => .node [] []
  | _ => .node [] []

private def test5 (x : ℕ) : Bool := sweep 5 (fun _ => false) 3 (guide5 x) (start5.filter (x < ·)) [x]

private theorem verified5 : start5.all test5 = true :=
  (check_cons p5_4 (check_cons p5_5 (check_cons p5_9 (check_cons p5_12 (check_cons p5_13 (check_cons p5_15 (check_cons p5_16 (check_cons p5_18 (check_cons p5_19 (check_cons p5_20 (check_cons p5_24 (check_cons p5_29 (check_cons p5_30 (check_cons p5_31 (check_cons p5_38 (check_cons p5_39 (check_cons p5_40 (check_cons p5_41 (check_cons p5_44 (check_cons p5_46 (check_cons p5_50 (check_cons p5_52 (check_cons p5_54 (check_cons p5_57 (check_cons p5_58 (check_cons p5_62 (check_cons p5_63 (check_cons p5_65 (check_cons p5_70 (check_cons p5_71 (check_cons p5_72 (check_cons p5_74 (check_cons p5_77 (check_cons p5_79 (check_cons p5_80 (check_cons p5_86 (check_cons p5_89 (check_cons p5_91 (check_cons p5_92 (check_cons p5_97 (check_cons p5_99 (check_cons p5_100 (check_cons p5_102 (check_cons p5_103 (check_cons p5_105 (check_cons p5_109 (check_cons p5_110 (check_cons p5_117 (check_cons p5_119 (check_cons p5_120 (check_cons p5_121 (check_cons p5_122 (check_cons p5_123 (check_cons p5_124 (check_cons p5_125 (check_cons p5_129 (check_cons p5_132 (check_cons p5_133 (check_cons p5_134 (check_cons p5_135 (check_cons p5_138 (check_cons p5_141 (check_cons p5_145 (check_cons rfl rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


/-! ## Sharp bounds and simultaneous insertion theorems -/


private def initial (r : ℕ) : List ℕ := outside.filter fun x => cost x ≤ r
private theorem initial4 : initial 4 = start4 := by decide +kernel
private theorem initial5 : initial 5 = start5 := by decide +kernel

private theorem initial_mem {r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ r)
    {i : ℕ} (hi : i ∈ T \ seed) : i ∈ initial r := by
  obtain ⟨hiT, hiM⟩ := Finset.mem_sdiff.mp hi
  have bound := (exact_insertion_cost (hT hiT) hiM).1 T hf hiT
  exact List.mem_filter.mpr ⟨outside_of_mem hT hi, by simpa using bound.trans hd⟩

private theorem from_root {r n : ℕ} {accept : List ℕ → Bool}
    {guides : ℕ → Guide} {options : List ℕ} {T : Finset ℕ}
    (cert : options.all (fun x => sweep r accept n (guides x) (options.filter (x < ·)) [x]) = true)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ r)
    (ys : List ℕ) (hlen : ys.length = n+1) (hs : ys.Pairwise (· < ·))
    (ho : ∀ x ∈ ys, x ∈ options) (ht : ∀ x ∈ ys, x ∈ T) : accept ys.reverse = true := by
  cases ys with
  | nil => simp at hlen
  | cons x xs =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    have hl : xs.length = n := by simpa using hlen
    have hh := List.all_eq_true.mp cert x (ho x (by simp))
    have ha := sweep_sound (accept := accept) hf hd xs (options.filter (x < ·)) [x]
      (guides x) htail (fun y hy => List.mem_filter.mpr
        ⟨ho y (by simp [hy]), by simpa using hfirst y hy⟩)
      (fun y hy => ht y (by simp [hy])) (by simpa using ht x (by simp)) (by simpa [hl] using hh)
    simpa using ha

private theorem via_budget {r n : ℕ} {guides : ℕ → Guide} {options : List ℕ}
    (init : initial r = options)
    (cert : options.all (fun x => sweep r (fun _ => false) n (guides x)
      (options.filter (x < ·)) [x]) = true)
    {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ r) :
    (T \ seed).card ≤ n := by
  by_contra! h
  let ys := (T \ seed).sort.take (n+1)
  have hlen : ys.length = n+1 := by
    simp [ys, Nat.min_eq_left (by omega : n+1 ≤ (T \ seed).card)]
  have hmem (x) (hx : x ∈ ys) : x ∈ T \ seed := by
    have hx' : x ∈ (T \ seed).sort := List.mem_of_mem_take hx
    simpa using hx'
  have bad := from_root (r := r) (n := n) (accept := fun _ => false) (guides := guides)
    cert hf hd ys hlen (T \ seed).sortedLT_sort.pairwise.take
    (fun x hx => init ▸ initial_mem hT hf hd (hmem x hx))
    (fun x hx => (Finset.mem_sdiff.mp (hmem x hx)).1)
  contradiction

private theorem upper1 {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ 1) :
    (T \ seed).card ≤ 0 :=
  via_budget (r := 1) (guides := guide1)
    (by decide +kernel : initial 1 = start1) verified1 hT hf hd

private theorem upper2 {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ 2) :
    (T \ seed).card ≤ 1 :=
  via_budget (r := 2) (guides := guide2)
    (by decide +kernel : initial 2 = start2) verified2 hT hf hd

private theorem upper3 {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ 3) :
    (T \ seed).card ≤ 2 :=
  via_budget (r := 3) (guides := guide3)
    (by decide +kernel : initial 3 = start3) verified3 hT hf hd


/-- Exactly two triples can be inserted simultaneously with at most four
deletions. Other insertions are allowed in the lower-bound direction. -/
theorem attainable_triples_iff {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    (∃ T : Finset ℕ, T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
      (seed \ T).card ≤ 4 ∧ a ∈ T \ seed ∧ b ∈ T \ seed ∧ c ∈ T \ seed) ↔
    (a = 99 ∧ b = 117 ∧ c = 125) ∨ (a = 99 ∧ b = 125 ∧ c = 145) := by
  constructor
  · rintro ⟨T,hT,hf,hd,ha,hb,hc⟩
    have hmem : ∀ x ∈ [a,b,c], x ∈ T \ seed := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have h := from_root (r := 4) (n := 2) (accept := tripleOK) (guides := guide4)
      verified4 hf hd [a,b,c] rfl (by simp [hab,hbc,hab.trans hbc])
      (fun x hx => initial4 ▸ initial_mem hT hf hd (hmem x hx))
      (fun x hx => (Finset.mem_sdiff.mp (hmem x hx)).1)
    simp [tripleOK] at h
    tauto
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨members 219614709781417123621335463259558711019048398,
        Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩
    · exact ⟨members 258640928642100484449978246507733736768015822,
        Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩

theorem five_deletions_upper {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 147)
    (hf : (T : Set ℕ).IsAPOfLengthFree 4) (hd : (seed \ T).card ≤ 5) :
    (T \ seed).card ≤ 3 :=
  via_budget (r := 5) (guides := guide5) initial5 verified5 hT hf hd

theorem five_deletions_sharp :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
      (seed \ T).card ≤ 5 ∧ (T \ seed).card = 3 :=
  ⟨members 219614709781417123621335463259558711019048398,
   Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩

theorem ten_deletions_witness :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
      (seed \ T).card = 10 ∧ (T \ seed).card = 8 :=
  ⟨members 258813688570863614137893581965531262273850808,
   Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩

theorem insertion_histogram :
    ([2,3,4,5,6,7,8].map (fun c => (outside.filter (fun x => cost x == c)).length)) =
      [6,17,18,23,19,2,2] ∧ (outside.filter (fun x => cost x == 8)) = [95,96] := by
  decide +kernel

/-- The maximum number of points outside the seed attainable with at most
`r` deletions from the seed. The upper bound quantifies over every competitor. -/
def ExchangeMaximum (r k : ℕ) : Prop :=
  (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 147 → (T : Set ℕ).IsAPOfLengthFree 4 →
    (seed \ T).card ≤ r → (T \ seed).card ≤ k) ∧
  ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 147 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
    (seed \ T).card ≤ r ∧ (T \ seed).card = k

theorem exact_profile_through_five :
    ExchangeMaximum 0 0 ∧ ExchangeMaximum 1 0 ∧ ExchangeMaximum 2 1 ∧
    ExchangeMaximum 3 2 ∧ ExchangeMaximum 4 3 ∧ ExchangeMaximum 5 3 := by
  refine ⟨⟨fun _ hT hf hd => upper1 hT hf (by omega), ?_⟩,
    ⟨fun _ => upper1, ?_⟩, ⟨fun _ => upper2, ?_⟩, ⟨fun _ => upper3, ?_⟩,
    ⟨fun _ hT hf hd => five_deletions_upper hT hf (by omega), ?_⟩,
    ⟨fun _ => five_deletions_upper, five_deletions_sharp⟩⟩
  · exact ⟨seed, Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by simp⟩
  · exact ⟨seed, Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by simp⟩
  · exact ⟨members 219788976763960750840486293008625178644712846,
      Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨members 219788976763960750840486293008625178644712860,
      Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩
  · exact ⟨members 219614709781417123621335463259558711019048398,
      Finset.filter_subset _ _, safe_sound _ (by decide +kernel), by decide +kernel⟩


#print axioms exact_profile_through_five
#print axioms seed_lower_bound
#print axioms exact_insertion_cost
#print axioms attainable_triples_iff
#print axioms five_deletions_upper
#print axioms five_deletions_sharp
#print axioms ten_deletions_witness
#print axioms insertion_histogram

end Erdos142Local

