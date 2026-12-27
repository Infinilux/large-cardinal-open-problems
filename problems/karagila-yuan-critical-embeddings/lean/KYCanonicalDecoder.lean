import KYGroundCodeDischarge
import Mathlib.SetTheory.ZFC.Rank

/-! A genuine partial decoder for actual ZF set codes. Every element of a
successful root code is a condition/subcode pair, and the subcode must
itself decode. Well-founded recursion uses strict ambient rank descent.
The predicate of being a ground object is independent of decoded syntax. -/

namespace KYGroundModel.CanonicalDecoder

open KYForcingNames
open GroundDischarge
open scoped Classical
universe u
variable {P : Type u}

/-- The child code in a labelled Kuratowski pair has strictly smaller rank
than the whole name code containing that pair. -/
theorem child_rank_lt {c b a : ZFSet.{u}} (h : ZFSet.pair c b ∈ a) :
    b.rank < a.rank := by
  have hb : b ∈ ({c,b} : ZFSet.{u}) := ZFSet.mem_pair.mpr (.inr rfl)
  have hc : ({c,b} : ZFSet.{u}) ∈ ZFSet.pair c b := ZFSet.mem_pair.mpr (.inr rfl)
  exact (ZFSet.rank_lt_of_mem hb).trans
    ((ZFSet.rank_lt_of_mem hc).trans (ZFSet.rank_lt_of_mem h))

private abbrev Lower : ZFSet.{u} → ZFSet.{u} → Prop := fun b a ↦ b.rank < a.rank

private theorem lower_wf : WellFounded (Lower : ZFSet.{u} → ZFSet.{u} → Prop) :=
  InvImage.wf ZFSet.rank wellFounded_lt

private abbrev Partial (a : ZFSet.{u}) := ∀ b, Lower b a → Option (Name P)

/-- The immediate pairs whose child codes decode using the partial
recursive solution on lower-rank arguments. -/
private def rootPairs (enc : P → ZFSet.{u}) (a : ZFSet.{u}) (rec : Partial (P := P) a) :
    Set (P × Name P) :=
  {z | ∃ b : ZFSet.{u}, ∃ h : ZFSet.pair (enc z.1) b ∈ a,
    rec b (child_rank_lt h) = some z.2}

/-- The root-pair family is small: injective condition coding and functional
child decoding allow it to inject back into the small root set. -/
private theorem small_rootPairs (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a : ZFSet.{u}) (rec : Partial (P := P) a) : Small.{u} (rootPairs enc a rec) := by
  choose b hb hf using
    (fun z : rootPairs enc a rec ↦ z.2 :
      ∀ z : rootPairs enc a rec, ∃ b : ZFSet.{u},
        ∃ h : ZFSet.pair (enc z.1.1) b ∈ a, rec b (child_rank_lt h) = some z.1.2)
  let f (z : rootPairs enc a rec) : a := ⟨ZFSet.pair (enc z.1.1) (b z), hb z⟩
  apply small_of_injective (f := f)
  intro x y h
  have he : ZFSet.pair (enc x.1.1) (b x) = ZFSet.pair (enc y.1.1) (b y) :=
    congrArg Subtype.val h
  obtain ⟨hp, hc⟩ := ZFSet.pair_inj.mp he
  have hv : rec (b x) (child_rank_lt (hb x)) = rec (b y) (child_rank_lt (hb y)) := by
    congr 1
  exact Subtype.ext (Prod.ext (inj hp) (Option.some.inj ((hf x).symm.trans (hv.trans (hf y)))))

/-- A root is valid precisely when none of its members is junk and each
member carries a successfully decoded lower-rank subcode. -/
private def RootValid (enc : P → ZFSet.{u}) (a : ZFSet.{u}) (rec : Partial (P := P) a) : Prop :=
  ∀ z ∈ a, ∃ (p : P) (b : ZFSet.{u}) (y : Name P),
    ∃ h : z = ZFSet.pair (enc p) b, ∀ hz : z ∈ a, rec b (child_rank_lt (h ▸ hz)) = some y

private noncomputable def step (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a : ZFSet.{u}) (rec : Partial (P := P) a) : Option (Name P) :=
  letI := small_rootPairs enc inj a rec
  if RootValid enc a rec then some (Name.ofEntries (rootPairs enc a rec)) else none

/-- The canonical partial decoder on actual ZF roots, including rejection
of invalid labels or recursively invalid child subcodes. No ground
predicate is used in this syntax operation. -/
noncomputable def decode (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a : ZFSet.{u}) : Option (Name P) :=
  lower_wf.fix (step enc inj) a

private theorem decode_unfold (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a : ZFSet.{u}) : decode enc inj a = step enc inj a (fun b _ ↦ decode enc inj b) := by
  unfold decode
  rw [WellFounded.fix_eq]

/-- Exact root validity, independent of admission by the ground predicate. -/
def ValidCode (enc : P → ZFSet.{u}) (inj : Function.Injective enc) (a : ZFSet.{u}) : Prop :=
  ∀ z ∈ a, ∃ p b y, z = ZFSet.pair (enc p) b ∧ decode enc inj b = some y

private theorem rootValid_decode_iff (enc : P → ZFSet.{u})
    (inj : Function.Injective enc) (a : ZFSet.{u}) :
    RootValid enc a (fun b _ ↦ decode enc inj b) ↔ ValidCode enc inj a := by
  constructor
  · intro h z hz
    obtain ⟨p, b, y, he, hc⟩ := h z hz
    exact ⟨p, b, y, he, hc hz⟩
  · intro h z hz
    obtain ⟨p, b, y, he, hc⟩ := h z hz
    exact ⟨p, b, y, he, fun _ ↦ hc⟩

/-- A root decodes if and only if every member is an actual labelled
Kuratowski pair carrying a recursively successful child. -/
theorem decode_complete_iff (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a : ZFSet.{u}) : (∃ x, decode enc inj a = some x) ↔ ValidCode enc inj a := by
  rw [decode_unfold]
  unfold step
  rw [rootValid_decode_iff]
  by_cases h : ValidCode enc inj a
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ ⟨_, rfl⟩⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨x, hx⟩
      cases hx
    · exact fun h' ↦ (h h').elim

/-- Exact entry equation needed by CodedGround: conditions are truly the
root labels and children are the decoder's actual output names. -/
theorem decode_entries (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    {a : ZFSet.{u}} {x : Name P} (h : decode enc inj a = some x) (p : P) (y : Name P) :
    (p, y) ∈ Name.entries x ↔
      ∃ b, ZFSet.pair (enc p) b ∈ a ∧ decode enc inj b = some y := by
  have hv := (decode_complete_iff enc inj a).mp ⟨x, h⟩
  rw [decode_unfold] at h
  unfold step at h
  rw [rootValid_decode_iff, ite_eq_left hv] at h
  have he := Option.some.inj h
  rw [← he, Name.entries_ofEntries]
  constructor
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, hb, hd⟩
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, hb, hd⟩

/-- A malformed root member prevents any successful decoding. -/
theorem decode_none_of_junk (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    {a z : ZFSet.{u}} (hz : z ∈ a)
    (junk : ∀ p b, z ≠ ZFSet.pair (enc p) b) : decode enc inj a = none := by
  cases h : decode enc inj a with
  | none => rfl
  | some x =>
    obtain ⟨p, b, y, hp, _⟩ := ((decode_complete_iff enc inj a).mp ⟨x, h⟩) z hz
    exact (junk p b hp).elim

/-- Even a correctly labelled pair is rejected if its child fails to decode. -/
theorem decode_none_of_bad_child (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    {a b : ZFSet.{u}} {p : P} (hab : ZFSet.pair (enc p) b ∈ a)
    (bad : decode enc inj b = none) : decode enc inj a = none := by
  cases h : decode enc inj a with
  | none => rfl
  | some x =>
    obtain ⟨q, c, y, hp, hy⟩ :=
      ((decode_complete_iff enc inj a).mp ⟨x, h⟩) _ hab
    have he : b = c := (ZFSet.pair_inj.mp hp).2
    subst c
    rw [bad] at hy
    cases hy

/-- Construct the genuine coded ground using an independently supplied
transitive ground predicate. No assertion that it contains all ambient
well-formed codes or all check names is made. -/
noncomputable def codedGround (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M) : CodedGround P where
  ground := M
  transitive := hM
  condCode := enc
  decode := decode enc inj
  decode_entries h p y := decode_entries enc inj h p y

/-- A successful code has no junk members, now a theorem for the decoder. -/
theorem codedGround_noJunk (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M) :
    PowerNames.NoJunk (codedGround enc inj M hM) := by
  intro a x hx
  exact (decode_complete_iff enc inj a).mp ⟨x, hx⟩

/-- The syntax-only RootCoding package, once an actual ground condition-code
set is specified. Its decoding fields are proved, not assumed. -/
def rootCoding (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M)
    (conditions : ZFSet.{u}) (hc : conditions ∈ M) (henc : ∀ p, enc p ∈ conditions) :
    RootCoding (codedGround enc inj M hM) where
  conditionSet := conditions
  conditionGround := hc
  conditionMem := henc
  conditionInjective := inj
  decodeComplete a _ h := (decode_complete_iff enc inj a).mpr h

/-- Ground admission is exactly successful decoding of a root already in
the designated ground, never successful ambient decoding alone. -/
theorem admits_iff (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (M : Set ZFSet.{u}) (hM : ∀ {a b}, a ∈ b → b ∈ M → a ∈ M) (x : Name P) :
    (codedGround enc inj M hM).arena.admits x ↔ ∃ a ∈ M, decode enc inj a = some x := Iff.rfl

/-- Faithfulness of the canonical code follows from the recursive exact
entry/no-junk facts. No injectivity of an external decoder is assumed. -/
theorem decode_unique (enc : P → ZFSet.{u}) (inj : Function.Injective enc)
    (a b : ZFSet.{u}) (x : Name P)
    (ha : decode enc inj a = some x) (hb : decode enc inj b = some x) : a = b :=
  PowerNames.decode_unique (codedGround enc inj Set.univ (fun _ _ ↦ Set.mem_univ _))
    (codedGround_noJunk enc inj Set.univ (fun _ _ ↦ Set.mem_univ _)) a b x ha hb

#print axioms child_rank_lt
#print axioms decode_complete_iff
#print axioms decode_entries
#print axioms decode_none_of_junk
#print axioms decode_none_of_bad_child
#print axioms codedGround_noJunk
#print axioms rootCoding
#print axioms decode_unique

end KYGroundModel.CanonicalDecoder
