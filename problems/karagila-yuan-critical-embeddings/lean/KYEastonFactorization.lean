import KYEastonTailClosure

/-! The actual factorization of a dependent Easton product at an absent coordinate.
The ultrapower identification of the initial forcing with the ground forcing is not
part of this set-sized decomposition. -/

namespace KYEastonCohen
open Cardinal Ordinal Set
open scoped Classical

universe u
variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set (Ordinal.{u})} {η : Ordinal.{u}}

def prefixCutoffs (cutoffs : Set (Ordinal.{u})) (η : Ordinal.{u}) : Set (Ordinal.{u}) :=
  cutoffs ∩ Iic η

def tailCutoffs (cutoffs : Set (Ordinal.{u})) (η : Ordinal.{u}) : Set (Ordinal.{u}) :=
  cutoffs ∩ Ioi η

abbrev PrefixIndex (stage : A → Ordinal.{u}) (η : Ordinal.{u}) :=
  {a : A // stage a < η}

abbrev TailIndex (stage : A → Ordinal.{u}) (η : Ordinal.{u}) :=
  {a : A // η < stage a}

/-- The ground-prefix product includes the boundary cutoff itself. -/
abbrev PrefixCondition (I D : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → Ordinal.{u}) (cutoffs : Set (Ordinal.{u})) (η : Ordinal.{u}) :=
  EastonCondition (fun a : PrefixIndex stage η => I a.1) (fun a => D a.1)
    (fun a => ν a.1) (fun a => stage a.1) (prefixCutoffs cutoffs η)

/-- The tail product tests Easton boundedness only at cutoffs above the boundary. -/
abbrev TailCondition (I D : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → Ordinal.{u}) (cutoffs : Set (Ordinal.{u})) (η : Ordinal.{u}) :=
  EastonCondition (fun a : TailIndex stage η => I a.1) (fun a => D a.1)
    (fun a => ν a.1) (fun a => stage a.1) (tailCutoffs cutoffs η)

local notation "Full" => EastonCondition I D ν stage cutoffs
local notation "Pre" => PrefixCondition I D ν stage cutoffs η
local notation "Post" => TailCondition I D ν stage cutoffs η

/-- Coordinate restriction of a full condition to its initial factor. -/
def splitPrefix (p : Full) : Pre :=
  ⟨fun a => p.localCondition a.1, fun δ hδ => by
    obtain ⟨b, hb, hbound⟩ := p.bounded δ hδ.1
    exact ⟨b, hb, fun _ ha hlt => hbound ha hlt⟩⟩

/-- Coordinate restriction of a full condition to its tail factor. -/
def splitTail (p : Full) : Post :=
  ⟨fun a => p.localCondition a.1, fun δ hδ => by
    obtain ⟨b, hb, hbound⟩ := p.bounded δ hδ.1
    exact ⟨b, hb, fun _ ha hlt => hbound ha hlt⟩⟩

@[simp] theorem splitPrefix_local (p : Full) (a : PrefixIndex stage η) :
    (splitPrefix (η := η) p).localCondition a = p.localCondition a.1 := rfl

@[simp] theorem splitTail_local (p : Full) (a : TailIndex stage η) :
    (splitTail (η := η) p).localCondition a = p.localCondition a.1 := rfl

private theorem greater_of_not_less (hNo : ∀ a, stage a ≠ η) {a : A}
    (h : ¬ stage a < η) : η < stage a :=
  (lt_or_eq_of_le (le_of_not_gt h)).resolve_right (Ne.symm (hNo a))

private noncomputable def recombineLocal (hNo : ∀ a, stage a ≠ η)
    (p : Pre) (q : Post) : LocalFamily I D ν :=
  fun a => if h : stage a < η then p.localCondition ⟨a, h⟩
    else q.localCondition ⟨a, greater_of_not_less hNo h⟩

private theorem recombineLocal_prefix (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post)
    {a : A} (ha : stage a < η) :
    recombineLocal hNo p q a = p.localCondition ⟨a, ha⟩ := by
  rw [recombineLocal, dite_eq_left ha]

private theorem recombineLocal_tail (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post)
    {a : A} (ha : η < stage a) :
    recombineLocal hNo p q a = q.localCondition ⟨a, ha⟩ := by
  rw [recombineLocal, dite_eq_right (not_lt_of_ge ha.le)]

/-- The Easton support bound for recombination. Below/boundary cutoffs see only the
ground coordinates. Above the boundary, take the maximum of the boundary and
the bound supplied by the tail factor. -/
private theorem recombineLocal_easton (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post) :
    EastonBounded stage cutoffs (activeSupport (recombineLocal hNo p q)) := by
  intro δ hδ
  by_cases hδ₀ : δ ≤ η
  · obtain ⟨b, hb, hbp⟩ := p.bounded δ ⟨hδ, hδ₀⟩
    refine ⟨b, hb, fun a ha hstage => ?_⟩
    have ha₀ : stage a < η := hstage.trans_le hδ₀
    have hact : (⟨a, ha₀⟩ : PrefixIndex stage η) ∈ activeSupport p.localCondition := by
      simpa only [activeSupport, mem_ofPred_eq, recombineLocal_prefix hNo p q ha₀] using ha
    exact hbp hact hstage
  · have hδ₁ : η < δ := lt_of_not_ge hδ₀
    obtain ⟨b, hb, hbq⟩ := q.bounded δ ⟨hδ, hδ₁⟩
    refine ⟨max η b, max_lt hδ₁ hb, fun a ha hstage => ?_⟩
    by_cases ha₀ : stage a < η
    · exact ha₀.le.trans (le_max_left _ _)
    · have ha₁ : η < stage a := greater_of_not_less hNo ha₀
      have hact : (⟨a, ha₁⟩ : TailIndex stage η) ∈ activeSupport q.localCondition := by
        simpa only [activeSupport, mem_ofPred_eq, recombineLocal_tail hNo p q ha₁] using ha
      exact (hbq hact hstage).trans (le_max_right _ _)

/-- Recombine two independent Easton conditions, when no active coordinate equals η. -/
noncomputable def recombine (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post) : Full :=
  ⟨recombineLocal hNo p q, recombineLocal_easton hNo p q⟩

@[simp] theorem recombine_prefix_local (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post)
    {a : A} (ha : stage a < η) :
    (recombine hNo p q).localCondition a = p.localCondition ⟨a, ha⟩ :=
  recombineLocal_prefix hNo p q ha

@[simp] theorem recombine_tail_local (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post)
    {a : A} (ha : η < stage a) :
    (recombine hNo p q).localCondition a = q.localCondition ⟨a, ha⟩ :=
  recombineLocal_tail hNo p q ha

/-- Recombination activates exactly the union of the two component supports. -/
theorem activeSupport_recombine (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post) :
    activeSupport (recombine hNo p q).localCondition =
      Subtype.val '' activeSupport p.localCondition ∪ Subtype.val '' activeSupport q.localCondition := by
  ext a
  constructor
  · intro ha
    by_cases h : stage a < η
    · refine Or.inl ⟨⟨a, h⟩, ?_, rfl⟩
      simpa only [activeSupport, mem_ofPred_eq, recombine_prefix_local hNo p q h] using ha
    · have h' := greater_of_not_less hNo h
      refine Or.inr ⟨⟨a, h'⟩, ?_, rfl⟩
      simpa only [activeSupport, mem_ofPred_eq, recombine_tail_local hNo p q h'] using ha
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · simpa only [activeSupport, mem_ofPred_eq, recombine_prefix_local hNo p q a.2] using ha
    · simpa only [activeSupport, mem_ofPred_eq, recombine_tail_local hNo p q a.2] using ha

@[simp] theorem splitPrefix_recombine (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post) :
    splitPrefix (η := η) (recombine hNo p q) = p := by
  apply EastonCondition.ext
  funext a
  exact recombine_prefix_local hNo p q a.2

@[simp] theorem splitTail_recombine (hNo : ∀ a, stage a ≠ η) (p : Pre) (q : Post) :
    splitTail (η := η) (recombine hNo p q) = q := by
  apply EastonCondition.ext
  funext a
  exact recombine_tail_local hNo p q a.2

@[simp] theorem recombine_split (hNo : ∀ a, stage a ≠ η) (p : Full) :
    recombine hNo (splitPrefix (η := η) p) (splitTail (η := η) p) = p := by
  apply EastonCondition.ext
  funext a
  by_cases ha : stage a < η
  · exact recombine_prefix_local hNo _ _ ha
  · exact recombine_tail_local hNo _ _ (greater_of_not_less hNo ha)

theorem extends_split_iff (hNo : ∀ a, stage a ≠ η) {p q : Full} :
    Extends p q ↔
      Extends (splitPrefix (η := η) p) (splitPrefix (η := η) q) ∧
      Extends (splitTail (η := η) p) (splitTail (η := η) q) := by
  constructor
  · exact fun h => ⟨fun a => h a.1, fun a => h a.1⟩
  · rintro ⟨hp, hq⟩ a
    by_cases ha : stage a < η
    · exact hp ⟨a, ha⟩
    · exact hq ⟨a, greater_of_not_less hNo ha⟩

/-- Actual factorization as an order isomorphism, not merely equicardinality or
compatible embeddings of the two factors. -/
noncomputable def splitOrderIso (hNo : ∀ a, stage a ≠ η) : Full ≃o (Pre × Post) where
  toFun p := (splitPrefix p, splitTail p)
  invFun pq := recombine hNo pq.1 pq.2
  left_inv p := recombine_split hNo p
  right_inv pq := Prod.ext (splitPrefix_recombine hNo pq.1 pq.2) (splitTail_recombine hNo pq.1 pq.2)
  map_rel_iff' := (extends_split_iff hNo).symm

/-- The initial support is bounded strictly below η, not merely contained in the
initial segment, if η itself is one of the regular cutoffs. -/
theorem prefix_support_strictly_bounded (hη : η ∈ cutoffs) (p : Pre) :
    ∃ b < η, ∀ a ∈ activeSupport p.localCondition, stage a.1 ≤ b := by
  obtain ⟨b, hb, hbd⟩ := p.bounded η ⟨hη, mem_Iic.mpr le_rfl⟩
  exact ⟨b, hb, fun a ha => hbd ha a.2⟩

/-- Restoring cutoff tests at or below η in the tail factor imposes no extra
restriction when those cutoffs are nonzero. -/
theorem tail_support_full_cutoffs (hpos : ∀ δ ∈ cutoffs, 0 < δ) (q : Post) :
    EastonBounded (fun a : TailIndex stage η => stage a.1) cutoffs
      (activeSupport q.localCondition) := by
  intro δ hδ
  by_cases hδ₁ : η < δ
  · exact q.bounded δ ⟨hδ, hδ₁⟩
  · refine ⟨0, hpos δ hδ, fun a _ hstage => ?_⟩
    exact ((not_lt_of_ge ((le_of_not_gt hδ₁).trans a.2.le)) hstage).elim

/-- The tail with all the original cutoff tests, ordered by extension. -/
abbrev TailAllCutoffsCondition (I D : A → Type u) (ν : A → Cardinal.{u})
    (stage : A → Ordinal.{u}) (cutoffs : Set (Ordinal.{u})) (η : Ordinal.{u}) :=
  EastonCondition (fun a : TailIndex stage η => I a.1) (fun a => D a.1)
    (fun a => ν a.1) (fun a => stage a.1) cutoffs

/-- Keeping or omitting below-boundary cutoff tests on the tail gives canonically
order-isomorphic types, with identical underlying local bit functions. -/
def tailCutoffOrderIso (hpos : ∀ δ ∈ cutoffs, 0 < δ) :
    Post ≃o TailAllCutoffsCondition I D ν stage cutoffs η where
  toFun p := ⟨p.localCondition, tail_support_full_cutoffs hpos p⟩
  invFun p := ⟨p.localCondition, fun δ hδ => p.bounded δ hδ.1⟩
  left_inv _p := EastonCondition.ext rfl
  right_inv _p := EastonCondition.ext rfl
  map_rel_iff' := Iff.rfl

/-- The empty condition of the tail factor. Local size bounds must be nonzero;
every tested cutoff is already strictly above η. -/
def emptyTail (hν : ∀ a : TailIndex stage η, 0 < ν a.1) : Post where
  localCondition a := ⟨fun _ => none, by
    have he : KYLocalCohen.support (fun _ : KYLocalCohen.Key (I a.1) (D a.1) => none) = ∅ := by
      ext x
      simp [KYLocalCohen.support]
    rw [KYLocalCohen.Small, he]
    simpa using hν a⟩
  bounded δ hδ := ⟨0, (show (0 : Ordinal.{u}) ≤ η from bot_le).trans_lt (mem_Ioi.mp hδ.2), fun a ha _ => by
    obtain ⟨x, bit, hbit⟩ := ha
    contradiction⟩

/-- Ground-condition inclusion obtained by pairing with the empty tail. -/
noncomputable def embedPrefix (hNo : ∀ a, stage a ≠ η)
    (hν : ∀ a : TailIndex stage η, 0 < ν a.1) (p : Pre) : Full :=
  recombine hNo p (emptyTail hν)

theorem embedPrefix_prefix_local (hNo : ∀ a, stage a ≠ η)
    (hν : ∀ a : TailIndex stage η, 0 < ν a.1) (p : Pre) {a : A} (ha : stage a < η) :
    (embedPrefix hNo hν p).localCondition a = p.localCondition ⟨a, ha⟩ :=
  recombine_prefix_local hNo p _ ha

theorem embedPrefix_tail_empty (hNo : ∀ a, stage a ≠ η)
    (hν : ∀ a : TailIndex stage η, 0 < ν a.1) (p : Pre) {a : A} (ha : η < stage a) :
    ((embedPrefix hNo hν p).localCondition a).1 = fun _ => none := by
  rw [embedPrefix, recombine_tail_local hNo p _ ha]
  rfl

theorem embedPrefix_extends_iff (hNo : ∀ a, stage a ≠ η)
    (hν : ∀ a : TailIndex stage η, 0 < ν a.1) (p q : Pre) :
    Extends (embedPrefix hNo hν p) (embedPrefix hNo hν q) ↔ Extends p q := by
  rw [extends_split_iff hNo]
  simp only [embedPrefix, splitPrefix_recombine, splitTail_recombine]
  exact and_iff_left (fun a => KYLocalCohen.Extends.refl ((emptyTail hν).localCondition a).1)

/-- Ground inclusion as an order embedding into the actual full condition type. -/
noncomputable def prefixOrderEmbedding (hNo : ∀ a, stage a ≠ η)
    (hν : ∀ a : TailIndex stage η, 0 < ν a.1) : Pre ↪o Full where
  toFun := embedPrefix hNo hν
  inj' p q h := by
    have he := congrArg (splitPrefix (η := η)) h
    simpa only [embedPrefix, splitPrefix_recombine] using he
  map_rel_iff' := embedPrefix_extends_iff hNo hν _ _

/-- All initial-ordinal regular cardinal cutoffs through a given cardinal. -/
def regularCutoffsThrough (Λ : Cardinal.{u}) : Set (Ordinal.{u}) :=
  {δ | ∃ c : Cardinal.{u}, c.IsRegular ∧ c ≤ Λ ∧ δ = c.ord}

theorem prefixCutoffs_regular_eq {κ Λ : Cardinal.{u}} (hκΛ : κ ≤ Λ) :
    prefixCutoffs (regularCutoffsThrough Λ) κ.ord = regularCutoffsThrough κ := by
  ext δ
  constructor
  · rintro ⟨⟨c, hc, -, rfl⟩, hδ⟩
    exact ⟨c, hc, Cardinal.ord_le_ord.mp hδ, rfl⟩
  · rintro ⟨c, hc, hκ, rfl⟩
    exact ⟨⟨c, hc, hκ.trans hκΛ, rfl⟩, Cardinal.ord_le_ord.mpr hκ⟩

theorem tailCutoffs_regular_iff {κ Λ : Cardinal.{u}} {δ : Ordinal.{u}} :
    δ ∈ tailCutoffs (regularCutoffsThrough Λ) κ.ord ↔
      ∃ c : Cardinal.{u}, c.IsRegular ∧ κ < c ∧ c ≤ Λ ∧ δ = c.ord := by
  constructor
  · rintro ⟨⟨c, hc, hΛ, rfl⟩, hδ⟩
    exact ⟨c, hc, Cardinal.ord_lt_ord.mp hδ, hΛ, rfl⟩
  · rintro ⟨c, hc, hκ, hΛ, rfl⟩
    exact ⟨⟨c, hc, hΛ, rfl⟩, Cardinal.ord_lt_ord.mpr hκ⟩

theorem prefix_support_bounded_at_regular_cardinal {κ Λ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hκΛ : κ ≤ Λ)
    (p : PrefixCondition I D ν stage (regularCutoffsThrough Λ) κ.ord) :
    ∃ b < κ.ord, ∀ a ∈ activeSupport p.localCondition, stage a.1 ≤ b :=
  prefix_support_strictly_bounded (cutoffs := regularCutoffsThrough Λ)
    ⟨κ, hκ, hκΛ, rfl⟩ p

/-- The tail factor of the Cohen product with regular cardinal cutoffs and
successor-sized local bits. -/
abbrev RegularCohenTail (I D : A → Type u) (height : A → Cardinal.{u})
    (κ Λ : Cardinal.{u}) :=
  TailCondition I D (fun a => Order.succ (height a)) (fun a => (height a).ord)
    (regularCutoffsThrough Λ) κ.ord

/-- The tail yielded by the actual factorization meets any designated family with
an at-most-κ⁺ ordinal enumeration of dense sets, via the verified tail closure. -/
theorem generic_for_split_regular_tail (height : A → Cardinal.{u}) {κ Λ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (θ : Ordinal.{u}) (hθ : θ ≤ (Order.succ κ).ord)
    (p₀ : RegularCohenTail I D height κ Λ)
    (Dseq : Set.Iio θ → Set (RegularCohenTail I D height κ Λ))
    (hd : ∀ i, KaragilaYuan.Tail.DenseBelow p₀ (Dseq i))
    (𝒟 : Set (Set (RegularCohenTail I D height κ Λ)))
    (henum : ∀ U ∈ 𝒟, ∃ i, Dseq i = U) :
    ∃ F, KaragilaYuan.Tail.IsForcingFilter F ∧ p₀ ∈ F ∧ (∀ U ∈ 𝒟, (F ∩ U).Nonempty) := by
  let T := TailIndex (fun a => (height a).ord) κ.ord
  let height' (a : T) := height a.1
  have hh (a : T) : κ < height' a := Cardinal.ord_lt_ord.mp a.2
  have hcut : ∀ δ ∈ tailCutoffs (regularCutoffsThrough Λ) κ.ord,
      ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord := by
    intro δ hδ
    obtain ⟨c, hc, -, -, hce⟩ := tailCutoffs_regular_iff.mp hδ
    exact ⟨c, hc, hce⟩
  exact exists_easton_tail_generic height' hκ hh hcut θ hθ p₀ Dseq hd 𝒟 henum

#print axioms KYEastonCohen.generic_for_split_regular_tail
#print axioms KYEastonCohen.splitOrderIso
#print axioms KYEastonCohen.tailCutoffOrderIso
#print axioms KYEastonCohen.prefix_support_bounded_at_regular_cardinal
#print axioms KYEastonCohen.embedPrefix_tail_empty
#print axioms KYEastonCohen.prefixOrderEmbedding

end KYEastonCohen
