import KYEastonCohen
import UniformSupportTail
import Mathlib.SetTheory.Cardinal.Regular

/-! Actual directed unions of partial-bit Easton conditions, for the cardinal and
support bounds used by the Karagila–Yuan tail argument. -/

namespace KYEastonCohen
open Cardinal Ordinal Order KYLocalCohen Set
open scoped Classical

universe u
variable {J X Y : Type u}

/-- The partial-bit union selects the unique assigned bit whenever one is present.
Uniqueness is proved separately from directedness; no default bit is assigned. -/
noncomputable def unionBits (p : J → KYLocalCohen.Bits X Y) : KYLocalCohen.Bits X Y :=
  fun x => if h : ∃ b : Bool, ∃ j, p j x = some b then some h.choose else none

theorem support_unionBits (p : J → KYLocalCohen.Bits X Y) :
    KYLocalCohen.support (unionBits p) = ⋃ j, KYLocalCohen.support (p j) := by
  ext x
  simp only [KYLocalCohen.support, mem_iUnion, mem_ofPred_eq]
  change unionBits p x ≠ none ↔ ∃ j, p j x ≠ none
  constructor
  · intro h
    by_contra! h₀
    have hN : ¬ (∃ b : Bool, ∃ j, p j x = some b) := by
      rintro ⟨b, j, hj⟩
      exact (Option.some_ne_none b) (hj.symm.trans (h₀ j))
    exact h (dite_eq_right hN)
  · rintro ⟨j, hj⟩
    cases h : p j x with
    | none => exact (hj h).elim
    | some b =>
      have hE : ∃ v : Bool, ∃ k, p k x = some v := ⟨b, j, h⟩
      rw [unionBits, dite_eq_left hE]
      simp

theorem unionBits_extends (p : J → KYLocalCohen.Bits X Y)
    (h : ∀ i j, KYLocalCohen.Agree (p i) (p j)) (j : J) :
    KYLocalCohen.Extends (unionBits p) (p j) := by
  intro x b hb
  have hE : ∃ v : Bool, ∃ k, p k x = some v := ⟨b, j, hb⟩
  obtain ⟨i, hi⟩ := hE.choose_spec
  rw [unionBits, dite_eq_left hE, h i j hi hb]

/-- Local size of the union. This is derived from genuine cardinal regularity and
the cardinal of the index type, not from an assumed indexed-union closure axiom. -/
theorem unionBits_small {ν : Cardinal.{u}} (p : J → KYLocalCohen.Bits X Y)
    (hν : ν.IsRegular) (hJ : #J < ν) (hsmall : ∀ j, KYLocalCohen.Small ν (p j)) :
    KYLocalCohen.Small ν (unionBits p) := by
  rw [KYLocalCohen.Small, support_unionBits]
  exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hν hJ).mpr hsmall

section Support

variable {A : Type u} {stage : A → Ordinal.{u}} {cutoffs : Set (Ordinal.{u})}
variable {κ : Cardinal.{u}}

/-- At a cutoff of cofinality above κ, take the supremum of the local bounds.
At a smaller cutoff, all tail coordinates are above it, so the requirement is vacuous. -/
theorem eastonBounded_iUnion_tail (hJ : #J ≤ κ) (sets : J → Set A)
    (hsets : ∀ j, EastonBounded stage cutoffs (sets j))
    (hcut : ∀ δ ∈ cutoffs, κ < δ.cof ∨ (0 < δ ∧ ∀ a, δ ≤ stage a)) :
    EastonBounded stage cutoffs (⋃ j, sets j) := by
  intro δ hδ
  rcases hcut δ hδ with hcf | ⟨hpos, hnone⟩
  · choose β hβ hbd using fun j => hsets j δ hδ
    let γ := ⨆ j, β j
    have hγ : γ < δ := Ordinal.iSup_lt_of_lt_cof (hJ.trans_lt hcf) hβ
    have hub : BddAbove (Set.range β) := ⟨δ, by
      rintro _ ⟨j, rfl⟩
      exact (hβ j).le⟩
    refine ⟨γ, hγ, fun a ha hAst => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp ha
    exact (hbd j hj hAst).trans (le_ciSup hub j)
  · exact ⟨0, hpos, fun a _ hlt => (not_lt_of_ge (hnone a) hlt).elim⟩

/-- For actual initial-ordinal regular cutoffs, decide whether a cutoff is above κ.
For lower cutoffs, the tail-coordinate hypothesis guarantees vacuity. -/
theorem regular_cutoff_split
    (hstage : ∀ a, κ.ord < stage a)
    (hcut : ∀ δ ∈ cutoffs, ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord) :
    ∀ δ ∈ cutoffs, κ < δ.cof ∨ (0 < δ ∧ ∀ a, δ ≤ stage a) := by
  intro δ hδ
  obtain ⟨c, hreg, rfl⟩ := hcut δ hδ
  by_cases h : κ < c
  · exact Or.inl (hreg.cof_ord.symm ▸ h)
  · refine Or.inr ⟨?_, fun a => (Cardinal.ord_le_ord.mpr (le_of_not_gt h)).trans (hstage a).le⟩
    exact Cardinal.ord_pos.mpr (aleph0_pos.trans_le hreg.aleph0_le)

end Support

section Easton

variable {A : Type u} {I D : A → Type u} {ν : A → Cardinal.{u}}
variable {stage : A → Ordinal.{u}} {cutoffs : Set (Ordinal.{u})} {κ : Cardinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- Interpret the existing extension relation as the forcing preorder: lower means stronger. -/
instance tailPreorder : Preorder ℙ where
  le := Extends
  le_refl p a := KYLocalCohen.Extends.refl (p.localCondition a).1
  le_trans p q r hpq hqr a := KYLocalCohen.Extends.trans (hpq a) (hqr a)

/-- A directed family of actual Easton conditions has its partial-bit union as a stronger
condition, provided the active coordinates and cutoffs satisfy the stated regular bounds.
Both local supports and the Easton support of the result are given by exact union formulas. -/
theorem exists_directed_union
    (hJ : #J ≤ κ) (hν : ∀ a, (ν a).IsRegular)
    (hκν : ∀ a, κ < ν a)
    (hcut : ∀ δ ∈ cutoffs, κ < δ.cof ∨ (0 < δ ∧ ∀ a, δ ≤ stage a))
    (p : J → ℙ) (hdir : ∀ i j, ∃ k, Extends (p k) (p i) ∧ Extends (p k) (p j)) :
    ∃ q : ℙ, (∀ j, Extends q (p j)) ∧
      (∀ a, (q.localCondition a).1 = unionBits (fun j => (p j).localCondition a |>.1)) ∧
      activeSupport q.localCondition = ⋃ j, activeSupport (p j).localCondition := by
  let f (a : A) (j : J) := (p j).localCondition a |>.1
  have hagree (a : A) (i j : J) : KYLocalCohen.Agree (f a i) (f a j) := by
    intro x v w hv hw
    obtain ⟨k, hki, hkj⟩ := hdir i j
    exact Option.some.inj ((hki a hv).symm.trans (hkj a hw))
  let q₀ : LocalFamily I D ν := fun a =>
    ⟨unionBits (f a), unionBits_small (f a) (hν a) (hJ.trans_lt (hκν a))
      (fun j => ((p j).localCondition a).2)⟩
  have hsupport : activeSupport q₀ = ⋃ j, activeSupport (p j).localCondition := by
    ext a
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, b, hx⟩
      have hx' : x ∈ KYLocalCohen.support (unionBits (f a)) := by
        change (q₀ a).1 x ≠ none
        rw [hx]
        simp
      rw [support_unionBits] at hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      refine ⟨j, ?_⟩
      cases he : f a j x with
      | none => exact (hj he).elim
      | some b' => exact ⟨x, b', he⟩
    · rintro ⟨j, x, b, hx⟩
      exact ⟨x, b, unionBits_extends (f a) (hagree a) j hx⟩
  have hbound : EastonBounded stage cutoffs (activeSupport q₀) := by
    rw [hsupport]
    exact eastonBounded_iUnion_tail hJ _ (fun j => (p j).bounded) hcut
  exact ⟨⟨q₀, hbound⟩, (fun j a => unionBits_extends (f a) (hagree a) j),
    (fun _ => rfl), hsupport⟩

/-- The actual Add(α⁺, ω×α⁺) Easton-tail specialization: regularity at a local
coordinate comes from successor cardinal regularity, and the tail coordinates are above κ. -/
theorem exists_easton_tail_union (height : A → Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hheight : ∀ a, κ < height a)
    (hcut : ∀ δ ∈ cutoffs, ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord)
    (hJ : #J ≤ κ)
    (p : J → EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)
    (hdir : ∀ i j, ∃ k, Extends (p k) (p i) ∧ Extends (p k) (p j)) :
    ∃ q, (∀ j, Extends q (p j)) ∧
      (∀ a, (q.localCondition a).1 = unionBits (fun j => (p j).localCondition a |>.1)) ∧
      activeSupport q.localCondition = ⋃ j, activeSupport (p j).localCondition := by
  exact exists_directed_union hJ
    (fun a => Cardinal.isRegular_succ (hκ.trans (hheight a).le))
    (fun a => (hheight a).trans (lt_succ _))
    (regular_cutoff_split (fun a => Cardinal.ord_lt_ord.mpr (hheight a)) hcut) p hdir

/-- In the ordinal indexing of the tail recursion, use the small type representing β
rather than the ambient type of ordinals. This preserves the index cardinal exactly. -/
theorem exists_easton_tail_ordinal_lb (height : A → Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hheight : ∀ a, κ < height a)
    (hcut : ∀ δ ∈ cutoffs, ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord)
    (β : Ordinal.{u}) (hβ : β.card ≤ κ)
    (p : Set.Iio β → EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)
    (hp : Antitone p) :
    ∃ q, ∀ j, Extends q (p j) := by
  let p' (j : β.ToType) := p j.toOrd
  have hJ : #(β.ToType) ≤ κ := by rwa [Cardinal.mk_toType]
  have hd (i j : β.ToType) : ∃ k, Extends (p' k) (p' i) ∧ Extends (p' k) (p' j) := by
    refine ⟨max i j, hp ?_, hp ?_⟩
    · exact Ordinal.ToType.mk.symm.monotone (le_max_left _ _)
    · exact Ordinal.ToType.mk.symm.monotone (le_max_right _ _)
  obtain ⟨q, hq, -, -⟩ := exists_easton_tail_union height hκ hheight hcut hJ p' hd
  refine ⟨q, fun j => ?_⟩
  have hj := hq (Ordinal.ToType.mk j)
  simpa [p', Ordinal.ToType.toOrd] using hj

/-- Closure below any base condition, with the zero-length case supplied by the base itself. -/
theorem exists_easton_tail_ordinal_lb_below (height : A → Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hheight : ∀ a, κ < height a)
    (hcut : ∀ δ ∈ cutoffs, ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord)
    (β : Ordinal.{u}) (hβ : β.card ≤ κ)
    (p₀ : EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)
    (p : Set.Iio β → EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)
    (hp : Antitone p) (hbase : ∀ j, Extends (p j) p₀) :
    ∃ q, Extends q p₀ ∧ ∀ j, Extends q (p j) := by
  by_cases h : Nonempty (Set.Iio β)
  · obtain ⟨j⟩ := h
    obtain ⟨q, hq⟩ := exists_easton_tail_ordinal_lb height hκ hheight hcut β hβ p hp
    exact ⟨q, fun a => KYLocalCohen.Extends.trans (hq j a) (hbase j a), hq⟩
  · exact ⟨p₀, fun a => KYLocalCohen.Extends.refl (p₀.localCondition a).1,
      fun j => (h ⟨j⟩).elim⟩

/-- Combining the actual Easton-tail closure with ordinal recursion, any designated
family with ≤κ⁺ ordinal-enumerated dense sets has a meeting filter. This is a set-sized
order theorem; that family is supplied as an explicit input. -/
theorem exists_easton_tail_generic (height : A → Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hheight : ∀ a, κ < height a)
    (hcut : ∀ δ ∈ cutoffs, ∃ c : Cardinal.{u}, c.IsRegular ∧ δ = c.ord)
    (θ : Ordinal.{u}) (hθ : θ ≤ (succ κ).ord)
    (p₀ : EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)
    (denseSeq : Set.Iio θ → Set (EastonCondition I D
      (fun a => succ (height a)) (fun a => (height a).ord) cutoffs))
    (hd : ∀ i, KaragilaYuan.Tail.DenseBelow p₀ (denseSeq i))
    (𝒟 : Set (Set (EastonCondition I D (fun a => succ (height a)) (fun a => (height a).ord) cutoffs)))
    (enum : ∀ V ∈ 𝒟, ∃ i, denseSeq i = V) :
    ∃ F, KaragilaYuan.Tail.IsForcingFilter F ∧ p₀ ∈ F ∧ (∀ V ∈ 𝒟, (F ∩ V).Nonempty) := by
  apply KaragilaYuan.Tail.ordinal_generic_tail p₀ κ θ hθ (fun _ _ => True)
    (fun _ _ _ => trivial) _ denseSeq hd 𝒟 enum
  exact fun β hβ p _ hp hbase =>
    exists_easton_tail_ordinal_lb_below height hκ hheight hcut β hβ p₀ p hp hbase

end Easton

#print axioms KYEastonCohen.unionBits_small
#print axioms KYEastonCohen.exists_directed_union
#print axioms KYEastonCohen.exists_easton_tail_ordinal_lb
#print axioms KYEastonCohen.exists_easton_tail_generic

end KYEastonCohen
