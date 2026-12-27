import KYGroundTailDense
import KYGroundDirectTail

/-! Put the actual reduced-order Easton tail order on the literal
collapsed condition set. Its order relation is itself a collapsed
ground ultrapower element. -/
namespace KaragilaYuan.GroundUltrapower.Actual

open Filter Cardinal Ordinal
open Set hiding Elem
open KYGroundModel.BoundedUltrapower
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hcomp : CompleteBelow V κ)
local notation "C" => groundCollapse V hκ hcomp
local notation "M" => Set.range C
variable {P : ZFSet.{u}} {restrict : (κ.ord.ToType) → P → ZFSet.{u}}
abbrev TailCarrier (P : ZFSet.{u}) (restrict : (κ.ord.ToType) → P → ZFSet.{u}) :=
  {z : ZFSet.{u} // z ∈ (liftedTail V hκ hcomp P restrict).val}

theorem tail_exists_repr (x : (TailCarrier V hκ hcomp P restrict)) :
    ∃ f : (κ.ord.ToType) → ZFSet.{u}, C (Germ.ofFun f) = x.val ∧
      ∀ᶠ a in (V : Filter (κ.ord.ToType)), f a ∈ coordinateRange P restrict a := by
  obtain ⟨g,hg,hx⟩ := (mem_groundCollapse V hκ hcomp _ _).1 x.property
  obtain ⟨f,rfl⟩ := rep V g
  exact ⟨f,hx,(rel_repr V _ _).1 hg⟩

noncomputable def tailRawRep (x : (TailCarrier V hκ hcomp P restrict)) : (κ.ord.ToType) → ZFSet.{u} :=
  (tail_exists_repr V hκ hcomp x).choose

theorem tailRawRep_spec (x : (TailCarrier V hκ hcomp P restrict)) :
    C (Germ.ofFun (tailRawRep V hκ hcomp x)) = x.val ∧
      ∀ᶠ a in (V : Filter (κ.ord.ToType)), tailRawRep V hκ hcomp x a ∈ coordinateRange P restrict a :=
  (tail_exists_repr V hκ hcomp x).choose_spec

section Coded

variable {Q : (κ.ord.ToType) → Type u}
variable (code : ∀ a, Q a ≃ ↥(coordinateRange P restrict a))
variable (p₀ : ∀ a, Q a)

noncomputable def decodedTail (x : (TailCarrier V hκ hcomp P restrict)) (a : (κ.ord.ToType)) : Q a :=
  if h : tailRawRep V hκ hcomp x a ∈ coordinateRange P restrict a
    then (code a).symm ⟨tailRawRep V hκ hcomp x a,h⟩ else p₀ a

noncomputable def encodedTail (q : ∀ a, Q a) : (TailCarrier V hκ hcomp P restrict) :=
  ⟨C (Germ.ofFun (fun i => (code i (q i)).val)),
    (groundCollapse_mem V hκ hcomp _ _).2 ((rel_repr V _ _).2
      (Eventually.of_forall (fun a => (code a (q a)).property)))⟩

theorem decodedTail_spec (x : (TailCarrier V hκ hcomp P restrict)) :
    ∀ᶠ a in (V : Filter (κ.ord.ToType)), (code a (decodedTail V hκ hcomp code p₀ x a)).val =
      tailRawRep V hκ hcomp x a := by
  filter_upwards [(tailRawRep_spec V hκ hcomp x).2] with a ha
  have eq : decodedTail V hκ hcomp code p₀ x a =
      (code a).symm ⟨tailRawRep V hκ hcomp x a,ha⟩ := dite_eq_left ha
  rw [eq,(code a).apply_symm_apply]

theorem encoded_decodedTail (x : (TailCarrier V hκ hcomp P restrict)) :
    encodedTail V hκ hcomp code (decodedTail V hκ hcomp code p₀ x) = x := by
  apply Subtype.ext
  exact (congrArg C (Germ.coe_eq.2 (decodedTail_spec V hκ hcomp code p₀ x))).trans
    (tailRawRep_spec V hκ hcomp x).1

theorem decoded_encodedTail (q : ∀ a, Q a) :
    ∀ᶠ a in (V : Filter (κ.ord.ToType)), decodedTail V hκ hcomp code p₀
      (encodedTail V hκ hcomp code q) a = q a := by
  let x := encodedTail V hκ hcomp code q
  have eq : Germ.ofFun (tailRawRep V hκ hcomp x) =
      (Germ.ofFun (fun a => (code a (q a)).val) : G V) :=
    groundCollapse_injective V hκ hcomp (tailRawRep_spec V hκ hcomp x).1
  filter_upwards [decodedTail_spec V hκ hcomp code p₀ x,Germ.coe_eq.1 eq] with a h₁ h₂
  exact (code a).injective (Subtype.ext (h₁.trans h₂))

variable [∀ a, Preorder (Q a)]
@[instance_reducible] noncomputable def codedTailPreorder : Preorder (TailCarrier V hκ hcomp P restrict) where
  le x y := ∀ᶠ a in (V : Filter (κ.ord.ToType)), decodedTail V hκ hcomp code p₀ x a ≤
    decodedTail V hκ hcomp code p₀ y a
  lt x y := (∀ᶠ a in (V : Filter κ.ord.ToType), decodedTail V hκ hcomp code p₀ x a ≤
    decodedTail V hκ hcomp code p₀ y a) ∧ ¬ (∀ᶠ a in (V : Filter κ.ord.ToType),
      decodedTail V hκ hcomp code p₀ y a ≤ decodedTail V hκ hcomp code p₀ x a)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Eventually.of_forall (fun _ => le_rfl)
  le_trans _ _ _ h g := (h.and g).mono (fun _ h => h.1.trans h.2)

theorem encodedTail_order (q r : ∀ a, Q a) :
    @LE.le (TailCarrier V hκ hcomp P restrict) (codedTailPreorder V hκ hcomp code p₀).toLE
      (encodedTail V hκ hcomp code q) (encodedTail V hκ hcomp code r) ↔
      ∀ᶠ a in (V : Filter (κ.ord.ToType)), q a ≤ r a := by
  apply Filter.eventually_congr
  filter_upwards [decoded_encodedTail V hκ hcomp code p₀ q,
    decoded_encodedTail V hκ hcomp code p₀ r] with a hq hr
  rw [hq,hr]

noncomputable def coordinateLeGraph (a : (κ.ord.ToType)) : ZFSet.{u} :=
  ZFSet.range (fun p : {t : Q a × Q a // t.1 ≤ t.2} =>
    ZFSet.pair (code a p.val.1).val (code a p.val.2).val)

noncomputable def codedTailLeGraph : Elem M :=
  germInModel V hκ hcomp (Germ.ofFun (coordinateLeGraph code))

/-- The preorder used for the actual dense family is M-owned: its
Kuratowski relation is the collapse of the coordinate order graphs. -/
theorem codedTailLeGraph_spec (x y : (TailCarrier V hκ hcomp P restrict)) :
    ZFSet.pair x.val y.val ∈ (codedTailLeGraph V hκ hcomp code).val ↔
      @LE.le (TailCarrier V hκ hcomp P restrict) (codedTailPreorder V hκ hcomp code p₀).toLE x y := by
  have hx := encoded_decodedTail V hκ hcomp code p₀ x
  have hy := encoded_decodedTail V hκ hcomp code p₀ y
  rw [← hx,← hy]
  -- Avoid rewriting the decoders twice: prove it uniformly for encoded sequences.
  clear hx hy
  generalize decodedTail V hκ hcomp code p₀ x = q
  generalize decodedTail V hκ hcomp code p₀ y = r
  erw [encodedTail_order]
  change ZFSet.pair (C (Germ.ofFun (fun a => (code a (q a)).val)))
    (C (Germ.ofFun (fun a => (code a (r a)).val))) ∈
    C (Germ.ofFun (coordinateLeGraph code)) ↔ _
  rw [← groundCollapse_pair,groundCollapse_mem,rel_repr]
  apply Filter.eventually_congr
  refine Eventually.of_forall (fun a => ?_)
  constructor
  · intro h
    obtain ⟨p,hp⟩ := ZFSet.mem_range.1 h
    obtain ⟨hf,hg⟩ := ZFSet.pair_inj.1 hp
    have hf' := (code a).injective (Subtype.ext hf)
    have hg' := (code a).injective (Subtype.ext hg)
    exact hf' ▸ hg' ▸ p.property
  · intro h
    exact ZFSet.mem_range.2 ⟨⟨⟨q a,r a⟩,h⟩,rfl⟩

end Coded

#print axioms encodedTail_order
#print axioms codedTailLeGraph_spec


section ClosedAndGeneric

variable {Q : (κ.ord.ToType) → Type u} [∀ a, Preorder (Q a)]
variable (code : ∀ a, Q a ≃ ↥(coordinateRange P restrict a))
variable (fallback : ∀ a, Q a)

/-- κ-short closure of the actual, collapsed, model-owned tail preorder.
The only structural input is coordinate closure below α at α. -/
theorem codedTail_ordinal_closure (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (p₀ : (TailCarrier V hκ hcomp P restrict))
    (localClosure : ∀ (a : (κ.ord.ToType)) (q : Set.Iio a → Q a),
      (∀ i j, ∃ k, q k ≤ q i ∧ q k ≤ q j) →
      (∀ i, q i ≤ decodedTail V hκ hcomp code fallback p₀ a) →
      ∃ r ≤ decodedTail V hκ hcomp code fallback p₀ a, ∀ i, r ≤ q i)
    (β : Ordinal.{u}) (hβ : β.card ≤ κ) (f : Set.Iio β → (TailCarrier V hκ hcomp P restrict))
    (ha : ∀ i j, i ≤ j → @LE.le (TailCarrier V hκ hcomp P restrict)
      (codedTailPreorder V hκ hcomp code fallback).toLE (f j) (f i))
    (hb : ∀ i, @LE.le (TailCarrier V hκ hcomp P restrict)
      (codedTailPreorder V hκ hcomp code fallback).toLE (f i) p₀) :
    ∃ q, @LE.le (TailCarrier V hκ hcomp P restrict) (codedTailPreorder V hκ hcomp code fallback).toLE q p₀ ∧
      ∀ i, @LE.le (TailCarrier V hκ hcomp P restrict) (codedTailPreorder V hκ hcomp code fallback).toLE q (f i) := by
  let fs (i : β.ToType) := decodedTail V hκ hcomp code fallback (f i.toOrd)
  have hbound : Cardinal.mk β.ToType ≤ κ := (Cardinal.mk_toType β).trans_le hβ
  have hord (i j : β.ToType) (h : i ≤ j) :
      ∀ᶠ a in (V : Filter (κ.ord.ToType)), fs j a ≤ fs i a :=
    ha i.toOrd j.toOrd (Ordinal.ToType.mk.symm.monotone h)
  have hbelow (i : β.ToType) : ∀ᶠ a in (V : Filter (κ.ord.ToType)),
      fs i a ≤ decodedTail V hκ hcomp code fallback p₀ a := hb i.toOrd
  obtain ⟨q,hq,hf⟩ := DirectTail.directed_diagonal_lb V
    (containsTails_of_completeBelow hκ.le V hcomp hn) hnorm
    (decodedTail V hκ hcomp code fallback p₀) localClosure hbound fs hord hbelow
  refine ⟨encodedTail V hκ hcomp code q,?_ ,?_⟩
  · have h := (encodedTail_order V hκ hcomp code fallback q
      (decodedTail V hκ hcomp code fallback p₀)).2 hq
    rw [encoded_decodedTail] at h
    exact h
  · intro i
    have h := (encodedTail_order V hκ hcomp code fallback q
      (fs (Ordinal.ToType.mk i))).2 (hf (Ordinal.ToType.mk i))
    dsimp only [fs] at h
    have hi : (Ordinal.ToType.mk i).toOrd = i := Ordinal.ToType.mk.symm_apply_apply i
    rw [hi,encoded_decodedTail] at h
    exact h

theorem codedTail_generic (hnorm : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    [Nonempty P] (hP : Cardinal.mk (Shrink.{u} P) ≤ κ)
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ) (p₀ : (TailCarrier V hκ hcomp P restrict))
    (localClosure : ∀ (a : (κ.ord.ToType)) (q : Set.Iio a → Q a),
      (∀ i j, ∃ k, q k ≤ q i ∧ q k ≤ q j) →
      (∀ i, q i ≤ decodedTail V hκ hcomp code fallback p₀ a) →
      ∃ r ≤ decodedTail V hκ hcomp code fallback p₀ a, ∀ i, r ≤ q i) :
    letI : Preorder (TailCarrier V hκ hcomp P restrict) := codedTailPreorder V hκ hcomp code fallback
    ∃ F : Set (TailCarrier V hκ hcomp P restrict), KaragilaYuan.Tail.IsForcingFilter F ∧ p₀ ∈ F ∧
      ∀ D : ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict (Equiv.refl (TailCarrier V hκ hcomp P restrict)) p₀,
        (F ∩ {p : (TailCarrier V hκ hcomp P restrict) | p.val ∈ D.val.val}).Nonempty := by
  let _ : Preorder (TailCarrier V hκ hcomp P restrict) := codedTailPreorder V hκ hcomp code fallback
  exact actual_dense_generic (V := V) (hκ := hκ) (hcomp := hcomp) hnorm hn P
    restrict hP hGCH (Equiv.refl (TailCarrier V hκ hcomp P restrict)) p₀
    (fun β hβ f _ ha hb => codedTail_ordinal_closure V hκ hcomp code fallback hnorm hn p₀ localClosure
      β hβ f (fun _ _ h => ha h) hb)

end ClosedAndGeneric

section Easton

open KYEastonCohen
variable {A : Type u} {Row Col : A → Type u}
variable (height : A → Cardinal.{u}) (cutoffs : Set Ordinal.{u})

variable (code : ∀ a : κ.ord.ToType, DirectTail.EachTail (Row := Row) (Col := Col) height cutoffs a ≃ ↥(coordinateRange P restrict a))
variable (fallback : ∀ a : κ.ord.ToType, DirectTail.EachTail (Row := Row) (Col := Col) height cutoffs a)

/-- Actual dense-meeting generic for the collapsed range of the local
Easton projections, in the M-owned reduced order. Unlike the earlier
bridge, no global lifted-order matching or target closure is a premise.
The coordinate code is a bijection of each real Easton tail with the range
of the specified ground projection. -/
theorem codedEastonTail_generic [Nonempty P] (hP : Cardinal.mk (Shrink.{u} P) ≤ κ)
    (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ)
    (hnorm : PressingDown V)
    (hn : ∀ i : (κ.ord.ToType), ({i} : Set (κ.ord.ToType)) ∉ (V : Filter (κ.ord.ToType)))
    (high : ∀ b, ℵ₀ < height b)
    (reg : ∀ δ ∈ cutoffs, ∃ d : Cardinal.{u}, d.IsRegular ∧ δ = d.ord)
    (p₀ : (TailCarrier V hκ hcomp P restrict)) :
    letI : Preorder (TailCarrier V hκ hcomp P restrict) := codedTailPreorder V hκ hcomp code fallback
    ∃ F : Set (TailCarrier V hκ hcomp P restrict), KaragilaYuan.Tail.IsForcingFilter F ∧ p₀ ∈ F ∧
      ∀ D : ActualDense (V := V) (hκ := hκ) (hcomp := hcomp) P restrict (Equiv.refl (TailCarrier V hκ hcomp P restrict)) p₀,
        (F ∩ {p : (TailCarrier V hκ hcomp P restrict) | p.val ∈ D.val.val}).Nonempty :=
  by
    exact codedTail_generic V hκ hcomp code fallback hnorm hn hP hGCH p₀
      (DirectTail.easton_local_lower height cutoffs high reg
        (decodedTail V hκ hcomp code fallback p₀))

end Easton

#print axioms codedTail_ordinal_closure
#print axioms codedEastonTail_generic

end KaragilaYuan.GroundUltrapower.Actual
