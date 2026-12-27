import KYGroundUltrapowerCoding
import KYClosedDecision
import KYEastonFactorization

/-! Diagonal lower bounds in the actual coordinate tail ultrapower.
The local tail at α is only required to close families indexed below α;
normality promotes those lower bounds to all ground κ-short chains. -/
namespace KaragilaYuan.GroundUltrapower.DirectTail

open Filter Cardinal Ordinal Set
open scoped Classical

universe u v
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
local notation "I" => κ.ord.ToType

/-- Full diagonal intersection from pressing down, in the exact
Mathlib index type used by the normal measure. -/
theorem eventually_diagonal (normal : PressingDown U) (R : I → I → Prop)
    (large : ∀ i, ∀ᶠ a in (U : Filter I), R i a) :
    ∀ᶠ a in (U : Filter I), ∀ i < a, R i a := by
  by_contra h
  have hbad : ∀ᶠ a in (U : Filter I), ∃ i < a, ¬ R i a := by
    filter_upwards [U.eventually_not.2 h] with a hba
    by_contra he
    apply hba
    intro i hi
    by_contra hR
    exact he ⟨i,hi,hR⟩
  obtain ⟨a₀,_⟩ := Filter.nonempty_of_mem hbad
  let f (a : I) : I := if h : ∃ i < a, ¬ R i a then h.choose else a₀
  have hf : ∀ᶠ a in (U : Filter I), f a < a ∧ ¬ R (f a) a := by
    filter_upwards [hbad] with a ha
    have ef : f a = ha.choose := dite_eq_left ha
    exact ef.symm ▸ ha.choose_spec
  obtain ⟨j,hj⟩ := normal f (hf.mono (fun _ h => h.1))
  have hfalse : ∀ᶠ a in (U : Filter I), False := by
    filter_upwards [hf,hj,large j] with a ha h' hR
    exact (h' ▸ ha.2) hR
  exact Filter.eventually_const.1 hfalse

theorem eventually_diagonal_pair (normal : PressingDown U) (R : I → I → I → Prop)
    (large : ∀ i j, ∀ᶠ a in (U : Filter I), R i j a) :
    ∀ᶠ a in (U : Filter I), ∀ i < a, ∀ j < a, R i j a :=
  eventually_diagonal U normal _ (fun i => eventually_diagonal U normal _ (large i))

/-- For a any (dependent) coordinate tail order. The local lower-bound
assumption is for directed families of α-index size, not for κ-size families.
The external enumeration need not preserve the chain's indexing order. -/
theorem directed_diagonal_lb (tails : ContainsTails U) (normal : PressingDown U)
    {P : I → Type v} [∀ a, Preorder (P a)] (base : ∀ a, P a)
    (localClosure : ∀ (a : I) (q : Set.Iio a → P a),
      (∀ i j, ∃ k, q k ≤ q i ∧ q k ≤ q j) →
      (∀ i, q i ≤ base a) → ∃ r ≤ base a, ∀ i, r ≤ q i)
    {J : Type u} [LinearOrder J] (hJ : Cardinal.mk J ≤ κ)
    (f : J → ∀ a, P a)
    (order : ∀ i j, i ≤ j → ∀ᶠ a in (U : Filter I), f j a ≤ f i a)
    (below : ∀ i, ∀ᶠ a in (U : Filter I), f i a ≤ base a) :
    ∃ r : ∀ a, P a, (∀ᶠ a in (U : Filter I), r a ≤ base a) ∧
      ∀ i, ∀ᶠ a in (U : Filter I), r a ≤ f i a := by
  by_cases hJ0 : Nonempty J
  · have card : Cardinal.mk J ≤ Cardinal.mk I := hJ.trans_eq (Cardinal.mk_ord_toType κ).symm
    obtain ⟨doc,hdoc⟩ := KYClosedDecision.exists_ground_cover card
    have coherent : ∀ᶠ a in (U : Filter I),
        ∀ i < a, ∀ j < a, doc i ≤ doc j → f (doc j) a ≤ f (doc i) a := by
      apply eventually_diagonal_pair U normal
      intro i j
      by_cases h : doc i ≤ doc j
      · exact (order (doc i) (doc j) h).mono (fun _ h' _ => h')
      · exact Eventually.of_forall (fun _ hg => (h hg).elim)
    have low : ∀ᶠ a in (U : Filter I), ∀ i < a, f (doc i) a ≤ base a :=
      eventually_diagonal U normal _ (fun i => below (doc i))
    let Good (a : I) := (∀ i < a, ∀ j < a, doc i ≤ doc j → f (doc j) a ≤ f (doc i) a) ∧
      (∀ i < a, f (doc i) a ≤ base a)
    have hQ (a : I) (ha : Good a) :
        ∃ r : P a, r ≤ base a ∧ ∀ i < a, r ≤ f (doc i) a := by
      let q (i : Set.Iio a) := f (doc i.val) a
      have qdir (i j : Set.Iio a) : ∃ k, q k ≤ q i ∧ q k ≤ q j := by
        rcases le_total (doc i.val) (doc j.val) with ht | ht
        · exact ⟨j,ha.1 i.val i.property j.val j.property ht,le_rfl⟩
        · exact ⟨i,le_rfl,ha.1 j.val j.property i.val i.property ht⟩
      obtain ⟨r,hr,hl⟩ := localClosure a q qdir (fun i => ha.2 i.val i.property)
      exact ⟨r,hr,fun i hi => hl ⟨i,hi⟩⟩
    let r (a : I) : P a := if h : Good a then (hQ a h).choose else base a
    refine ⟨r,Eventually.of_forall (fun a => ?_),fun i => ?_⟩
    · by_cases h : Good a
      · exact (show r a = _ from dite_eq_left h).symm ▸ (hQ a h).choose_spec.1
      · rw [show r a = base a from dite_eq_right h]
    · obtain ⟨j,rfl⟩ := hdoc i
      filter_upwards [coherent,low,tails j] with a ha hb hj
      have h : Good a := ⟨ha,hb⟩
      exact (show r a = _ from dite_eq_left h).symm ▸ (hQ a h).choose_spec.2 j hj
  · exact ⟨base,Eventually.of_forall (fun _ => le_rfl),fun i => (hJ0 ⟨i⟩).elim⟩

#print axioms eventually_diagonal
#print axioms directed_diagonal_lb


section Easton

open KYEastonCohen
variable {A : Type u} {Row Col : A → Type u}
variable (height : A → Cardinal.{u}) (cutoffs : Set Ordinal.{u})

abbrev EachTail (a : I) :=
  TailCondition Row Col (fun b => Order.succ (height b))
    (fun b => (height b).ord) cutoffs a.toOrd.val

theorem lowerIndex_card (a : I) :
    Cardinal.mk (Set.Iio a) ≤ a.toOrd.val.card := by
  let down (b : Set.Iio a) : (a.toOrd.val).ToType :=
    Ordinal.ToType.mk ⟨b.val.toOrd.val,Ordinal.ToType.mk.symm.strictMono b.property⟩
  have inj : Function.Injective down := by
    intro b d he
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simpa only [down,Ordinal.ToType.mk.symm_apply_apply] using
      (congrArg (fun z : (a.toOrd.val).ToType => z.toOrd.val) he)
  rw [← Cardinal.mk_toType]
  exact Cardinal.mk_le_of_injective inj

/-- Local directed union closes all families indexed below α at the
actual typed Easton tail above α; this is proved, not supplied. -/
theorem easton_local_lower
    (high : ∀ b, ℵ₀ < height b)
    (reg : ∀ δ ∈ cutoffs, ∃ d : Cardinal.{u}, d.IsRegular ∧ δ = d.ord)
    (base : ∀ a : I, EachTail (Row := Row) (Col := Col) height cutoffs a)
    (a : I) (q : Set.Iio a → EachTail (Row := Row) (Col := Col) height cutoffs a)
    (hdir : ∀ i j, ∃ k, q k ≤ q i ∧ q k ≤ q j)
    (hb : ∀ i, q i ≤ base a) :
    ∃ r ≤ base a, ∀ i, r ≤ q i := by
  by_cases h : Nonempty (Set.Iio a)
  · let k := max ℵ₀ a.toOrd.val.card
    have hcard : Cardinal.mk (Set.Iio a) ≤ k := (lowerIndex_card a).trans (le_max_right _ _)
    have hk : ℵ₀ ≤ k := le_max_left _ _
    let B := TailIndex (fun b => (height b).ord) a.toOrd.val
    have hB (b : B) : k < height b.val :=
      max_lt (high b.val) (Cardinal.lt_ord.1 b.property)
    obtain ⟨r,hr,_,_⟩ := exists_easton_tail_union (A := B)
      (cutoffs := tailCutoffs cutoffs a.toOrd.val) (fun b => height b.val) hk hB
      (fun δ hδ => reg δ hδ.1) hcard q hdir
    obtain ⟨i⟩ := h
    exact ⟨r,(fun b => KYLocalCohen.Extends.trans (hr i b) (hb i b)),hr⟩
  · exact ⟨base a,le_rfl,fun i => (h ⟨i⟩).elim⟩

/-- Direct κ-short closure through the actual local Easton tails.
No external tail-order identification, set closure, or Replacement
premise is needed here; it is the coordinatewise reduced-order statement. -/
theorem easton_direct_diagonal_lb (tails : ContainsTails U) (normal : PressingDown U)
    (high : ∀ b, ℵ₀ < height b)
    (reg : ∀ δ ∈ cutoffs, ∃ d : Cardinal.{u}, d.IsRegular ∧ δ = d.ord)
    (base : ∀ a : I, EachTail (Row := Row) (Col := Col) height cutoffs a)
    {J : Type u} [LinearOrder J] (hJ : Cardinal.mk J ≤ κ)
    (f : J → ∀ a : I, EachTail (Row := Row) (Col := Col) height cutoffs a)
    (order : ∀ i j, i ≤ j → ∀ᶠ a in (U : Filter I), f j a ≤ f i a)
    (below : ∀ i, ∀ᶠ a in (U : Filter I), f i a ≤ base a) :
    ∃ r : ∀ a : I, EachTail (Row := Row) (Col := Col) height cutoffs a,
      (∀ᶠ a in (U : Filter I), r a ≤ base a) ∧
      ∀ i, ∀ᶠ a in (U : Filter I), r a ≤ f i a :=
  directed_diagonal_lb U tails normal base (easton_local_lower height cutoffs high reg base)
    hJ f order below

end Easton

#print axioms easton_local_lower
#print axioms easton_direct_diagonal_lb

end KaragilaYuan.GroundUltrapower.DirectTail
