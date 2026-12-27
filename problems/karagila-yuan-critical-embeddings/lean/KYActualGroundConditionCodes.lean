import KYGroundGermClosure
import KYNormalMeasureMahlo
import KYEastonFactorization
import Mathlib.SetTheory.ZFC.VonNeumann

/-! Canonical ground condition codes for the Easton product, and literal
fixation by the normal-measure embedding for all rank-<κ ZF sets. -/
namespace KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open Filter Cardinal Ordinal Order Set
open KaragilaYuan.GroundUltrapower
open KaragilaYuan.MahloStages KaragilaYuan.NormalMeasureMahlo
open scoped ZFSet Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

theorem card_lt_of_rank_lt (hi : κ.IsInaccessible) {x : ZFSet.{u}} (hx : x.rank < κ.ord) :
    x.card < κ := by
  apply (ZFSet.card_mono (ZFSet.subset_vonNeumann_self x)).trans_lt
  rw [ZFSet.card_vonNeumann,← hi.preBeth_ord]
  exact Cardinal.preBeth_lt_preBeth.mpr hx

/-- The ground embedding fixes every literal ZF set of rank below κ,
not only the ordinal codes. -/
theorem const_fixed_of_rank_lt (hi : κ.IsInaccessible) {x : ZFSet.{u}} (hx : x.rank < κ.ord) :
    groundCollapse U hκ hc (Germ.const x) = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    ext z
    rw [mem_groundCollapse]
    constructor
    · rintro ⟨g,hg,hgz⟩
      obtain ⟨f,rfl⟩ := rep U g
      let e := equivShrink.{u} (↑x : Type (u+1))
      let elem (a : Shrink.{u} (↑x : Type (u+1))) : ZFSet.{u} := (e.symm a).val
      have hf : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ b, f a = elem b :=
        ((rel_repr U f (fun _ => x)).mp hg).mono (fun a ha => by
          exact ⟨e ⟨f a,ha⟩,by simp [elem]⟩)
      obtain ⟨b,hb⟩ := eventually_eq_of_small_range U hc (card_lt_of_rank_lt hi hx) f elem hf
      have hval : elem b ∈ x := (e.symm b).property
      have heq : Germ.ofFun f = (Germ.const (elem b) : G U) := Germ.coe_eq.mpr hb
      rw [heq, ih _ hval ((ZFSet.rank_lt_of_mem hval).trans hx)] at hgz
      exact hgz ▸ hval
    · intro hz
      refine ⟨Germ.const z,(rel_repr U (fun _ => z) (fun _ => x)).mpr
        (Eventually.of_forall (fun _ => hz)), ?_⟩
      exact ih _ hz ((ZFSet.rank_lt_of_mem hz).trans hx)


private noncomputable def stageEmbedding (κ : Cardinal.{u}) :
    ↥(activeStages κ) ↪ κ.ord.ToType where
  toFun a := Ordinal.ToType.mk ⟨a.val.ord, Cardinal.ord_lt_ord.mpr a.property.1⟩
  inj' _a _b h := Subtype.ext (Cardinal.ord_injective
    (congrArg Subtype.val (Ordinal.ToType.mk.injective h)))

noncomputable instance activeStageSmall (κ : Cardinal.{u}) : Small.{u} ↥(activeStages κ) :=
  small_of_injective (stageEmbedding κ).injective

abbrev Active (κ : Cardinal.{u}) := Shrink.{u} ↥(activeStages κ)

noncomputable def stageCard {κ : Cardinal.{u}} (a : Active κ) : Cardinal.{u} :=
  ((equivShrink.{u} ↥(activeStages κ)).symm a).val

theorem stageCard_mem {κ : Cardinal.{u}} (a : Active κ) : stageCard a ∈ activeStages κ :=
  ((equivShrink.{u} ↥(activeStages κ)).symm a).property

abbrev LocalIx {κ : Cardinal.{u}} (a : Active κ) := (Order.succ (stageCard a)).ord.ToType

abbrev GroundCondition (κ : Cardinal.{u}) :=
  KYEastonCohen.EastonCondition (A := Active κ) (fun a => LocalIx a) (fun a => LocalIx a)
    (fun a => Order.succ (stageCard a)) (fun a => (stageCard a).ord) (KYEastonCohen.regularCutoffsThrough κ)

noncomputable def bitOrd (b : Bool) : Ordinal.{u} := if b then 1 else 0

/-- A partial-bit assignment is coded as a set of flat tagged tuples. -/
noncomputable def tupleCode {κ : Cardinal.{u}} (a : Active κ) (n : ℕ) (i d : LocalIx a)
    (b : Bool) : ZFSet.{u} :=
  ZFSet.pair (stageCard a).ord.toZFSet (ZFSet.pair (n : Ordinal.{u}).toZFSet
    (ZFSet.pair i.toOrd.val.toZFSet (ZFSet.pair d.toOrd.val.toZFSet (bitOrd b).toZFSet)))

private abbrev Assigned (p : GroundCondition κ) :=
  {e : Σ a : Active κ, KYLocalCohen.Key (LocalIx a) (LocalIx a) × Bool //
    (p.localCondition e.1).1 e.2.1 = some e.2.2}

noncomputable def conditionCode (p : GroundCondition κ) : ZFSet.{u} :=
  ZFSet.range (fun e : Assigned p =>
    tupleCode e.val.1 e.val.2.1.1 e.val.2.1.2.1 e.val.2.1.2.2 e.val.2.2)

theorem mem_conditionCode {p : GroundCondition κ} {x : ZFSet.{u}} :
    x ∈ conditionCode p ↔
      ∃ (a : Active κ) (n : ℕ) (i d : LocalIx a) (b : Bool),
        (p.localCondition a).1 (n,i,d) = some b ∧ tupleCode a n i d b = x := by
  rw [conditionCode,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a,⟨⟨n,i,d⟩,b⟩⟩,he⟩,rfl⟩
    exact ⟨a,n,i,d,b,he,rfl⟩
  · rintro ⟨a,n,i,d,b,hv,rfl⟩
    exact ⟨⟨⟨a,(n,i,d),b⟩,hv⟩,rfl⟩

theorem stageCard_injective : Function.Injective (stageCard (κ := κ)) := by
  intro a b h
  apply (equivShrink.{u} ↥(activeStages κ)).symm.injective
  exact Subtype.ext h

theorem tupleCode_stage {a a' : Active κ} {n n' : ℕ} {i d : LocalIx a} {i' d' : LocalIx a'}
    {b b' : Bool} (h : tupleCode a n i d b = tupleCode a' n' i' d' b') : a = a' := by
  exact stageCard_injective (Cardinal.ord_injective (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp h).1))

private theorem bitOrd_injective : Function.Injective (bitOrd : Bool → Ordinal.{u}) := by
  intro x y h
  cases x <;> cases y <;> simp_all [bitOrd]

theorem tupleCode_body {a : Active κ} {n n' : ℕ} {i d i' d' : LocalIx a} {b b' : Bool}
    (h : tupleCode a n i d b = tupleCode a n' i' d' b') :
    n = n' ∧ i = i' ∧ d = d' ∧ b = b' := by
  obtain ⟨hn,hp⟩ := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp h).2
  obtain ⟨hi,hp⟩ := ZFSet.pair_inj.mp hp
  obtain ⟨hd,hb⟩ := ZFSet.pair_inj.mp hp
  refine ⟨?_,Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective hi)),
    Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective hd)),
    bitOrd_injective (Ordinal.toZFSet_injective hb)⟩
  exact Nat.cast_inj.mp (Ordinal.toZFSet_injective hn)

/-- Extension corresponds to reverse inclusion of the literal condition codes. -/
theorem extends_iff_code_subset {p q : GroundCondition κ} :
    KYEastonCohen.Extends q p ↔ conditionCode p ⊆ conditionCode q := by
  constructor
  · intro h x hx
    obtain ⟨a,n,i,d,b,he,rfl⟩ := mem_conditionCode.mp hx
    exact mem_conditionCode.mpr ⟨a,n,i,d,b,h a he,rfl⟩
  · intro h a x b hx
    obtain ⟨n,i,d⟩ := x
    have hmem : tupleCode a n i d b ∈ conditionCode q :=
      h (mem_conditionCode.mpr ⟨a,n,i,d,b,hx,rfl⟩)
    obtain ⟨a',n',i',d',b',hbits,heq⟩ := mem_conditionCode.mp hmem
    have ha' := tupleCode_stage heq
    subst a'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tupleCode_body heq
    exact hbits

theorem conditionCode_injective : Function.Injective (conditionCode (κ := κ)) := by
  intro p q h
  have hpq : KYEastonCohen.Extends q p := extends_iff_code_subset.mpr (h ▸ subset_rfl)
  have hqp : KYEastonCohen.Extends p q := extends_iff_code_subset.mpr (h.symm ▸ subset_rfl)
  apply KYEastonCohen.EastonCondition.ext
  funext a
  apply Subtype.ext
  funext x
  cases hp : (p.localCondition a).1 x with
  | none =>
    cases hq : (q.localCondition a).1 x with
    | none => rfl
    | some b => have hn := hqp a hq; rw [hp] at hn; contradiction
  | some b => exact (hpq a hp).symm

private theorem pair_rank_le {x y : ZFSet.{u}} {r : Ordinal.{u}}
    (hx : x.rank ≤ r) (hy : y.rank ≤ r) :
    (ZFSet.pair x y).rank ≤ Order.succ (Order.succ r) := by
  unfold ZFSet.pair
  rw [ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_le (Order.succ_le_succ (Order.succ_le_succ hx))
    (Order.succ_le_succ (max_le (Order.succ_le_succ hx) (Order.succ_le_succ hy)))

private theorem seq_rank_le {κ : Cardinal.{u}} {a : Active κ}
    (n : ℕ) (i d : LocalIx a) (bit : Bool) (r : Ordinal.{u})
    (ha : (stageCard a).ord ≤ r) (hn : (n : Ordinal.{u}) ≤ r)
    (hi : i.toOrd.val ≤ r) (hd : d.toOrd.val ≤ r) (hb : bitOrd bit ≤ r) :
    (tupleCode a n i d bit).rank ≤ (Order.succ^[8]) r := by
  let s := Order.succ (Order.succ r)
  let t := Order.succ (Order.succ s)
  let v := Order.succ (Order.succ t)
  have hrs : r ≤ s := (Order.le_succ r).trans (Order.le_succ (Order.succ r))
  have hst : s ≤ t := (Order.le_succ s).trans (Order.le_succ (Order.succ s))
  have htv : t ≤ v := (Order.le_succ t).trans (Order.le_succ (Order.succ t))
  have h₁ : (ZFSet.pair d.toOrd.val.toZFSet (bitOrd bit).toZFSet).rank ≤ s :=
    pair_rank_le (by simpa using hd) (by simpa using hb)
  have h₂ : _ ≤ t := pair_rank_le
    (show i.toOrd.val.toZFSet.rank ≤ s from (Ordinal.rank_toZFSet _).trans_le (hi.trans hrs)) h₁
  have h₃ : _ ≤ v := pair_rank_le
    (show (n : Ordinal.{u}).toZFSet.rank ≤ t from
      (Ordinal.rank_toZFSet _).trans_le ((hn.trans hrs).trans hst)) h₂
  change (tupleCode a n i d bit).rank ≤ Order.succ (Order.succ v)
  exact pair_rank_le (show (stageCard a).ord.toZFSet.rank ≤ v from
    (Ordinal.rank_toZFSet _).trans_le (((ha.trans hrs).trans hst).trans htv)) h₃

private theorem iter_succ_lt {β γ : Ordinal.{u}} (hγ : IsSuccLimit γ) (hβ : β < γ)
    (n : ℕ) : (Order.succ^[n]) β < γ := by
  induction n with
  | zero => exact hβ
  | succ n ih => rw [Function.iterate_succ_apply']; exact hγ.succ_lt ih


noncomputable def Envelope (β : Ordinal.{u}) : Ordinal.{u} :=
  max β (max (Order.succ β.card).ord (ω : Ordinal.{u}))

theorem envelope_lt (hi : κ.IsInaccessible) {β : Ordinal.{u}} (hb : β < κ.ord) :
    Envelope β < κ.ord := by
  have hsucc : (Order.succ β.card).ord < κ.ord :=
    Cardinal.ord_lt_ord.mpr (hi.isSuccLimit.succ_lt (Cardinal.lt_ord.mp hb))
  have hω : (ω : Ordinal.{u}) < κ.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_lt_ord.mpr hi.aleph0_lt
  exact max_lt hb (max_lt hsucc hω)

theorem conditionCode_rank_le_of_active_bound (p : GroundCondition κ) (β : Ordinal.{u})
    (hbound : ∀ a ∈ KYEastonCohen.activeSupport p.localCondition, (stageCard a).ord ≤ β) :
    (conditionCode p).rank ≤ (Order.succ^[9]) (Envelope β) := by
  let r := Envelope β
  rw [ZFSet.rank_le_iff]
  intro x hx
  obtain ⟨a,n,i,d,b,hbit,rfl⟩ := mem_conditionCode.mp hx
  have ha : (stageCard a).ord ≤ β := hbound a ⟨(n,i,d),b,hbit⟩
  have hCard : stageCard a ≤ β.card := by simpa using Ordinal.card_le_card ha
  have hLoc : (Order.succ (stageCard a)).ord ≤ r :=
    (Cardinal.ord_le_ord.mpr (Order.succ_le_succ hCard)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hωr : (ω : Ordinal.{u}) ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hbr : bitOrd b ≤ r := (show bitOrd b ≤ (ω : Ordinal.{u}) by
    cases b
    · simp [bitOrd]
    · simpa [bitOrd] using (show ((1 : ℕ) : Ordinal.{u}) ≤ ω from (Ordinal.natCast_lt_omega0 1).le)).trans hωr
  have ht := seq_rank_le n i d b r (ha.trans (le_max_left _ _))
    ((Ordinal.natCast_lt_omega0 n).le.trans hωr)
    ((i.toOrd.property : i.toOrd.val < (Order.succ (stageCard a)).ord).le.trans hLoc)
    ((d.toOrd.property : d.toOrd.val < (Order.succ (stageCard a)).ord).le.trans hLoc) hbr
  rw [Function.iterate_succ_apply']
  exact lt_succ_of_le ht

/-- Any ground Easton condition has a uniform strict rank bound below κ, using
boundedness at the κ cutoff and the actual local successor-cardinal bit indices. -/
theorem conditionCode_rank_lt (hi : κ.IsInaccessible) (p : GroundCondition κ) :
    (conditionCode p).rank < κ.ord := by
  have hCut : κ.ord ∈ KYEastonCohen.regularCutoffsThrough κ := ⟨κ,hi.isRegular,le_rfl,rfl⟩
  obtain ⟨β,hβ,hbound⟩ := p.bounded κ.ord hCut
  refine (conditionCode_rank_le_of_active_bound p β (fun a ha => ?_)).trans_lt
    (iter_succ_lt (Cardinal.isSuccLimit_ord hi.aleph0_lt.le) (envelope_lt hi hβ) 9)
  exact hbound ha (Cardinal.ord_lt_ord.mpr (stageCard_mem a).1)

/-- The actual ground forcing set under the chosen canonical coding. -/
noncomputable def forcingCode (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (conditionCode (κ := κ))

/-- The ground condition embeds as exactly the same set code in j(P). -/
theorem ground_condition_literally_fixed (nonnull :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (p : GroundCondition κ) :
    groundCollapse U hκ hc (Germ.const (conditionCode p)) = conditionCode p ∧
      conditionCode p ∈ groundCollapse U hκ hc (Germ.const (forcingCode κ)) := by
  have hi := inaccessible_of_complete_nonprincipal U hκ hc nonnull
  have hfix := const_fixed_of_rank_lt U hκ hc hi (conditionCode_rank_lt hi p)
  refine ⟨hfix,?_⟩
  rw [← hfix,groundCollapse_mem]
  exact (rel_repr U _ _).mpr (Eventually.of_forall (fun _ => by rw [forcingCode]; exact ZFSet.mem_range.mpr ⟨p,rfl⟩))

#print axioms const_fixed_of_rank_lt
#print axioms conditionCode_rank_lt
#print axioms extends_iff_code_subset
#print axioms conditionCode_injective
#print axioms ground_condition_literally_fixed

end KaragilaYuan.GroundUltrapower.Actual.GroundConditions
