import KYActualGroundConditionCodes
import KYGroundGermClosure

/-! Ground Easton conditions restricted at variable ordinal cutoffs. Normality
freezes the entire bounded low-code part, rather than merely each fixed bit.
The key uniform bound is obtained before taking the ultrapower. -/
namespace KaragilaYuan.GroundUltrapower.Actual.GroundConditionCut
open Cardinal Ordinal Order Filter Set
open KaragilaYuan.GroundUltrapower
open KaragilaYuan.MahloStages KaragilaYuan.NormalMeasureMahlo
open GroundConditions
open scoped ZFSet Classical

universe u
variable {κ : Cardinal.{u}}

private def emptyLocal (a : Active κ) :
    KYLocalCohen.Condition (Order.succ (stageCard a)) (LocalIx a) (LocalIx a) := by
  refine ⟨fun _ => none,?_⟩
  have he : KYLocalCohen.support (fun _ : KYLocalCohen.Key (LocalIx a) (LocalIx a) => none) =
      ∅ := by ext x; simp [KYLocalCohen.support]
  rw [KYLocalCohen.Small,he]
  simp

/-- Literal restriction of a condition to an arbitrary subset of its coordinates. -/
noncomputable def restrictWhere (keep : Active κ → Prop) (p : GroundCondition κ) :
    GroundCondition κ := by
  let g : KYEastonCohen.LocalFamily (fun a : Active κ => LocalIx a) (fun a => LocalIx a)
      (fun a => Order.succ (stageCard a)) :=
    fun a => if keep a then p.localCondition a else emptyLocal a
  refine ⟨g,p.bounded.mono ?_⟩
  intro a ha
  by_cases h : keep a
  · simpa [KYEastonCohen.activeSupport,g,h] using ha
  · obtain ⟨x,b,hx⟩ := ha
    simp [g,h,emptyLocal] at hx

theorem restrict_local_true (keep : Active κ → Prop) (p : GroundCondition κ)
    {a : Active κ} (ha : keep a) :
    (restrictWhere keep p).localCondition a = p.localCondition a := by simp [restrictWhere,ha]

theorem restrict_local_false (keep : Active κ → Prop) (p : GroundCondition κ)
    {a : Active κ} (ha : ¬ keep a) :
    ((restrictWhere keep p).localCondition a).1 = fun _ => none := by
  simp [restrictWhere,ha,emptyLocal]

theorem restrict_active_iff (keep : Active κ → Prop) (p : GroundCondition κ) (a : Active κ) :
    a ∈ KYEastonCohen.activeSupport (restrictWhere keep p).localCondition ↔
      a ∈ KYEastonCohen.activeSupport p.localCondition ∧ keep a := by
  by_cases ha : keep a
  · simp [KYEastonCohen.activeSupport,restrict_local_true keep p ha,ha]
  · simp [KYEastonCohen.activeSupport,restrict_local_false keep p ha,ha]

noncomputable def below (β : Ordinal.{u}) (p : GroundCondition κ) : GroundCondition κ :=
  restrictWhere (fun a => (stageCard a).ord < β) p

def StageBelow (k x : ZFSet.{u}) : Prop :=
  ∃ a ∈ k, ∃ r, x = ZFSet.pair a r

theorem stageBelow_tuple (β : Ordinal.{u}) (a : Active κ) (n : ℕ) (i d : LocalIx a) (b : Bool) :
    StageBelow β.toZFSet (tupleCode a n i d b) ↔ (stageCard a).ord < β := by
  constructor
  · rintro ⟨x,hx,r,he⟩
    have hh : (stageCard a).ord.toZFSet = x := (ZFSet.pair_inj.mp he).1
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp (hh.symm ▸ hx)
  · intro ha
    exact ⟨(stageCard a).ord.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,_,rfl⟩

theorem code_below_eq_sep (β : Ordinal.{u}) (p : GroundCondition κ) :
    conditionCode (below β p) = ZFSet.sep (StageBelow β.toZFSet) (conditionCode p) := by
  ext x
  rw [ZFSet.mem_sep]
  constructor
  · intro hx
    obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
    have ha := (restrict_active_iff (fun a => (stageCard a).ord < β) p a).mp ⟨(n,i,d),b,hb⟩
    refine ⟨mem_conditionCode.mpr ⟨a,n,i,d,b,?_ ,rfl⟩,(stageBelow_tuple β a n i d b).mpr ha.2⟩
    rwa [below,restrict_local_true _ _ ha.2] at hb
  · rintro ⟨hx,hs⟩
    obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
    have h := (stageBelow_tuple β a n i d b).mp hs
    refine mem_conditionCode.mpr ⟨a,n,i,d,b,?_,rfl⟩
    rwa [below,restrict_local_true _ _ h]

variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

private def TailBound (β : Ordinal.{u}) (p : GroundCondition κ) (r : Ordinal.{u}) : Prop :=
  ∀ a ∈ KYEastonCohen.activeSupport (below β p).localCondition, (stageCard a).ord ≤ r

include hκ hc in
/-- Normalize the index-dependent bounds before coding the ground low factor. -/
theorem eventually_uniform_bound_below (nonnull :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (p : κ.ord.ToType → GroundCondition κ) :
    ∃ b : κ.ord.ToType, ∀ᶠ a in (U : Filter (κ.ord.ToType)),
      TailBound a.toOrd.val (p a) b.toOrd.val := by
  have hi := inaccessibleStages_mem U hκ hc nonnull normal
  let Good (a : κ.ord.ToType) (b : κ.ord.ToType) := b < a ∧ TailBound a.toOrd.val (p a) b.toOrd.val
  have hGood : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ b, Good a b := by
    filter_upwards [hi] with a ha
    obtain ⟨μ,hμ,he⟩ := ha
    have hCut : a.toOrd.val ∈ KYEastonCohen.regularCutoffsThrough κ := by
      refine ⟨μ,hμ.isRegular,?_,he⟩
      exact (Cardinal.ord_lt_ord.mp (he ▸ a.toOrd.property)).le
    obtain ⟨β,hβ,hbound⟩ := (p a).bounded a.toOrd.val hCut
    let b : κ.ord.ToType := Ordinal.ToType.mk ⟨β,hβ.trans a.toOrd.property⟩
    have hb : b.toOrd.val = β := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    refine ⟨b,Ordinal.ToType.mk.symm.lt_iff_lt.mp ?_,?_⟩
    · change b.toOrd.val < a.toOrd.val
      rwa [hb]
    · intro c hc
      obtain ⟨hc₁,hc₂⟩ := (restrict_active_iff (fun c => (stageCard c).ord < a.toOrd.val) (p a) c).mp hc
      rw [hb]
      exact hbound hc₁ hc₂
  let f (a : κ.ord.ToType) := if h : ∃ b, Good a b then h.choose else a
  have hf : ∀ᶠ a in (U : Filter (κ.ord.ToType)), Good a (f a) := by
    filter_upwards [hGood] with a ha
    unfold f
    rw [dite_eq_left ha]
    exact ha.choose_spec
  obtain ⟨b,hb⟩ := normal f (hf.mono (fun _ ha => ha.1))
  exact ⟨b,(hf.and hb).mono (fun _ ha => ha.2 ▸ ha.1.2)⟩

include hκ hc in
/-- The whole below-index condition code is eventually one ground condition code. -/
theorem eventually_const_below_code (nonnull :
    ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (p : κ.ord.ToType → GroundCondition κ) :
    ∃ q : GroundCondition κ, ∀ᶠ a in (U : Filter (κ.ord.ToType)),
      conditionCode (below a.toOrd.val (p a)) = conditionCode q := by
  obtain ⟨b,hb⟩ := eventually_uniform_bound_below U hκ hc nonnull normal p
  have hi := inaccessible_of_complete_nonprincipal U hκ hc nonnull
  let γ := (Order.succ^[10]) (Envelope b.toOrd.val)
  have hiγ : γ < κ.ord := by
    have hβ := envelope_lt hi b.toOrd.property
    have hil (n : ℕ) : (Order.succ^[n]) (Envelope b.toOrd.val) < κ.ord := by
      induction n with
      | zero => exact hβ
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (Cardinal.isSuccLimit_ord hκ.le).succ_lt ih
    exact hil 10
  let X := ZFSet.vonNeumann γ
  let e := equivShrink.{u} (↑X : Type (u+1))
  let r (k : Shrink.{u} (↑X : Type (u+1))) : ZFSet.{u} := (e.symm k).val
  let f (a : κ.ord.ToType) := conditionCode (below a.toOrd.val (p a))
  have hcard : #(Shrink.{u} (↑X : Type (u+1))) < κ :=
    card_lt_of_rank_lt hi ((ZFSet.rank_vonNeumann γ).trans_lt hiγ)
  have hrange : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ k, f a = r k := by
    filter_upwards [hb] with a ha
    have hle := conditionCode_rank_le_of_active_bound (below a.toOrd.val (p a)) b.toOrd.val ha
    have hlt : (f a).rank < γ := by
      change (f a).rank < (Order.succ^[10]) (Envelope b.toOrd.val)
      rw [show (10 : ℕ) = Nat.succ 9 from rfl,Function.iterate_succ_apply']
      exact lt_succ_of_le hle
    have hm : f a ∈ X := ZFSet.mem_vonNeumann.mpr hlt
    exact ⟨e ⟨f a,hm⟩,by simp [r]⟩
  obtain ⟨k,hk⟩ := eventually_eq_of_small_range U hc hcard f r hrange
  obtain ⟨a,ha⟩ := hk.exists
  exact ⟨below a.toOrd.val (p a),hk.mono (fun _ he => he.trans ha.symm)⟩

private theorem pair_components_in_range {a b : ZFSet.{u}}
    (hab : ZFSet.pair a b ∈ Set.range (groundCollapse U hκ hc)) :
    a ∈ Set.range (groundCollapse U hκ hc) ∧ b ∈ Set.range (groundCollapse U hκ hc) := by
  have hpair : ({a,b} : ZFSet.{u}) ∈ ZFSet.pair a b := ZFSet.mem_pair.mpr (.inr rfl)
  have hsmall := groundCollapse_transitive U hκ hc hpair hab
  exact ⟨groundCollapse_transitive U hκ hc (ZFSet.mem_pair.mpr (.inl rfl)) hsmall,
    groundCollapse_transitive U hκ hc (ZFSet.mem_pair.mpr (.inr rfl)) hsmall⟩

/-- Transfer the existential stage-below relation across the actual collapse.
The stage parameter is the critical seed, not constant κ. -/
theorem collapse_stageBelow_iff
    (tails : ContainsTails U) (normal : PressingDown U) (i₀ : κ.ord.ToType)
    (f : κ.ord.ToType → ZFSet.{u}) :
    StageBelow κ.ord.toZFSet (groundCollapse U hκ hc (Germ.ofFun f)) ↔
      ∀ᶠ a in (U : Filter (κ.ord.ToType)), StageBelow a.toOrd.val.toZFSet (f a) := by
  constructor
  · rintro ⟨s,hs,r,heq⟩
    have hp : ZFSet.pair s r ∈ Set.range (groundCollapse U hκ hc) := ⟨Germ.ofFun f,heq⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := pair_components_in_range U hκ hc hp
    obtain ⟨a,rfl⟩ := rep U a
    obtain ⟨b,rfl⟩ := rep U b
    have hlt : Rel U (Germ.ofFun a) (ordinalSeed U) := by
      rw [← groundCollapse_mem U hκ hc,groundCollapse_seed U hκ hc tails normal i₀,ha]
      exact hs
    have hp' : groundCollapse U hκ hc (Germ.ofFun f) =
        groundCollapse U hκ hc (Germ.ofFun (fun i => ZFSet.pair (a i) (b i))) := by
      rw [groundCollapse_pair,ha,hb]
      exact heq
    have hbits := Germ.coe_eq.mp (groundCollapse_injective U hκ hc hp')
    filter_upwards [(rel_repr U a _).mp hlt,hbits] with i hi he
    exact ⟨a i,hi,b i,he⟩
  · intro h
    let has (i : κ.ord.ToType) (q : ZFSet.{u} × ZFSet.{u}) :=
      q.1 ∈ i.toOrd.val.toZFSet ∧ f i = ZFSet.pair q.1 q.2
    let q (i : κ.ord.ToType) := if h : ∃ p, has i p then h.choose else (∅,∅)
    have hq : ∀ᶠ i in (U : Filter (κ.ord.ToType)), has i (q i) := by
      filter_upwards [h] with i hi
      obtain ⟨s,hs,r,he⟩ := hi
      have hp : ∃ p, has i p := ⟨(s,r),hs,he⟩
      unfold q
      rw [dite_eq_left hp]
      exact hp.choose_spec
    let l (i : κ.ord.ToType) := (q i).1
    let r (i : κ.ord.ToType) := (q i).2
    refine ⟨groundCollapse U hκ hc (Germ.ofFun l),?_,
      groundCollapse U hκ hc (Germ.ofFun r),?_⟩
    · rw [← groundCollapse_seed U hκ hc tails normal i₀,groundCollapse_mem]
      exact (rel_repr U l _).mpr (hq.mono (fun _ hp => hp.1))
    · rw [← groundCollapse_pair]
      exact congrArg (groundCollapse U hκ hc) (Germ.coe_eq.mpr (hq.mono (fun _ hp => hp.2)))

/-- The below-κ restriction of a collapsed Easton code is the collapse
of the varying below-index restrictions of its ground representatives. -/
theorem collapse_below_code_eq (tails : ContainsTails U) (normal : PressingDown U)
    (i₀ : κ.ord.ToType) (p : κ.ord.ToType → GroundCondition κ) :
    groundCollapse U hκ hc (Germ.ofFun (fun a => conditionCode (below a.toOrd.val (p a)))) =
      ZFSet.sep (StageBelow κ.ord.toZFSet)
        (groundCollapse U hκ hc (Germ.ofFun (fun a => conditionCode (p a)))) := by
  ext x
  rw [mem_groundCollapse,ZFSet.mem_sep]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨f,rfl⟩ := rep U g
    have hr := ((rel_repr U f _).mp hg).mono (fun a h => by
      rw [code_below_eq_sep] at h
      exact ZFSet.mem_sep.mp h)
    exact ⟨(groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f _).mpr
      (hr.mono (fun _ h => h.1))),
      (collapse_stageBelow_iff U hκ hc tails normal i₀ f).mpr (hr.mono (fun _ h => h.2))⟩
  · rintro ⟨hx,hs⟩
    obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hx
    obtain ⟨f,rfl⟩ := rep U g
    have hh := (collapse_stageBelow_iff U hκ hc tails normal i₀ f).mp hs
    have hr : ∀ᶠ a in (U : Filter (κ.ord.ToType)),
        f a ∈ conditionCode (below a.toOrd.val (p a)) := by
      filter_upwards [(rel_repr U f _).mp hg,hh] with a ha hs
      rw [code_below_eq_sep]
      exact ZFSet.mem_sep.mpr ⟨ha,hs⟩
    exact ⟨Germ.ofFun f,(rel_repr U f _).mpr hr,rfl⟩

/-- The literal low restriction of every member of the actual j(P) code
is exactly the code of one ground Easton condition. -/
theorem actual_lift_head_is_ground (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) {y : ZFSet.{u}}
    (hy : y ∈ groundCollapse U hκ hc (Germ.const (forcingCode κ))) :
    ∃ q : GroundCondition κ, conditionCode q = ZFSet.sep (StageBelow κ.ord.toZFSet) y := by
  obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hy
  obtain ⟨f,rfl⟩ := rep U g
  have hf := (rel_repr U f (fun _ => forcingCode κ)).mp hg
  have hRep : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ p : GroundCondition κ,
      conditionCode p = f a := hf.mono (fun a ha => by
        rw [forcingCode] at ha
        exact ZFSet.mem_range.mp ha)
  obtain ⟨a,⟨p₀,_⟩⟩ := hRep.exists
  let p (a : κ.ord.ToType) := if h : ∃ q : GroundCondition κ, conditionCode q = f a
    then h.choose else p₀
  have hp : (Germ.ofFun (fun a => conditionCode (p a)) : G U) = Germ.ofFun f := by
    apply Germ.coe_eq.mpr
    filter_upwards [hRep] with a ha
    unfold p
    rw [dite_eq_left ha]
    exact ha.choose_spec
  rw [← hp,← collapse_below_code_eq U hκ hc tails normal i₀ p]
  obtain ⟨q,hq⟩ := eventually_const_below_code U hκ hc nonnull normal p
  have he : Germ.ofFun (fun a => conditionCode (below a.toOrd.val (p a))) =
      (Germ.const (conditionCode q) : G U) := Germ.coe_eq.mpr hq
  refine ⟨q,?_⟩
  rw [he]
  exact (ground_condition_literally_fixed U hκ hc nonnull q).1.symm

#print axioms collapse_stageBelow_iff
#print axioms collapse_below_code_eq
#print axioms actual_lift_head_is_ground
#print axioms code_below_eq_sep
#print axioms eventually_uniform_bound_below
#print axioms eventually_const_below_code

end KaragilaYuan.GroundUltrapower.Actual.GroundConditionCut
