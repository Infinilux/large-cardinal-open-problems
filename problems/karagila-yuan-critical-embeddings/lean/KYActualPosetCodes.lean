import KYActualLiftedFactorization
import KYGroundAtomicRowFormula

/-! The actual order graphs of the literal Easton forcing codes. They are
constructed as bounded reverse-inclusion relations, and the source order
graph collapses to the independently defined target order graph. No group,
filter, name or support-action input is needed for this transport step. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set KYGroundModel KYGroundModel.GroundAtomic KYGroundModel.GroundDischarge
open KaragilaYuan.GroundUltrapower GroundConditions LiftedFactorization
open scoped Classical ZFSet

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

/-- A literal coded order is the bounded graph of reverse inclusion. -/
def reverseInclusionCode (s : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.prod s s).sep (fun z ↦ ∃ a b, z = ZFSet.pair a b ∧ b ⊆ a)

theorem mem_reverseInclusionCode (z s : ZFSet.{u}) :
    z ∈ reverseInclusionCode s ↔
      ∃ a ∈ s, ∃ b ∈ s, z = ZFSet.pair a b ∧ b ⊆ a := by
  rw [reverseInclusionCode,ZFSet.mem_sep]
  constructor
  · rintro ⟨hprod,a,b,rfl,hle⟩
    obtain ⟨ha,hb⟩ := ZFSet.pair_mem_prod.mp hprod
    exact ⟨a,ha,b,hb,rfl,hle⟩
  · rintro ⟨a,ha,b,hb,rfl,hle⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩,a,b,rfl,hle⟩

theorem pair_mem_reverseInclusionCode (a b s : ZFSet.{u}) :
    ZFSet.pair a b ∈ reverseInclusionCode s ↔ a ∈ s ∧ b ∈ s ∧ b ⊆ a := by
  rw [mem_reverseInclusionCode]
  constructor
  · rintro ⟨x,hx,y,hy,he,hle⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact ⟨hx,hy,hle⟩
  · rintro ⟨ha,hb,hle⟩
    exact ⟨a,ha,b,hb,rfl,hle⟩

abbrev sourceCarrier : Set ZFSet.{u} := Set.univ

theorem sourceTransitive {a b : ZFSet.{u}} (_ : a ∈ b) (_ : b ∈ sourceCarrier) :
    a ∈ sourceCarrier := Set.mem_univ _

noncomputable abbrev liftedCarrier : Set ZFSet.{u} := Set.range (groundCollapse U hκ hc)

theorem liftedTransitive {a b : ZFSet.{u}} : a ∈ b → b ∈ liftedCarrier U hκ hc → a ∈ liftedCarrier U hκ hc :=
  fun ha hb ↦ groundCollapse_transitive U hκ hc ha hb

/-- The actual ambient code of a typed condition in the ultrapower poset. -/
noncomputable def liftedConditionCode (p : ConditionGerm U) : ZFSet.{u} :=
   (fromGerm U hκ hc p).1

theorem liftedConditionCode_injective : Function.Injective (liftedConditionCode U hκ hc) := by
  intro p q he
  exact (germOrderIso U hκ hc).injective (Subtype.ext he)

theorem liftedConditionCode_mem (p : ConditionGerm U) : liftedConditionCode U hκ hc p ∈ liftedP U hκ hc :=
  (fromGerm U hκ hc p).2

theorem liftedConditionCode_exact {z : ZFSet.{u}} (hz : z ∈ liftedP U hκ hc) :
    ∃ p : ConditionGerm U, liftedConditionCode U hκ hc p = z := by
  obtain ⟨p,hp⟩ := (germOrderIso U hκ hc).surjective ⟨z,hz⟩
  exact ⟨p,congrArg Subtype.val hp⟩

theorem liftedConditionCode_le (p q : ConditionGerm U) :
    p ≤ q ↔ liftedConditionCode U hκ hc q ⊆ liftedConditionCode U hκ hc p :=
  (germOrderIso U hκ hc).map_rel_iff.symm

private theorem groundConditionCode_mem {p : GroundCondition κ} :
    conditionCode p ∈ forcingCode κ := ZFSet.mem_range.mpr ⟨_,rfl⟩

/-- Source and target code sets are genuinely ground sets; their members
are exactly the two chosen typed posets and not an external enlargement. -/
noncomputable def sourcePosetCodes :
    PosetCodes (CanonicalDecoder.codedGround (conditionCode (κ := κ)) conditionCode_injective
      sourceCarrier sourceTransitive) conditionCode where
  conditions := ⟨forcingCode κ,Set.mem_univ _⟩
  order := ⟨reverseInclusionCode (forcingCode κ),Set.mem_univ _⟩
  complete _ := groundConditionCode_mem
  exactCode _ := ZFSet.mem_range.mp
  correct p q := (pair_mem_reverseInclusionCode (conditionCode p) (conditionCode q) _).trans
    (and_iff_right groundConditionCode_mem |>.trans
      (and_iff_right groundConditionCode_mem |>.trans extends_iff_code_subset.symm))

local notation "c" => groundCollapse U hκ hc

theorem j_orderCode_eq :
    c (Germ.const (reverseInclusionCode (forcingCode κ))) =
      reverseInclusionCode (liftedP U hκ hc) := by
  ext z
  constructor
  · intro hz
    obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hz
    obtain ⟨f,rfl⟩ := rep U g
    have hf := (rel_repr U f (fun _ ↦ reverseInclusionCode (forcingCode κ))).mp hg
    have hrep : ∀ᶠ i in (U : Filter κ.ord.ToType), ∃ p q : GroundCondition κ,
        f i = ZFSet.pair (conditionCode p) (conditionCode q) ∧ p ≤ q := by
      filter_upwards [hf] with i hi
      obtain ⟨a,ha,b,hb,he,hle⟩ := (mem_reverseInclusionCode _ _).mp hi
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp ha
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hb
      exact ⟨p,q,he,extends_iff_code_subset.mpr hle⟩
    obtain ⟨_,p₀,q₀,_,_⟩ := hrep.exists
    let F (i : κ.ord.ToType) := if h : ∃ p q : GroundCondition κ,
        f i = ZFSet.pair (conditionCode p) (conditionCode q) ∧ p ≤ q then
      (h.choose,h.choose_spec.choose) else (p₀,q₀)
    have hF : ∀ᶠ i in (U : Filter κ.ord.ToType),
        f i = ZFSet.pair (conditionCode (F i).1) (conditionCode (F i).2) ∧ (F i).1 ≤ (F i).2 := by
      filter_upwards [hrep] with i hi
      unfold F
      rw [dite_eq_left hi]
      exact hi.choose_spec.choose_spec
    let p : ConditionGerm U := Germ.ofFun (fun i ↦ (F i).1)
    let q : ConditionGerm U := Germ.ofFun (fun i ↦ (F i).2)
    have hpq : p ≤ q := Germ.coe_le.mpr (hF.mono (fun _ h ↦ h.2))
    have he : (Germ.ofFun f : G U) =
        Germ.ofFun (fun i ↦ ZFSet.pair (conditionCode (F i).1) (conditionCode (F i).2)) :=
      Germ.coe_eq.mpr (hF.mono (fun _ h ↦ h.1))
    refine (mem_reverseInclusionCode _ _).mpr
      ⟨liftedConditionCode U hκ hc p,liftedConditionCode_mem U hκ hc p,
        liftedConditionCode U hκ hc q,liftedConditionCode_mem U hκ hc q,?_,
        (liftedConditionCode_le U hκ hc p q).mp hpq⟩
    rw [he,groundCollapse_pair]
    rfl
  · intro hz
    obtain ⟨a,ha,b,hb,rfl,hle⟩ := (mem_reverseInclusionCode _ _).mp hz
    obtain ⟨p,rfl⟩ := liftedConditionCode_exact U hκ hc ha
    obtain ⟨q,rfl⟩ := liftedConditionCode_exact U hκ hc hb
    have hpq := (liftedConditionCode_le U hκ hc p q).mpr hle
    revert hpq
    refine Germ.inductionOn p (fun s ↦ Germ.inductionOn q (fun t ↦ ?_))
    intro hst
    have hsets : ∀ᶠ i in (U : Filter κ.ord.ToType),
        ZFSet.pair (conditionCode (s i)) (conditionCode (t i)) ∈ reverseInclusionCode (forcingCode κ) := by
      filter_upwards [Germ.coe_le.mp hst] with i hi
      exact (pair_mem_reverseInclusionCode _ _ _).mpr
        ⟨groundConditionCode_mem,groundConditionCode_mem,extends_iff_code_subset.mp hi⟩
    have hg := (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U _ _).mpr hsets)
    simpa only [liftedConditionCode,fromGerm,Germ.map_coe,groundCollapse_pair,Function.comp_def,Germ.const] using hg


/-- The target order code is an actual element of the collapsed model:
it is the literal reverse-inclusion graph, shown to equal the collapse of
the independently built actual source graph. -/
noncomputable def liftedPosetCodes :
    PosetCodes (CanonicalDecoder.codedGround (liftedConditionCode U hκ hc)
      (liftedConditionCode_injective U hκ hc) (liftedCarrier U hκ hc) (liftedTransitive U hκ hc))
      (liftedConditionCode U hκ hc) where
  conditions := ⟨liftedP U hκ hc,⟨Germ.const (forcingCode κ),rfl⟩⟩
  order := ⟨reverseInclusionCode (liftedP U hκ hc),
    ⟨Germ.const (reverseInclusionCode (forcingCode κ)),j_orderCode_eq U hκ hc⟩⟩
  complete := liftedConditionCode_mem U hκ hc
  exactCode _ := liftedConditionCode_exact U hκ hc
  correct p q := (pair_mem_reverseInclusionCode _ _ _).trans
    (and_iff_right (liftedConditionCode_mem U hκ hc p) |>.trans
      (and_iff_right (liftedConditionCode_mem U hκ hc q) |>.trans
        (liftedConditionCode_le U hκ hc p q).symm))

noncomputable abbrev SourceGround (κ : Cardinal.{u}) :=
  CanonicalDecoder.codedGround (conditionCode (κ := κ)) conditionCode_injective
    sourceCarrier sourceTransitive

noncomputable abbrev LiftedGround :=
  CanonicalDecoder.codedGround (liftedConditionCode U hκ hc)
    (liftedConditionCode_injective U hκ hc) (liftedCarrier U hκ hc) (liftedTransitive U hκ hc)

noncomputable def jGround (x : GroundType (SourceGround κ)) : GroundType (LiftedGround U hκ hc) :=
  ⟨c (Germ.const x.1),⟨Germ.const x.1,rfl⟩⟩

/-- The condition-set parameter and order-graph parameter in forcing
definability transport to the actual internally coded lifted poset. -/
theorem j_actual_poset_parameters :
    jGround U hκ hc (sourcePosetCodes (κ := κ)).conditions =
      (liftedPosetCodes U hκ hc).conditions ∧
    jGround U hκ hc (sourcePosetCodes (κ := κ)).order = (liftedPosetCodes U hκ hc).order :=
  ⟨rfl,Subtype.ext (j_orderCode_eq U hκ hc)⟩

theorem j_condition_code (p : GroundCondition κ) :
    (jGround U hκ hc ⟨conditionCode p,Set.mem_univ _⟩).1 =
      liftedConditionCode U hκ hc (Germ.const p) := rfl

/-- For the actual nonprincipal measure these image conditions are the
same literal codes, not merely corresponding abstract conditions. -/
theorem j_condition_code_literal
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (p : GroundCondition κ) :
    liftedConditionCode U hκ hc (Germ.const p) = conditionCode p :=
  (ground_condition_literally_fixed U hκ hc nonnull p).1

#print axioms j_orderCode_eq
#print axioms j_actual_poset_parameters
#print axioms j_condition_code_literal

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
