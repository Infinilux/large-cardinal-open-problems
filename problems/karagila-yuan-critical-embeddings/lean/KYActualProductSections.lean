import KYActualHighGeneric
import KYGroundTailDense
import KYActualHeadSubsets
import KYActualSymmetricModels

/-! A D-section at a literal ground head condition belongs to M by actual
first-order Separation. The D set may have junk outside j(P); the
formula explicitly bounds the existential by j(P). -/
namespace KaragilaYuan.GroundUltrapower.Actual.ProductSections

open Filter Cardinal Ordinal
open Set hiding Elem
open KaragilaYuan.InternalLos
open KYGroundModel.BoundedUltrapower
open GroundConditionCut GroundConditions LiftedFactorization HighTailGlue
open scoped Classical

universe u
variable {X : Set ZFSet.{u}}

def belowAt {n} (z k : Fin n) : Formula n :=
  .ex (.ex ((Formula.mem 1 k.succ.succ).and (pairF z.succ.succ 1 0)))

private theorem pair_components (hTr : Tr X) {p a b : ZFSet.{u}} (hp : p ∈ X)
    (he : p = ZFSet.pair a b) : a ∈ X ∧ b ∈ X := by
  have hpair : ZFSet.pair a b ∈ X := he ▸ hp
  have hset : ({a,b} : ZFSet.{u}) ∈ X := hTr (ZFSet.mem_pair.2 (Or.inr rfl)) hpair
  exact ⟨hTr (ZFSet.mem_pair.2 (Or.inl rfl)) hset,hTr (ZFSet.mem_pair.2 (Or.inr rfl)) hset⟩

theorem realize_belowAt (hTr : Tr X) (hP : Pairs X) {n} (z k : Fin n) (env : Fin n → Elem X) :
    realize Mem (belowAt z k) env ↔ StageBelow (env k).val (env z).val := by
  simp only [belowAt,realize,realize_pairF hTr hP]
  change (∃ a r : Elem X, a.val ∈ (env k).val ∧
    (env z).val = ZFSet.pair a.val r.val) ↔ _
  constructor
  · rintro ⟨a,r,ha,hr⟩
    exact ⟨a.val,ha,r.val,hr⟩
  · rintro ⟨a,ha,r,hr⟩
    have hc := pair_components hTr (env z).property hr
    exact ⟨⟨a,hc.1⟩,⟨r,hc.2⟩,ha,hr⟩

def upperAt {n} (t z k : Fin n) : Formula n :=
  Formula.all ((Formula.mem 0 t.succ).iff
    ((Formula.mem 0 z.succ).and (.not (belowAt 0 k.succ))))

theorem realize_upperAt (hTr : Tr X) (hP : Pairs X) {n} (t z k : Fin n) (env : Fin n → Elem X) :
    realize Mem (upperAt t z k) env ↔
      (env t).val = ZFSet.sep (fun b => ¬ StageBelow (env k).val b) (env z).val := by
  simp only [upperAt,realize_all,realize_iff,realize,realize_belowAt hTr hP]
  change (∀ b : Elem X, b.val ∈ (env t).val ↔
    b.val ∈ (env z).val ∧ ¬ StageBelow (env k).val b.val) ↔ _
  constructor
  · intro h
    ext b
    rw [ZFSet.mem_sep]
    exact ⟨fun hb => (h ⟨b,hTr hb (env t).property⟩).1 hb,
      fun hb => (h ⟨b,hTr hb.1 (env z).property⟩).2 hb⟩
  · intro h b
    rw [h,ZFSet.mem_sep]

def subsetAt {n} (a b : Fin n) : Formula n :=
  Formula.all ((Formula.mem 0 a.succ).imp (Formula.mem 0 b.succ))

theorem realize_subsetAt (hTr : Tr X) {n} (a b : Fin n) (env : Fin n → Elem X) :
    realize Mem (subsetAt a b) env ↔ (env a).val ⊆ (env b).val := by
  simp only [subsetAt,realize_all,realize_imp,realize]
  change (∀ z : Elem X, z.val ∈ (env a).val → z.val ∈ (env b).val) ↔ _
  exact ⟨fun h z hz => h ⟨z,hTr hz (env a).property⟩ hz,fun h z hz => h hz⟩

/-- Slot order: tail candidate, head code, κ, D and the full lifted
poset. Existence in both D and the full lifted poset is enforced. -/
def sectionFormula : Formula 5 :=
  .ex ((Formula.mem 0 4).and ((Formula.mem 0 5).and ((subsetAt 2 0).and (upperAt 1 0 3))))

theorem realize_sectionFormula (hTr : Tr X) (hP : Pairs X)
    (t h k D Q : Elem X) :
    realize Mem sectionFormula (vec5 t h k D Q) ↔
      ∃ z : Elem X, Mem z D ∧ Mem z Q ∧ h.val ⊆ z.val ∧
        t.val = ZFSet.sep (fun x => ¬ StageBelow k.val x) z.val := by
  simp only [sectionFormula,realize,realize_subsetAt hTr,realize_upperAt hTr hP]
  rfl

variable {κ : Cardinal.{u}} (V : Ultrafilter κ.ord.ToType)
    (hκ : ℵ₀ < κ) (hc : CompleteBelow V κ)
local notation "M" => Set.range (groundCollapse V hκ hc)

theorem high_carrier_mem (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (z : ZFSet.{u}) :
    z ∈ (liftedTail V hκ hc (forcingCode κ) strictRestriction).val ↔
      z ∈ liftedP V hκ hc ∧ ∀ x ∈ z, ¬ StageBelow κ.ord.toZFSet x := by
  let _ : LE (NativeTail V hκ hc) := (nativeOrder V hκ hc).toLE
  let e := nativeHighOrderIso V hκ hc tails normal hn i₀
  constructor
  · intro hz
    let x : NativeTail V hκ hc := ⟨z,hz⟩
    let t := e x
    have he : t.val = z := nativeHighOrderIso_val V hκ hc tails normal hn i₀ x
    exact he ▸ t.property
  · intro hz
    let t : LiftedHighOrder V hκ hc := ⟨z,hz⟩
    let x : NativeTail V hκ hc := e.symm t
    have he : (e x).val = x.val := nativeHighOrderIso_val V hκ hc tails normal hn i₀ x
    rw [show e x = t from e.apply_symm_apply t] at he
    change t.val ∈ (liftedTail V hκ hc (forcingCode κ) strictRestriction).val
    exact he.symm ▸ x.property

/-- The exact high density section belongs to M. No closure under
externally chosen cuts is assumed. -/
theorem actual_high_section (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) (D : Elem M) :
    ∃ S : Elem M,
      (∀ z ∈ S.val, z ∈ liftedP V hκ hc ∧ ∀ x ∈ z, ¬ StageBelow κ.ord.toZFSet x) ∧
      ∀ t : LiftedHighOrder V hκ hc, t.val ∈ S.val ↔
        ∃ z : LiftedOrder V hκ hc, z.val ∈ D.val ∧ conditionCode p ⊆ z.val ∧
          t.val = highPart (κ := κ) z.val := by
  let Q : Elem M := germInModel V hκ hc (Germ.const (forcingCode κ))
  let K : Elem M := ⟨κ.ord.toZFSet,groundCollapse_lit_ordinal V hκ hc κ.ord⟩
  let P : Elem M := ⟨conditionCode p,groundCollapse_transitive V hκ hc
    (ground_condition_literally_fixed V hκ hc hn p).2 Q.property⟩
  let R := liftedTail V hκ hc (forcingCode κ) strictRestriction
  have hTr : Tr M := groundCollapse_transitive V hκ hc
  have hPairs : Pairs M := groundCollapse_pairs V hκ hc
  obtain ⟨S,hS⟩ := groundCollapse_separation V hκ hc sectionFormula (vec4 P K D Q) R
  have hsSub (z : ZFSet.{u}) (hz : z ∈ S.val) : z ∈ R.val :=
    ((hS ⟨z,hTr hz S.property⟩).1 hz).1
  refine ⟨S,fun z hz => (high_carrier_mem V hκ hc tails normal hn i₀ z).1 (hsSub z hz),
    fun t => ?_⟩
  let T : Elem M := ⟨t.val,hTr t.property.1 Q.property⟩
  have hTR : T.val ∈ R.val := (high_carrier_mem V hκ hc tails normal hn i₀ t.val).2 t.property
  constructor
  · intro ht
    obtain ⟨z,hzD,hzQ,hzP,hzT⟩ := (realize_sectionFormula hTr hPairs T P K D Q).1
      ((hS T).1 ht).2
    exact ⟨⟨z.val,hzQ⟩,hzD,hzP,hzT⟩
  · rintro ⟨z,hzD,hzP,hzT⟩
    let Z : Elem M := ⟨z.val,hTr z.property Q.property⟩
    exact (hS T).2 ⟨hTR,(realize_sectionFormula hTr hPairs T P K D Q).2
      ⟨Z,hzD,z.property,hzP,hzT⟩⟩

#print axioms high_carrier_mem
#print axioms actual_high_section


section Product

open KaragilaYuan.Tail (IsForcingFilter DenseBelow)

theorem section_exact_pair (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) (D : Elem M) :
    ∃ S : Elem M,
      (∀ z ∈ S.val, z ∈ liftedP V hκ hc ∧ ∀ x ∈ z, ¬ StageBelow κ.ord.toZFSet x) ∧
      ∀ t : LiftedHighOrder V hκ hc, t.val ∈ S.val ↔
        ∃ q : GroundCondition κ, q ≤ p ∧ conditionCode q ∪ t.val ∈ D.val := by
  obtain ⟨S,hS,hSpec⟩ := actual_high_section V hκ hc tails normal hn i₀ p D
  let split := splitOrderIso V hκ hc tails normal hn i₀
  refine ⟨S,hS,fun t => (hSpec t).trans ?_⟩
  constructor
  · rintro ⟨z,hzD,hzP,ht⟩
    obtain ⟨q,t',he⟩ : ∃ (q : GroundCondition κ) (t' : LiftedHighOrder V hκ hc),
        z = split.symm (q,t') := ⟨(split z).1,(split z).2,(split.symm_apply_apply z).symm⟩
    have ht' : t' = t := by
      have hv : t'.val = (split z).2.val := congrArg
        (fun w : GroundCondition κ × LiftedHighOrder V hκ hc => w.2.val)
        (show (q,t') = split z from (split.apply_symm_apply (q,t')).symm.trans (congrArg split he.symm))
      exact Subtype.ext (hv.trans ht.symm)
    have hz : z.val = conditionCode q ∪ t.val :=
      (congrArg (fun z : LiftedOrder V hκ hc => z.val) he).trans
        ((splitOrderIso_symm_value V hκ hc tails normal hn i₀ q t').trans
          (congrArg (fun x : LiftedHighOrder V hκ hc => conditionCode q ∪ x.val) ht'))
    refine ⟨q,extends_iff_code_subset.2 ?_,hz ▸ hzD⟩
    intro x hx
    have hx' : x ∈ conditionCode q ∨ x ∈ t.val := ZFSet.mem_union.1 (hz ▸ hzP hx)
    rcases hx' with hq | hh
    · exact hq
    · have hl : StageBelow κ.ord.toZFSet x :=
        (ZFSet.mem_sep.1 (show x ∈ lowPart (κ := κ) (conditionCode p) from
          (lowPart_of_ground p).symm ▸ hx)).2
      exact (t.property.2 x hh hl).elim
  · rintro ⟨q,hqp,hq⟩
    let z := split.symm (q,t)
    have hz : z.val = conditionCode q ∪ t.val :=
      splitOrderIso_symm_value V hκ hc tails normal hn i₀ q t
    have ht : t.val = highPart (κ := κ) z.val := by
      exact (congrArg (fun w : GroundCondition κ × LiftedHighOrder V hκ hc => w.2.val)
        (split.apply_symm_apply (q,t))).symm
    refine ⟨z,hz.symm ▸ hq,?_ ,ht⟩
    intro x hx
    exact hz.symm ▸ ZFSet.mem_union.2 (Or.inl (extends_iff_code_subset.1 hqp hx))

/-- External head genericity, stated only for the already-defined ground
head subset codes. No such filter is produced by this predicate. -/
def HeadMeets (X : Set ZFSet.{u}) (F : Set (GroundCondition κ)) : Prop :=
  ∀ D ∈ X, D ⊆ forcingCode κ →
    (∀ p : GroundCondition κ, ∃ q ≤ p, conditionCode q ∈ D) →
    ∃ q ∈ F, conditionCode q ∈ D

theorem sourceHead_meets_model {X : Set ZFSet.{u}} {F : Set (GroundCondition κ)}
    (hX : M ⊆ X) (hF : HeadMeets X F) :
    HeadMeets M F := fun D hD hsub hDense => hF D (hX hD) hsub hDense

def HighMeets (H : Set (LiftedHighOrder V hκ hc)) : Prop :=
    ∀ D : ZFSet.{u}, D ∈ M →
      (∀ z ∈ D, z ∈ liftedP V hκ hc ∧ ∀ x ∈ z, ¬ StageBelow κ.ord.toZFSet x) →
      (∀ p : LiftedHighOrder V hκ hc, ∃ q ≤ p, q.val ∈ D) →
      ∃ q ∈ H, q.val ∈ D

/-- Chosen high plus a supplied independent external head: the product
meets each actual model-owned dense set, read by the exact union code.
K is chosen in the ground before F, so no new dense tail subsets are
asserted after forcing with F. -/
theorem literal_product_meets (tails : ContainsTails V) (normal : PressingDown V)
    (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (H : Set (LiftedHighOrder V hκ hc))
    (hH : HighMeets V hκ hc H) (F : Set (GroundCondition κ))
    (hF : HeadMeets M F) (D : Elem M)
    (hDense : ∀ p : GroundCondition κ, ∀ t : LiftedHighOrder V hκ hc,
      ∃ q ≤ p, ∃ r ≤ t, conditionCode q ∪ r.val ∈ D.val) :
    ∃ q ∈ F, ∃ r ∈ H, conditionCode q ∪ r.val ∈ D.val := by
  -- This is one actual ground P-subset, computed with H already given.
  let E : ZFSet.{u} := (forcingCode κ).sep (fun y => ∃ r ∈ H, y ∪ r.val ∈ D.val)
  have hSub : E ⊆ forcingCode κ := fun _ hy => (ZFSet.mem_sep.1 hy).1
  have hE : E ∈ M := HeadSubsets.ground_head_subset_in_model V hκ hc normal hn hSub
  have hEDense (p : GroundCondition κ) : ∃ q ≤ p, conditionCode q ∈ E := by
    obtain ⟨S,hS,hSpec⟩ := section_exact_pair V hκ hc tails normal hn i₀ p D
    have hSDense (t : LiftedHighOrder V hκ hc) : ∃ r ≤ t, r.val ∈ S.val := by
      obtain ⟨q,hq,r,hr,h⟩ := hDense p t
      exact ⟨r,hr,(hSpec r).2 ⟨q,hq,h⟩⟩
    obtain ⟨r,hr,hrS⟩ := hH S.val S.property hS hSDense
    obtain ⟨q,hq,hqD⟩ := (hSpec r).1 hrS
    exact ⟨q,hq,ZFSet.mem_sep.2 ⟨ZFSet.mem_range.2 ⟨q,rfl⟩,r,hr,hqD⟩⟩
  obtain ⟨q,hq,he⟩ := hF E hE hSub hEDense
  exact ⟨q,hq,(ZFSet.mem_sep.1 he).2⟩

theorem product_filter {A B : Type*} [Preorder A] [Preorder B]
    {F : Set A} {H : Set B} (hF : IsForcingFilter F) (hH : IsForcingFilter H) :
    IsForcingFilter (F ×ˢ H) := by
  constructor
  · obtain ⟨p,hp⟩ := hF.nonempty
    obtain ⟨t,ht⟩ := hH.nonempty
    exact ⟨(p,t),hp,ht⟩
  · intro p q hp hq
    exact ⟨hF.upward hp.1 hq.1,hH.upward hp.2 hq.2⟩
  · rintro ⟨p,x⟩ ⟨q,y⟩ hp hq
    obtain ⟨r,hr,hrp,hrq⟩ := hF.directed hp.1 hq.1
    obtain ⟨z,hz,hzx,hzy⟩ := hH.directed hp.2 hq.2
    exact ⟨(r,z),⟨hr,hz⟩,⟨hrp,hzx⟩,⟨hrq,hzy⟩⟩

end Product

#print axioms section_exact_pair
#print axioms literal_product_meets

section TypedProduct

open PosetPresentation
open KYGroundModel.GroundForcing
open KaragilaYuan.Tail (IsForcingFilter)
variable (tails : ContainsTails V) (normal : PressingDown V)
variable (hn : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)
local notation "Head" => GroundCondition κ
local notation "Tail" => TypedHigh V
local notation "highIso" => germHighOrderIso V hκ hc tails normal i₀

def typedHighPullback (H : Set (LiftedHighOrder V hκ hc)) : Set Tail :=
  {t | highIso t ∈ H}

theorem typedHighPullback_filter (H : Set (LiftedHighOrder V hκ hc)) (hH : IsForcingFilter H) :
    IsForcingFilter (typedHighPullback V hκ hc tails normal i₀ H) := by
  constructor
  · obtain ⟨t,ht⟩ := hH.nonempty
    refine ⟨(highIso).symm t,?_⟩
    change highIso ((highIso).symm t) ∈ H
    rwa [(highIso).apply_symm_apply]
  · intro t s ht hts
    exact hH.upward ht ((highIso).monotone hts)
  · intro t s ht hs
    obtain ⟨r,hr,hrt,hrs⟩ := hH.directed ht hs
    refine ⟨(highIso).symm r,?_,?_,?_⟩
    · change highIso ((highIso).symm r) ∈ H
      rwa [(highIso).apply_symm_apply]
    · have h := (highIso).symm.monotone hrt
      rwa [(highIso).symm_apply_apply] at h
    · have h := (highIso).symm.monotone hrs
      rwa [(highIso).symm_apply_apply] at h

theorem ordinaryHead_meets_model (F : Set Head) (hF : OrdinaryGeneric (actualSource (κ := κ)) F) :
    HeadMeets M F := by
  intro D _ hD hd
  let E : Set Head := {p | conditionCode p ∈ D}
  have hEM : E ∈ GroundConditionSets (actualSource (κ := κ)).codeGround
      (actualSource (κ := κ)).enc := ⟨D,Set.mem_univ D,fun _ => Iff.rfl⟩
  exact hF.meet E hEM hd

/-- Exact ordinary generic for coproduct's actual product presentation:
the target carrier, group action, and union code are unchanged. -/
theorem actualProduct_ordinary_from_chosen_high (H : Set (LiftedHighOrder V hκ hc))
    (hFilterH : IsForcingFilter H) (hH : HighMeets V hκ hc H)
    (F : Set Head) (hF : OrdinaryGeneric (actualSource (κ := κ)) F) :
    letI := productActualAction V hκ hc tails normal hn i₀
    OrdinaryGeneric (actualProduct V hκ hc tails normal hn i₀)
      (F ×ˢ typedHighPullback V hκ hc tails normal i₀ H) := by
  let _ := productActualAction V hκ hc tails normal hn i₀
  let T := actualProduct V hκ hc tails normal hn i₀
  have hFilt : IsForcingFilter F := ⟨hF.nonempty,fun {_ _} h h' => hF.up h h',
    fun {_ _} h h' => hF.directed h h'⟩
  have hProd := product_filter hFilt (typedHighPullback_filter V hκ hc tails normal i₀ H hFilterH)
  refine ⟨hProd.nonempty,fun {_ _} h h' => hProd.upward h h',
    fun {_ _} h h' => hProd.directed h h',?_⟩
  rintro E ⟨D,hD,hDE⟩ hDense
  let b : Elem M := ⟨D,hD⟩
  have code (p : Head) (t : Tail) :
      T.enc (p,t) = conditionCode p ∪ (highIso t).val :=
    actualProduct_enc V hκ hc tails normal hn i₀ p t
  have dense (p : Head) (t : LiftedHighOrder V hκ hc) :
      ∃ q ≤ p, ∃ r ≤ t, conditionCode q ∪ r.val ∈ b.val := by
    obtain ⟨⟨q,r⟩,hqr,hE⟩ := hDense (p,(highIso).symm t)
    refine ⟨q,hqr.1,highIso r,?_ ,?_⟩
    · have h := (highIso).monotone hqr.2
      rwa [(highIso).apply_symm_apply] at h
    · exact (code q r) ▸ (hDE (q,r)).2 hE
  obtain ⟨q,hq,r,hr,hD'⟩ := literal_product_meets V hκ hc tails normal hn i₀ H hH F
    (ordinaryHead_meets_model V hκ hc F hF) b dense
  refine ⟨(q,(highIso).symm r),⟨hq,?_⟩,?_⟩
  · change highIso ((highIso).symm r) ∈ H
    rwa [(highIso).apply_symm_apply]
  · apply (hDE _).1
    rw [code,(highIso).apply_symm_apply]
    exact hD'

/-- A single ground high filter works for *each externally supplied*
ordinary head generic. This theorem does not construct that head filter. -/
theorem actual_choose_high_product (hGCH : (2 : Cardinal.{u}) ^ κ = Order.succ κ) :
    ∃ J : Set Tail, typedHighTop V ∈ J ∧
      ∀ F : Set Head, OrdinaryGeneric (actualSource (κ := κ)) F →
      letI := productActualAction V hκ hc tails normal hn i₀
      OrdinaryGeneric (actualProduct V hκ hc tails normal hn i₀) (F ×ˢ J) := by
  obtain ⟨H,hFilterH,hTop,hH⟩ := actualHigh_generic V hκ hc normal hn hGCH (highIso (typedHighTop V))
  have meet : HighMeets V hκ hc H := by
    intro D hD hsub hd
    obtain ⟨t,ht,htD⟩ := hH D hD hsub (fun p _ => by
      obtain ⟨r,hr,hRD⟩ := hd p
      exact ⟨r,hRD,hr⟩)
    exact ⟨t,ht,htD⟩
  refine ⟨typedHighPullback V hκ hc tails normal i₀ H,hTop,?_⟩
  exact fun F hF => actualProduct_ordinary_from_chosen_high V hκ hc tails normal hn i₀ H hFilterH meet F hF

end TypedProduct

#print axioms actualProduct_ordinary_from_chosen_high
#print axioms actual_choose_high_product

end KaragilaYuan.GroundUltrapower.Actual.ProductSections
