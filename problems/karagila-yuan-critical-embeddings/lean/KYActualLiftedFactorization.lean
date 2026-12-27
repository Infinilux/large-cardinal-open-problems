import KYGroundConditionCut
import KYActualCriticalCut

/-! Literal factorization of the represented ultrapower Easton order.
The high factor consists of internal j(P) conditions, not every external
function on the lifted high coordinates. -/
namespace KaragilaYuan.GroundUltrapower.Actual.LiftedFactorization
open Cardinal Ordinal Order Filter Set
open KaragilaYuan.InternalLos KaragilaYuan.GroundUltrapower
open GroundConditions GroundConditionCut
open scoped ZFSet Classical

universe u
variable {κ : Cardinal.{u}}

noncomputable def atOrAbove (β : Ordinal.{u}) (p : GroundCondition κ) : GroundCondition κ :=
  restrictWhere (fun a => ¬ (stageCard a).ord < β) p

theorem code_atOrAbove_eq_sep (β : Ordinal.{u}) (p : GroundCondition κ) :
    conditionCode (atOrAbove β p) =
      ZFSet.sep (fun x => ¬ StageBelow β.toZFSet x) (conditionCode p) := by
  ext x
  rw [ZFSet.mem_sep]
  constructor
  · intro hx
    obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
    have ha := (restrict_active_iff (fun a => ¬ (stageCard a).ord < β) p a).mp ⟨(n,i,d),b,hb⟩
    refine ⟨mem_conditionCode.mpr ⟨a,n,i,d,b,?_ ,rfl⟩,?_⟩
    · rwa [atOrAbove,restrict_local_true _ _ ha.2] at hb
    · exact fun h => ha.2 ((stageBelow_tuple β a n i d b).mp h)
  · rintro ⟨hx,hs⟩
    obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
    have h : ¬ (stageCard a).ord < β := fun h => hs ((stageBelow_tuple β a n i d b).mpr h)
    refine mem_conditionCode.mpr ⟨a,n,i,d,b,?_,rfl⟩
    rwa [atOrAbove,restrict_local_true _ _ h]

noncomputable def mixAt (β : Ordinal.{u}) (p q : GroundCondition κ) :
    GroundCondition κ where
  localCondition a := if (stageCard a).ord < β then p.localCondition a else q.localCondition a
  bounded δ hδ := by
    obtain ⟨b,hb,hbp⟩ := p.bounded δ hδ
    obtain ⟨c,hc,hcq⟩ := q.bounded δ hδ
    refine ⟨max b c,max_lt hb hc,?_⟩
    intro a ha had
    by_cases h : (stageCard a).ord < β
    · have ha' : a ∈ KYEastonCohen.activeSupport p.localCondition := by
        simpa [KYEastonCohen.activeSupport,h] using ha
      exact (hbp ha' had).trans (le_max_left _ _)
    · have ha' : a ∈ KYEastonCohen.activeSupport q.localCondition := by
        simpa [KYEastonCohen.activeSupport,h] using ha
      exact (hcq ha' had).trans (le_max_right _ _)

theorem code_mixAt (β : Ordinal.{u}) (p q : GroundCondition κ) :
    conditionCode (mixAt β p q) = conditionCode (below β p) ∪ conditionCode (atOrAbove β q) := by
  ext x
  rw [ZFSet.mem_union,code_below_eq_sep,code_atOrAbove_eq_sep,ZFSet.mem_sep,ZFSet.mem_sep]
  constructor
  · intro hx
    obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
    by_cases h : (stageCard a).ord < β
    · exact Or.inl ⟨mem_conditionCode.mpr ⟨a,n,i,d,b,by simpa [mixAt,h] using hb,rfl⟩,
        (stageBelow_tuple β a n i d b).mpr h⟩
    · exact Or.inr ⟨mem_conditionCode.mpr ⟨a,n,i,d,b,by simpa [mixAt,h] using hb,rfl⟩,
        fun hh => h ((stageBelow_tuple β a n i d b).mp hh)⟩
  · rintro (⟨hx,hs⟩ | ⟨hx,hs⟩)
    · obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
      refine mem_conditionCode.mpr ⟨a,n,i,d,b,?_,rfl⟩
      simpa [mixAt,(stageBelow_tuple β a n i d b).mp hs] using hb
    · obtain ⟨a,n,i,d,b,hb,rfl⟩ := mem_conditionCode.mp hx
      have h : ¬ (stageCard a).ord < β := fun h => hs ((stageBelow_tuple β a n i d b).mpr h)
      exact mem_conditionCode.mpr ⟨a,n,i,d,b,by simpa [mixAt,h] using hb,rfl⟩

variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
local notation "c" => groundCollapse U hκ hc

private theorem collapse_sep (S : κ.ord.ToType → ZFSet.{u})
    (R : ZFSet.{u} → Prop) (Q : κ.ord.ToType → ZFSet.{u} → Prop)
    (hQ : ∀ f : κ.ord.ToType → ZFSet.{u},
      R (c (Germ.ofFun f)) ↔ ∀ᶠ a in (U : Filter (κ.ord.ToType)), Q a (f a)) :
    c (Germ.ofFun (fun a => ZFSet.sep (Q a) (S a))) =
      ZFSet.sep R (c (Germ.ofFun S)) := by
  ext x
  rw [mem_groundCollapse,ZFSet.mem_sep]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨f,rfl⟩ := rep U g
    have hr := ((rel_repr U f _).mp hg).mono (fun _ h => ZFSet.mem_sep.mp h)
    exact ⟨(groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f _).mpr
      (hr.mono (fun _ h => h.1))), (hQ f).mpr (hr.mono (fun _ h => h.2))⟩
  · rintro ⟨hx,hs⟩
    obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hx
    obtain ⟨f,rfl⟩ := rep U g
    have hr := (((rel_repr U f _).mp hg).and ((hQ f).mp hs)).mono
      (fun _ h => ZFSet.mem_sep.mpr h)
    exact ⟨Germ.ofFun f,(rel_repr U f _).mpr hr,rfl⟩

private theorem collapse_union (S T : κ.ord.ToType → ZFSet.{u}) :
    c (Germ.ofFun (fun a => S a ∪ T a)) = c (Germ.ofFun S) ∪ c (Germ.ofFun T) := by
  ext x
  rw [mem_groundCollapse,ZFSet.mem_union]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨f,rfl⟩ := rep U g
    rcases U.eventually_or.mp (((rel_repr U f _).mp hg).mono
      (fun _ h => ZFSet.mem_union.mp h)) with h | h
    · exact Or.inl ((groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f _).mpr h))
    · exact Or.inr ((groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f _).mpr h))
  · rintro (h|h)
    · obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp h
      obtain ⟨f,rfl⟩ := rep U g
      exact ⟨Germ.ofFun f,(rel_repr U f _).mpr
        (((rel_repr U f _).mp hg).mono (fun _ h => ZFSet.mem_union.mpr (.inl h))),rfl⟩
    · obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp h
      obtain ⟨f,rfl⟩ := rep U g
      exact ⟨Germ.ofFun f,(rel_repr U f _).mpr
        (((rel_repr U f _).mp hg).mono (fun _ h => ZFSet.mem_union.mpr (.inr h))),rfl⟩

theorem collapse_atOrAbove_eq (tails : ContainsTails U) (normal : PressingDown U)
    (i₀ : κ.ord.ToType) (p : κ.ord.ToType → GroundCondition κ) :
    c (Germ.ofFun (fun a => conditionCode (atOrAbove a.toOrd.val (p a)))) =
      ZFSet.sep (fun x => ¬ StageBelow κ.ord.toZFSet x)
        (c (Germ.ofFun (fun a => conditionCode (p a)))) := by
  simp_rw [code_atOrAbove_eq_sep]
  apply collapse_sep U hκ hc
  intro f
  exact (not_congr (collapse_stageBelow_iff U hκ hc tails normal i₀ f)).trans U.eventually_not.symm

noncomputable def liftedP : ZFSet.{u} := c (Germ.const (forcingCode κ))

/-- All actual members of j(P) have representatives by genuine ground
conditions; values outside the measure-one set can be normalized away. -/
theorem liftedP_repr {y : ZFSet.{u}} (hy : y ∈ liftedP U hκ hc) :
    ∃ p : κ.ord.ToType → GroundCondition κ, c (Germ.ofFun (fun a => conditionCode (p a))) = y := by
  obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hy
  obtain ⟨f,rfl⟩ := rep U g
  have hf := (rel_repr U f (fun _ => forcingCode κ)).mp hg
  have hRep : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ p : GroundCondition κ,
      conditionCode p = f a := hf.mono (fun _ ha => ZFSet.mem_range.mp ha)
  obtain ⟨a,⟨p₀,_⟩⟩ := hRep.exists
  let p (a : κ.ord.ToType) := if h : ∃ q : GroundCondition κ, conditionCode q = f a
    then h.choose else p₀
  refine ⟨p,congrArg c (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [hRep] with a ha
  unfold p
  rw [dite_eq_left ha]
  exact ha.choose_spec

def lowPart (y : ZFSet.{u}) := ZFSet.sep (StageBelow κ.ord.toZFSet) y
def highPart (y : ZFSet.{u}) := ZFSet.sep (fun x => ¬ StageBelow κ.ord.toZFSet x) y

theorem part_union (y : ZFSet.{u}) : lowPart (κ := κ) y ∪ highPart (κ := κ) y = y := by
  ext x
  by_cases h : StageBelow κ.ord.toZFSet x <;>
    simp [lowPart,highPart,ZFSet.mem_union,ZFSet.mem_sep,h]

theorem lowPart_of_ground (p : GroundCondition κ) :
    lowPart (κ := κ) (conditionCode p) = conditionCode p := by
  ext x
  rw [lowPart,ZFSet.mem_sep]
  refine ⟨And.left,?_⟩
  intro hx
  obtain ⟨a,n,i,d,b,_,rfl⟩ := mem_conditionCode.mp hx
  exact ⟨hx,(stageBelow_tuple κ.ord a n i d b).mpr (Cardinal.ord_lt_ord.mpr (stageCard_mem a).1)⟩

theorem highPart_mem (tails : ContainsTails U) (normal : PressingDown U) (i₀ : κ.ord.ToType)
    {y : ZFSet.{u}} (hy : y ∈ liftedP U hκ hc) :
    highPart (κ := κ) y ∈ liftedP U hκ hc := by
  obtain ⟨p,rfl⟩ := liftedP_repr U hκ hc hy
  rw [highPart,← collapse_atOrAbove_eq U hκ hc tails normal i₀]
  apply (groundCollapse_mem U hκ hc _ _).mpr
  exact (rel_repr U _ _).mpr (Eventually.of_forall (fun _ => ZFSet.mem_range.mpr ⟨_,rfl⟩))

theorem mixed_mem (tails : ContainsTails U) (normal : PressingDown U) (i₀ : κ.ord.ToType)
    {x y : ZFSet.{u}} (hx : x ∈ liftedP U hκ hc) (hy : y ∈ liftedP U hκ hc) :
    lowPart (κ := κ) x ∪ highPart (κ := κ) y ∈ liftedP U hκ hc := by
  obtain ⟨p,rfl⟩ := liftedP_repr U hκ hc hx
  obtain ⟨q,rfl⟩ := liftedP_repr U hκ hc hy
  rw [lowPart,highPart,← collapse_below_code_eq U hκ hc tails normal i₀,
    ← collapse_atOrAbove_eq U hκ hc tails normal i₀,← collapse_union U hκ hc]
  simp_rw [← code_mixAt]
  apply (groundCollapse_mem U hκ hc _ _).mpr
  exact (rel_repr U _ _).mpr (Eventually.of_forall (fun _ => ZFSet.mem_range.mpr ⟨_,rfl⟩))

abbrev LiftedOrder := OrderDual (↑(liftedP U hκ hc) : Type (u+1))
abbrev LiftedHighOrder := OrderDual
  {y : ZFSet.{u} // y ∈ liftedP U hκ hc ∧ ∀ z ∈ y, ¬ StageBelow κ.ord.toZFSet z}

private theorem highPart_is_high (y : ZFSet.{u}) :
    ∀ z ∈ highPart (κ := κ) y, ¬ StageBelow κ.ord.toZFSet z := by
  intro z hz
  exact (ZFSet.mem_sep.mp hz).2

private theorem lowPart_mix (p : GroundCondition κ) (t : ZFSet.{u})
    (ht : ∀ z ∈ t, ¬ StageBelow κ.ord.toZFSet z) :
    lowPart (κ := κ) (conditionCode p ∪ t) = conditionCode p := by
  ext z
  rw [lowPart,ZFSet.mem_sep,ZFSet.mem_union]
  constructor
  · rintro ⟨h|h,hl⟩
    · exact h
    · exact (ht z h hl).elim
  · intro hz
    have hs : z ∈ lowPart (κ := κ) (conditionCode p) := (lowPart_of_ground p).symm ▸ hz
    exact ⟨.inl hz,(ZFSet.mem_sep.mp hs).2⟩

private theorem highPart_mix (p : GroundCondition κ) (t : ZFSet.{u})
    (ht : ∀ z ∈ t, ¬ StageBelow κ.ord.toZFSet z) :
    highPart (κ := κ) (conditionCode p ∪ t) = t := by
  ext z
  rw [highPart,ZFSet.mem_sep,ZFSet.mem_union]
  constructor
  · rintro ⟨h|h,hn⟩
    · have hs : z ∈ lowPart (κ := κ) (conditionCode p) := (lowPart_of_ground p).symm ▸ h
      exact (hn (ZFSet.mem_sep.mp hs).2).elim
    · exact h
  · exact fun hz => ⟨.inr hz,ht z hz⟩

/-- j(P) as an actual order is the ground product times the internal
above-cut tail order, with the same literal bit codes and no guessed map. -/
noncomputable def splitOrderIso
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) : LiftedOrder U hκ hc ≃o (GroundCondition κ × LiftedHighOrder U hκ hc) := by
  let head (x : LiftedOrder U hκ hc) : GroundCondition κ :=
    (actual_lift_head_is_ground U hκ hc tails normal nonnull i₀ x.property).choose
  have hhead (x : LiftedOrder U hκ hc) :
      conditionCode (head x) = lowPart (κ := κ) x.val :=
    (actual_lift_head_is_ground U hκ hc tails normal nonnull i₀ x.property).choose_spec
  let blend (p : GroundCondition κ) (t : LiftedHighOrder U hκ hc) : LiftedOrder U hκ hc :=
    ⟨conditionCode p ∪ t.val,by
      have hpg := (ground_condition_literally_fixed U hκ hc nonnull p).2
      have h := mixed_mem U hκ hc tails normal i₀ hpg t.property.1
      have ht : highPart (κ := κ) t.val = t.val := by
        ext z
        exact ZFSet.mem_sep.trans ⟨And.left,fun hz => ⟨hz,t.property.2 z hz⟩⟩
      rwa [lowPart_of_ground p,ht] at h⟩
  refine
    { toFun := fun x => ⟨head x,⟨highPart (κ := κ) x.val,highPart_mem U hκ hc tails normal i₀ x.property,
        highPart_is_high x.val⟩⟩
      invFun := fun y => blend y.1 y.2
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro x
    apply Subtype.ext
    change conditionCode (head x) ∪ highPart (κ := κ) x.val = x.val
    rw [hhead,part_union]
  · rintro ⟨p,t⟩
    apply Prod.ext
    · change head (blend p t) = p
      exact conditionCode_injective ((hhead _).trans (lowPart_mix p t.val t.property.2))
    · apply Subtype.ext
      exact highPart_mix p t.val t.property.2
  · intro x y
    change KYEastonCohen.Extends (head x) (head y) ∧
      highPart (κ := κ) y.val ⊆ highPart (κ := κ) x.val ↔ y.val ⊆ x.val
    rw [extends_iff_code_subset,hhead,hhead]
    constructor
    · rintro ⟨hl,hh⟩ z hz
      by_cases h : StageBelow κ.ord.toZFSet z
      · exact (ZFSet.mem_sep.mp (hl (ZFSet.mem_sep.mpr ⟨hz,h⟩))).1
      · exact (ZFSet.mem_sep.mp (hh (ZFSet.mem_sep.mpr ⟨hz,h⟩))).1
    · intro h
      constructor <;> intro z hz <;> exact ZFSet.mem_sep.mpr
        ⟨h (ZFSet.mem_sep.mp hz).1,(ZFSet.mem_sep.mp hz).2⟩

theorem splitOrderIso_symm_value
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) (t : LiftedHighOrder U hκ hc) :
    ((splitOrderIso U hκ hc tails normal nonnull i₀).symm (p,t)).val = conditionCode p ∪ t.val :=
  rfl

/-- The actual condition code for a ground p is paired with the empty tail. -/
theorem split_ground_empty_tail (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (p : GroundCondition κ) :
    ∃ t : LiftedHighOrder U hκ hc, t.val = ∅ ∧
      ((splitOrderIso U hκ hc tails normal nonnull i₀).symm (p,t)).val =
        groundCollapse U hκ hc (Germ.const (conditionCode p)) := by
  obtain ⟨hfix,hp⟩ := ground_condition_literally_fixed U hκ hc nonnull p
  let t : LiftedHighOrder U hκ hc := ⟨highPart (κ := κ) (conditionCode p),
    highPart_mem U hκ hc tails normal i₀ hp,highPart_is_high _⟩
  have ht : t.val = ∅ := by
    ext x
    constructor
    · intro hx
      have hh : x ∈ conditionCode p ∧ ¬ StageBelow κ.ord.toZFSet x := ZFSet.mem_sep.mp
        (show x ∈ ZFSet.sep (fun z => ¬ StageBelow κ.ord.toZFSet z) (conditionCode p) from hx)
      obtain ⟨a,n,i,d,b,_,rfl⟩ := mem_conditionCode.mp hh.1
      have hab := Cardinal.ord_lt_ord.mpr (stageCard_mem a).1
      exact (hh.2 ((stageBelow_tuple κ.ord a n i d b).mpr hab)).elim
    · exact fun h => (ZFSet.notMem_empty _ h).elim
  refine ⟨t,ht,?_⟩
  rw [splitOrderIso_symm_value,ht,hfix]
  ext x
  simp [ZFSet.mem_union]

section GermOrder

abbrev ConditionGerm := Germ (U : Filter κ.ord.ToType) (GroundCondition κ)

private theorem collapse_subset_iff (s t : κ.ord.ToType → ZFSet.{u}) :
    c (Germ.ofFun s) ⊆ c (Germ.ofFun t) ↔
      ∀ᶠ a in (U : Filter (κ.ord.ToType)), s a ⊆ t a := by
  constructor
  · intro hcsub
    by_contra h
    have hb := (U.eventually_not.mpr h).mono (fun a ha => by
      change ¬ ∀ x, x ∈ s a → x ∈ t a at ha
      push Not at ha
      exact ha)
    let f (a : κ.ord.ToType) := if h : ∃ x, x ∈ s a ∧ x ∉ t a then h.choose else ∅
    have hf : ∀ᶠ a in (U : Filter (κ.ord.ToType)), f a ∈ s a ∧ f a ∉ t a := by
      filter_upwards [hb] with a ha
      unfold f
      rw [dite_eq_left ha]
      exact ha.choose_spec
    have hS : c (Germ.ofFun f) ∈ c (Germ.ofFun s) :=
      (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f s).mpr
        (hf.mono (fun _ h => h.1)))
    have hT := (rel_repr U f t).mp ((groundCollapse_mem U hκ hc _ _).mp (hcsub hS))
    exact (U.eventually_not.mp (hf.mono (fun _ h => h.2))) hT
  · intro h x hx
    obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hx
    obtain ⟨f,rfl⟩ := rep U g
    exact (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U f t).mpr
      ((h.and ((rel_repr U f s).mp hg)).mono (fun _ h => h.1 h.2)))

/-- Realize the code of a ground-condition germ as an actual lifted condition. -/
noncomputable def fromGerm (g : ConditionGerm U) : LiftedOrder U hκ hc :=
  ⟨c (Germ.map conditionCode g),by
    refine Germ.inductionOn g (fun p => ?_)
    exact (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U _ _).mpr
      (Eventually.of_forall (fun _ => ZFSet.mem_range.mpr ⟨_,rfl⟩)))⟩

/-- The actual j(P) order and pointwise-almost-everywhere condition order coincide. -/
noncomputable def germOrderIso : ConditionGerm U ≃o LiftedOrder U hκ hc where
  toEquiv := Equiv.ofBijective (fromGerm U hκ hc) ⟨by
    intro x y
    refine Germ.inductionOn x (fun p => Germ.inductionOn y (fun q => ?_))
    intro he
    have he' := groundCollapse_injective U hκ hc (congrArg Subtype.val he)
    have hf : ∀ᶠ a in (U : Filter (κ.ord.ToType)), conditionCode (p a) = conditionCode (q a) :=
      Germ.coe_eq.mp he'
    exact Germ.coe_eq.mpr (hf.mono (fun _ h => conditionCode_injective h)),by
    intro z
    obtain ⟨p,hp⟩ := liftedP_repr U hκ hc z.property
    exact ⟨Germ.ofFun p,Subtype.ext hp⟩⟩
  map_rel_iff' := by
    intro x y
    refine Germ.inductionOn x (fun p => Germ.inductionOn y (fun q => ?_))
    change c (Germ.ofFun (fun a => conditionCode (q a))) ⊆
      c (Germ.ofFun (fun a => conditionCode (p a))) ↔
      (Germ.ofFun p : ConditionGerm U) ≤ Germ.ofFun q
    rw [collapse_subset_iff U hκ hc, Germ.coe_le]
    exact Filter.eventually_congr (Eventually.of_forall (fun _ => extends_iff_code_subset.symm))

def GermIsHigh (g : ConditionGerm U) : Prop :=
  Germ.LiftRel (fun (p : GroundCondition κ) (a : κ.ord.ToType) =>
    ∀ x ∈ conditionCode p, ¬ StageBelow a.toOrd.val.toZFSet x) g (Germ.ofFun id)

private theorem no_below_iff_highPart_eq (y : ZFSet.{u}) :
    (∀ x ∈ y, ¬ StageBelow κ.ord.toZFSet x) ↔ highPart (κ := κ) y = y := by
  constructor
  · intro h
    ext x
    exact ZFSet.mem_sep.trans ⟨And.left,fun hx => ⟨hx,h x hx⟩⟩
  · intro h x hx
    have h' : x ∈ highPart (κ := κ) y := h.symm ▸ hx
    exact (ZFSet.mem_sep.mp h').2

theorem germIsHigh_iff (tails : ContainsTails U) (normal : PressingDown U) (i₀ : κ.ord.ToType)
    (g : ConditionGerm U) :
    GermIsHigh U g ↔ ∀ x ∈ (fromGerm U hκ hc g).val, ¬ StageBelow κ.ord.toZFSet x := by
  refine Germ.inductionOn g (fun p => ?_)
  rw [GermIsHigh,Germ.liftRel_coe,no_below_iff_highPart_eq]
  change (∀ᶠ a in (U : Filter (κ.ord.ToType)),
      ∀ x ∈ conditionCode (p a), ¬ StageBelow a.toOrd.val.toZFSet x) ↔
    highPart (κ := κ) (c (Germ.ofFun (fun a => conditionCode (p a)))) =
      c (Germ.ofFun (fun a => conditionCode (p a)))
  rw [highPart,← collapse_atOrAbove_eq U hκ hc tails normal i₀]
  have hs (a : κ.ord.ToType) :
      (∀ x ∈ conditionCode (p a), ¬ StageBelow a.toOrd.val.toZFSet x) ↔
        conditionCode (atOrAbove a.toOrd.val (p a)) = conditionCode (p a) := by
    rw [code_atOrAbove_eq_sep]
    constructor
    · intro h
      ext x
      exact ZFSet.mem_sep.trans ⟨And.left,fun hx => ⟨hx,h x hx⟩⟩
    · intro h x hx
      have h' : x ∈ ZFSet.sep (fun y => ¬ StageBelow a.toOrd.val.toZFSet y) (conditionCode (p a)) :=
        h.symm ▸ hx
      exact (ZFSet.mem_sep.mp h').2
  refine (Filter.eventually_congr (Eventually.of_forall hs)).trans ?_
  refine Germ.coe_eq.symm.trans ⟨congrArg c,?_⟩
  intro h
  exact (groundCollapse_injective U hκ hc) h

/-- Exact high-tail order identification between the germ presentation
and the literal Easton cut in the transitive ultrapower. -/
noncomputable def germHighOrderIso
    (tails : ContainsTails U) (normal : PressingDown U) (i₀ : κ.ord.ToType) :
    {g : ConditionGerm U // GermIsHigh U g} ≃o LiftedHighOrder U hκ hc := by
  let e := germOrderIso U hκ hc
  have he (g : ConditionGerm U) :
      GermIsHigh U g ↔ ∀ x ∈ (e g).val, ¬ StageBelow κ.ord.toZFSet x :=
    germIsHigh_iff U hκ hc tails normal i₀ g
  refine
    { toFun := fun g => ⟨(e g.val).val,(e g.val).property,(he g.val).mp g.property⟩
      invFun := fun q => ⟨e.symm ⟨q.val,q.property.1⟩,(he _).mpr ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · let q' : LiftedOrder U hκ hc := ⟨q.val,q.property.1⟩
    change ∀ x ∈ (e (e.symm q')).val, ¬ StageBelow κ.ord.toZFSet x
    have hh : e (e.symm q') = q' := e.apply_symm_apply q'
    rw [hh]
    exact q.property.2
  · intro g
    apply Subtype.ext
    exact e.symm_apply_apply g.val
  · intro q
    apply Subtype.ext
    let q' : LiftedOrder U hκ hc := ⟨q.val,q.property.1⟩
    change (e (e.symm q')).val = q'.val
    exact congrArg (fun z : LiftedOrder U hκ hc => z.val) (e.apply_symm_apply q')
  · intro g h
    exact e.le_iff_le

end GermOrder

section StrictTags

open CriticalCut

theorem lifted_entry_has_actual_stage {y x : ZFSet.{u}}
    (hy : y ∈ liftedP U hκ hc) (hx : x ∈ y) :
    ∃ a ∈ image U hκ hc (activeStageOrdinals κ), ∃ r, x = ZFSet.pair a r := by
  obtain ⟨p,rfl⟩ := liftedP_repr U hκ hc hy
  obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hx
  obtain ⟨f,rfl⟩ := rep U g
  let H (a : κ.ord.ToType) (q : ZFSet.{u} × ZFSet.{u}) :=
    q.1 ∈ activeStageOrdinals κ ∧ f a = ZFSet.pair q.1 q.2
  have hH : ∀ᶠ a in (U : Filter (κ.ord.ToType)), ∃ q, H a q := by
    filter_upwards [(rel_repr U f _).mp hg] with a ha
    obtain ⟨j,n,i,d,b,_,he⟩ := mem_conditionCode.mp ha
    refine ⟨((stageCard j).ord.toZFSet,_),mem_activeStageOrdinals.mpr
      ⟨stageCard j,stageCard_mem j,rfl⟩,he.symm⟩
  let q (a : κ.ord.ToType) := if h : ∃ q, H a q then h.choose else (∅,∅)
  have hq : ∀ᶠ a in (U : Filter (κ.ord.ToType)), H a (q a) := by
    filter_upwards [hH] with a ha
    unfold q
    rw [dite_eq_left ha]
    exact ha.choose_spec
  let l (a : κ.ord.ToType) := (q a).1
  let r (a : κ.ord.ToType) := (q a).2
  refine ⟨c (Germ.ofFun l),?_,c (Germ.ofFun r),?_⟩
  · exact (groundCollapse_mem U hκ hc _ _).mpr ((rel_repr U l _).mpr
      (hq.mono (fun _ h => h.1)))
  · rw [← groundCollapse_pair]
    exact congrArg c (Germ.coe_eq.mpr (hq.mono (fun _ h => h.2)))

/-- The internal high factor really uses strictly above-κ coordinates.
No tagged entry can sit at the unrepresented boundary. -/
theorem lifted_high_strict (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) {y : ZFSet.{u}} (hy : y ∈ liftedP U hκ hc) :
    (∀ x ∈ y, ¬ StageBelow κ.ord.toZFSet x) ↔
    ∀ x ∈ y, ∃ a ∈ image U hκ hc (activeStageOrdinals κ),
      κ.ord.toZFSet ∈ a ∧ ∃ r, x = ZFSet.pair a r := by
  constructor
  · intro H x hx
    obtain ⟨a,ha,r,heq⟩ := lifted_entry_has_actual_stage U hκ hc hy hx
    have hsub : activeStageOrdinals κ ⊆ κ.ord.toZFSet :=
      fun _ h => (ZFSet.mem_sep.mp h).1
    have hao := (image_isOrdinal U hκ hc (γ := κ.ord)).mem (image_mono U hκ hc hsub ha)
    rcases ZFSet.IsOrdinal.mem_trichotomous hao (ZFSet.isOrdinal_toZFSet κ.ord) with h|h|h
    · exact (H x hx ⟨a,h,r,heq⟩).elim
    · exact (literal_critical_absent U hκ hc tails normal nonnull i₀ (h ▸ ha)).elim
    · exact ⟨a,ha,h,r,heq⟩
  · intro H x hx hbelow
    obtain ⟨a,_,ha,r,he⟩ := H x hx
    obtain ⟨s,hs,t,he'⟩ := hbelow
    have hEq := (ZFSet.pair_inj.mp (he.symm.trans he')).1
    exact (ZFSet.rank_lt_of_mem (hEq.symm ▸ hs)).not_ge (ZFSet.rank_lt_of_mem ha).le

end StrictTags

#print axioms split_ground_empty_tail
#print axioms germOrderIso
#print axioms germHighOrderIso
#print axioms lifted_high_strict
#print axioms liftedP_repr
#print axioms collapse_atOrAbove_eq
#print axioms splitOrderIso

end KaragilaYuan.GroundUltrapower.Actual.LiftedFactorization
