import KYUltrapowerChoiceSentence
import KYCriticalClosedBound

/-! Global choiceless ultrapower target, by exact set-sized charts over
all transitive value bounds. This is deliberately not the rank-cut
target from KYCriticalTargetSentence. -/

namespace KYGroundModel.GlobalUltrapowerSentence

open GroundDischarge GroundHS GroundOrbit GroundRank CriticalSentenceParts
  UltrapowerSentence UltrapowerChoiceSentence CriticalClosedBound
  KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u

variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def measureAt {n} (K U : Fin n) : Formula n :=
  .and (properAt K U) (.and (upwardAt K U) (.and (intersectionAt K U)
    (.and (complementAt K U) (.and (coSingletonAt K U) (completeAt K U)))))

/-- Same internally coded proper, free, κ-complete measure as the
normal case, without a regressive-function hypothesis. -/
def MeasureOn (K U : GroundType C) : Prop :=
  (K.val∈U.val ∧ ∀ s : GroundType C, s.val∈U.val → s.val⊆K.val ∧ s.val≠∅) ∧
  (∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C,
    t.val⊆K.val ∧ s.val⊆t.val → t.val∈U.val) ∧
  (∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C, t.val∈U.val →
    ∃ z : GroundType C, z.val∈U.val ∧ ∀ i : GroundType C, i.val∈z.val ↔
      i.val∈K.val ∧ (i.val∈s.val ∧ i.val∈t.val)) ∧
  (∀ s : GroundType C, s.val⊆K.val → s.val∈U.val ∨
    ∃ t : GroundType C, t.val∈U.val ∧ ∀ i : GroundType C, i.val∈t.val ↔
      i.val∈K.val ∧ i.val∉s.val) ∧
  (∀ j : GroundType C, j.val∈K.val →
    ∃ s : GroundType C, s.val∈U.val ∧ ∀ i : GroundType C, i.val∈s.val ↔
      i.val∈K.val ∧ i≠j) ∧
  (∀ α : GroundType C, α.val∈K.val → ∀ f : GroundType C,
    GraphFunction f.val α.val U.val →
    ∃ s : GroundType C, s.val∈U.val ∧ ∀ i : GroundType C, i.val∈s.val ↔
      i.val∈K.val ∧ ∀ j : GroundType C, j.val∈α.val → ∀ t : GroundType C,
      ZFSet.pair j.val t.val∈f.val → i.val∈t.val)

include M in
theorem realize_measureAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (measureAt K U) ρ ↔ MeasureOn C (ρ K) (ρ U) := by
  simp only [measureAt, properAt,upwardAt,intersectionAt,complementAt,coSingletonAt,
    completeAt, MeasureOn, realize_boundedAll C,realize_boundedEx C,realize_traceAt C,
    realize_subsetAt C,realize_emptyAt C,realize_arrowAt C M,realize_pairMemAt C M,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize]
  rfl

theorem measure_of_normal {K U : GroundType C} (h : NormalOn C K U) : MeasureOn C K U :=
  ⟨h.proper,h.upward,h.inter,h.ultra,h.nonprincipal,h.complete⟩

def chartAt {n} (K U t B Q R F T : Fin n) : Formula n :=
  .and (transAt t) (.and (poolAt K t B) (.and (quotientAt K U B Q)
    (.and (quotientRelationAt K U Q R) (collapseAt F Q T R))))

structure Chart (K U t B Q R F T : GroundType C) : Prop where
  carrier : t.val.IsTransitive
  pool : ∀ f : GroundType C, f.val∈B.val ↔ GraphFunction f.val K.val t.val
  quotient : ∀ q : GroundType C, q.val∈Q.val ↔ ∃ f : GroundType C, f.val∈B.val ∧
    ClassOf C K U B q f
  relation : QuotientRelation C K U Q R
  collapse : Collapse C F Q T R

include M in
theorem realize_chartAt {n} (K U t B Q R F T : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (chartAt K U t B Q R F T) ρ ↔
      Chart C (ρ K) (ρ U) (ρ t) (ρ B) (ρ Q) (ρ R) (ρ F) (ρ T) := by
  simp only [chartAt,realize_transAt C,realize_poolAt C M,realize_quotientAt C M,
    realize_quotientRelationAt C M,realize_collapseAt C M,realize]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h =>
    ⟨h.carrier,h.pool,h.quotient,h.relation,h.collapse⟩⟩

def rise5 {n} (i : Fin n) : Fin (n+5) := i.succ.succ.succ.succ.succ

def rise6 {n} (i : Fin n) : Fin (n+6) := (rise5 i).succ

def chartExistsAt {n} (K U t : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex (chartAt (rise5 K) (rise5 U) (rise5 t) 4 3 2 1 0)))))

def allChartsAt {n} (K U : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (transAt 0) (chartExistsAt K.succ U.succ 0))

def AllCharts (K U : GroundType C) : Prop :=
  ∀ t : GroundType C, t.val.IsTransitive →
    ∃ B Q R F T : GroundType C, Chart C K U t B Q R F T

include M in
theorem realize_allChartsAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (allChartsAt K U) ρ ↔ AllCharts C (ρ K) (ρ U) := by
  simp only [allChartsAt,chartExistsAt,AllCharts,Axioms.realize_all,Axioms.realize_imp,
    realize_transAt C,realize_chartAt C M,realize]
  rfl

def graphForAt {n} (K f : Fin n) : Formula n := .ex (arrowAt f.succ K.succ 0)

def OwnedFunction (K f : GroundType C) : Prop :=
  ∃ t : GroundType C, GraphFunction f.val K.val t.val

include M in
theorem realize_graphForAt {n} (K f : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (graphForAt K f) ρ ↔ OwnedFunction C (ρ K) (ρ f) := by
  simp only [graphForAt,OwnedFunction,realize,realize_arrowAt C M]
  rfl

def representativeAt {n} (Q F f y : Fin n) : Formula n :=
  boundedEx Q (.and (.mem f.succ 0) (pairMemAt F.succ 0 y.succ))

/-- f is any admitted graph; y is its actual collapse value in one
certified local chart. Compatibility across all charts is tested
separately. -/
def valueAt {n} (K U f y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex (.ex
    (.and (chartAt (rise6 K) (rise6 U) 5 4 3 2 1 0)
      (representativeAt 3 1 (rise6 f) (rise6 y))))))))

def Represents (Q F f y : GroundType C) : Prop :=
  ∃ q : GroundType C, q.val∈Q.val ∧ f.val∈q.val ∧ ZFSet.pair q.val y.val∈F.val

def GlobalValue (K U f y : GroundType C) : Prop :=
  ∃ t B Q R F T : GroundType C, Chart C K U t B Q R F T ∧ Represents C Q F f y

include M in
theorem realize_representativeAt {n} (Q F f y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (representativeAt Q F f y) ρ ↔ Represents C (ρ Q) (ρ F) (ρ f) (ρ y) := by
  simp only [representativeAt,Represents,realize_boundedEx C,realize,realize_pairMemAt C M]
  rfl

include M in
theorem realize_valueAt {n} (K U f y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (valueAt K U f y) ρ ↔ GlobalValue C (ρ K) (ρ U) (ρ f) (ρ y) := by
  simp only [valueAt,GlobalValue,realize_chartAt C M,realize_representativeAt C M,realize]
  rfl

/-- The genuine global class, as the union of the local collapse
ranges. It is a pure ∈ formula and does not name any chosen rank cut. -/
def rangeAt {n} (K U y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex (.ex
    (.and (chartAt (rise6 K) (rise6 U) 5 4 3 2 1 0) (.mem (rise6 y) 0)))))))

def GlobalRange (K U y : GroundType C) : Prop :=
  ∃ t B Q R F T : GroundType C, Chart C K U t B Q R F T ∧ y.val∈T.val

include M in
theorem realize_rangeAt {n} (K U y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (rangeAt K U y) ρ ↔ GlobalRange C (ρ K) (ρ U) (ρ y) := by
  simp only [rangeAt,GlobalRange,realize_chartAt C M,realize]
  rfl

def linkedAt {n} (K U f g x y : Fin n) : Formula n :=
  Axioms.imp (.and (valueAt K U f x) (valueAt K U g y))
    (.and (Axioms.equiv (largeAt false K U f g) (.eq x y))
      (Axioms.equiv (largeAt true K U f g) (.mem x y)))

def compatibleAt {n} (K U : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.all (Axioms.all
    (linkedAt K.succ.succ.succ.succ U.succ.succ.succ.succ 3 2 1 0))))

def Compatible (K U : GroundType C) : Prop :=
  ∀ f g x y : GroundType C, GlobalValue C K U f x → GlobalValue C K U g y →
    (LargeComparison C false K U f g ↔ x=y) ∧
    (LargeComparison C true K U f g ↔ x.val∈y.val)

include M in
theorem realize_compatibleAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (compatibleAt K U) ρ ↔ Compatible C (ρ K) (ρ U) := by
  simp only [compatibleAt,linkedAt,Compatible,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,realize_valueAt C M,realize_largeAt C M,realize,and_imp]
  rfl


def properUltrafilterAt {n} (K U : Fin n) : Formula n :=
  .and (properAt K U) (.and (upwardAt K U) (.and (intersectionAt K U) (complementAt K U)))

structure ProperUltrafilterOn (K U : GroundType C) : Prop where
  proper : K.val∈U.val ∧ ∀ s : GroundType C, s.val∈U.val → s.val⊆K.val ∧ s.val≠∅
  upward : ∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C,
    t.val⊆K.val ∧ s.val⊆t.val → t.val∈U.val
  inter : ∀ s : GroundType C, s.val∈U.val → ∀ t : GroundType C, t.val∈U.val →
    ∃ z : GroundType C, z.val∈U.val ∧ ∀ i : GroundType C, i.val∈z.val ↔
      i.val∈K.val ∧ (i.val∈s.val ∧ i.val∈t.val)
  ultra : ∀ s : GroundType C, s.val⊆K.val → s.val∈U.val ∨
    ∃ t : GroundType C, t.val∈U.val ∧ ∀ i : GroundType C, i.val∈t.val ↔
      i.val∈K.val ∧ i.val∉s.val

theorem realize_properUltrafilterAt {n} (K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (properUltrafilterAt K U) ρ ↔ ProperUltrafilterOn C (ρ K) (ρ U) := by
  simp only [properUltrafilterAt,properAt,upwardAt,intersectionAt,complementAt,
    realize_boundedAll C,realize_boundedEx C,realize_traceAt C,
    realize_subsetAt C,realize_emptyAt C,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_disj,realize]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.proper,h.upward,h.inter,h.ultra⟩⟩

theorem proper_of_measure {K U : GroundType C} (h : MeasureOn C K U) : ProperUltrafilterOn C K U :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem graph_codomain_mono {f K a b : ZFSet.{u}} (h : GraphFunction f K a) (hab : a⊆b) :
    GraphFunction f K b where
  total x hx := by
    obtain ⟨y,hy,hxy⟩ := h.total x hx
    exact ⟨y,hab hy,hxy⟩
  entries p hp := by
    obtain ⟨x,hx,y,hy,hp⟩ := h.entries p hp
    exact ⟨x,hx,y,hab hy,hp⟩
  single := h.single

theorem large_eq_refl {K U f : GroundType C} (hU : K.val∈U.val)
    (hf : OwnedFunction C K f) : LargeComparison C false K U f f := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨K,hU,fun i => ⟨fun hi => ⟨hi,?_⟩,fun h => h.1⟩⟩
  obtain ⟨y,hy,hp⟩ := ha.total i.val hi
  let yy : GroundType C := ⟨y,C.transitive hy a.property⟩
  exact ⟨yy,yy,hp,hp,rfl⟩

theorem value_owned {K U f y : GroundType C} :
    GlobalValue C K U f y → OwnedFunction C K f := by
  rintro ⟨t,B,Q,R,F,T,h,⟨q,hq,hf,_⟩⟩
  obtain ⟨g,_,hg⟩ := (h.quotient q).mp hq
  exact ⟨t,(h.pool f).mp ((hg f).mp hf).1⟩

theorem value_in_range {K U f y : GroundType C} :
    GlobalValue C K U f y → GlobalRange C K U y := by
  rintro ⟨t,B,Q,R,F,T,h,⟨q,_,_,hp⟩⟩
  obtain ⟨a,_,b,hb,he⟩ := h.collapse.graph.entries _ hp
  exact ⟨t,B,Q,R,F,T,h,(ZFSet.pair_injective he).2.symm ▸ hb⟩

theorem range_iff_value {K U y : GroundType C} (hU : K.val∈U.val) :
    GlobalRange C K U y ↔ ∃ f : GroundType C, GlobalValue C K U f y := by
  constructor
  · rintro ⟨t,B,Q,R,F,T,h,hy⟩
    obtain ⟨q,hq,hqy⟩ := h.collapse.onto y hy
    obtain ⟨f,hf,hqf⟩ := (h.quotient q).mp hq
    have hff := large_eq_refl C hU ⟨t,(h.pool f).mp hf⟩
    exact ⟨f,t,B,Q,R,F,T,h,q,hq,(hqf f).mpr ⟨hf,hff⟩,hqy⟩
  · rintro ⟨f,h⟩
    exact value_in_range C h

theorem range_transitive {K U a b : GroundType C} (ha : a.val∈b.val)
    (hb : GlobalRange C K U b) : GlobalRange C K U a := by
  obtain ⟨t,B,Q,R,F,T,h,hb⟩ := hb
  exact ⟨t,B,Q,R,F,T,h,h.collapse.transitive _ hb ha⟩

include M in
theorem value_exists {K U f : GroundType C} (hU : K.val∈U.val)
    (hall : AllCharts C K U) (hf : OwnedFunction C K f) :
    ∃ y : GroundType C, GlobalValue C K U f y := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨t,ht⟩ := exists_least_ground_transitive C M a
  have hsub : a.val⊆t.val := ht.2.1 _ ht.1
  obtain ⟨B,Q,R,F,T,h⟩ := hall t ht.2.1
  have hB := (h.pool f).mpr (graph_codomain_mono ha hsub)
  obtain ⟨q,hq⟩ := exists_class C M K U B f
  have hQ := (h.quotient q).mpr ⟨f,hB,hq⟩
  obtain ⟨y,hy,hqy⟩ := h.collapse.graph.total q.val hQ
  exact ⟨⟨y,C.transitive hy T.property⟩,t,B,Q,R,F,T,h,q,hQ,
    (hq f).mpr ⟨hB,large_eq_refl C hU ⟨a,ha⟩⟩,hqy⟩

theorem value_unique {K U f x y : GroundType C} (hU : K.val∈U.val)
    (hc : Compatible C K U) (hx : GlobalValue C K U f x) (hy : GlobalValue C K U f y) :
    x=y := ((hc f f x y hx hy).1).mp (large_eq_refl C hU (value_owned C hx))

include M in
theorem exists_unique_value {K U f : GroundType C} (hU : K.val∈U.val)
    (hall : AllCharts C K U) (hc : Compatible C K U) (hf : OwnedFunction C K f) :
    ∃! y : GroundType C, GlobalValue C K U f y := by
  obtain ⟨y,hy⟩ := value_exists C M hU hall hf
  exact ⟨y,hy,fun x hx => value_unique C hU hc hx hy⟩


abbrev Representative (K : GroundType C) := {f : GroundType C // OwnedFunction C K f}
abbrev Target (K U : GroundType C) := {y : GroundType C // GlobalRange C K U y}

structure GlobalCertificates (K U : GroundType C) : Prop where
  ultrafilter : ProperUltrafilterOn C K U
  charts : AllCharts C K U
  consistent : Compatible C K U

variable {K U : GroundType C}

def collapseMap (H : GlobalCertificates C K U) (f : Representative C K) : Target C K U := by
  let e := value_exists C M H.ultrafilter.proper.1 H.charts f.property
  exact ⟨Classical.choose e,value_in_range C (Classical.choose_spec e)⟩

theorem collapseMap_value (H : GlobalCertificates C K U) (f : Representative C K) :
    GlobalValue C K U f.val (collapseMap C M H f).val :=
  Classical.choose_spec (value_exists C M H.ultrafilter.proper.1 H.charts f.property)

theorem collapseMap_eq_iff (H : GlobalCertificates C K U) (f g : Representative C K) :
    collapseMap C M H f=collapseMap C M H g ↔ LargeComparison C false K U f.val g.val :=
  (⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ :
    collapseMap C M H f=collapseMap C M H g ↔ (collapseMap C M H f).val=(collapseMap C M H g).val).trans
    (H.consistent _ _ _ _ (collapseMap_value C M H f) (collapseMap_value C M H g)).1.symm

theorem collapseMap_mem_iff (H : GlobalCertificates C K U) (f g : Representative C K) :
    (collapseMap C M H f).val.val∈(collapseMap C M H g).val.val ↔
      LargeComparison C true K U f.val g.val :=
  (H.consistent _ _ _ _ (collapseMap_value C M H f) (collapseMap_value C M H g)).2.symm

def quotientSetoid (H : GlobalCertificates C K U) : Setoid (Representative C K) where
  r f g := LargeComparison C false K U f.val g.val
  iseqv := ⟨fun f => (collapseMap_eq_iff C M H f f).mp rfl,
    fun {f g} h => (collapseMap_eq_iff C M H g f).mp ((collapseMap_eq_iff C M H f g).mpr h).symm,
    fun {f g k} h₁ h₂ => (collapseMap_eq_iff C M H f k).mp
      (((collapseMap_eq_iff C M H f g).mpr h₁).trans ((collapseMap_eq_iff C M H g k).mpr h₂))⟩

def quotientCollapse (H : GlobalCertificates C K U) :
    Quotient (quotientSetoid C M H) → Target C K U :=
  Quotient.lift (collapseMap C M H) (fun f g h => (collapseMap_eq_iff C M H f g).mpr h)

theorem quotientCollapse_bijective (H : GlobalCertificates C K U) :
    Function.Bijective (quotientCollapse C M H) := by
  constructor
  · intro f g
    induction f using Quotient.inductionOn with
    | h f =>
      induction g using Quotient.inductionOn with
      | h g =>
        intro he
        exact Quotient.sound ((collapseMap_eq_iff C M H f g).mp he)
  · intro y
    obtain ⟨f,hf⟩ := (range_iff_value C H.ultrafilter.proper.1).mp y.property
    let f' : Representative C K := ⟨f,value_owned C hf⟩
    refine ⟨Quotient.mk _ f',Subtype.ext ?_⟩
    exact value_unique C H.ultrafilter.proper.1 H.consistent (collapseMap_value C M H f') hf

/-- Actual bijection with the quotient of ALL admitted graphs, using
the actual U-equivalence on representatives. -/
def quotientEquiv (H : GlobalCertificates C K U) :
    Quotient (quotientSetoid C M H) ≃ Target C K U :=
  Equiv.ofBijective (quotientCollapse C M H) (quotientCollapse_bijective C M H)

theorem quotientEquiv_membership (H : GlobalCertificates C K U) (f g : Representative C K) :
    (quotientEquiv C M H (Quotient.mk _ f)).val.val∈
      (quotientEquiv C M H (Quotient.mk _ g)).val.val ↔
      LargeComparison C true K U f.val g.val :=
  collapseMap_mem_iff C M H f g

#print axioms KYGroundModel.GlobalUltrapowerSentence.quotientEquiv_membership


def valuedInRangeAt {n} (K U α f : Fin n) : Formula n :=
  boundedAll α (Axioms.all (Axioms.imp (pairMemAt f.succ.succ 1 0)
    (rangeAt K.succ.succ U.succ.succ 0)))

def closedBelowAt {n} (K U θ : Fin n) : Formula n :=
  boundedAll θ (Axioms.all (Axioms.imp
    (.and (graphForAt 1 0) (valuedInRangeAt K.succ.succ U.succ.succ 1 0))
    (rangeAt K.succ.succ U.succ.succ 0)))

def ValuedInRange (K U α f : GroundType C) : Prop :=
  ∀ i : GroundType C, i.val∈α.val → ∀ y : GroundType C,
    ZFSet.pair i.val y.val∈f.val → GlobalRange C K U y

def GlobalClosedBelow (K U θ : GroundType C) : Prop :=
  ∀ α : GroundType C, α.val∈θ.val → ∀ f : GroundType C,
    OwnedFunction C α f → ValuedInRange C K U α f → GlobalRange C K U f

include M in
theorem realize_valuedInRangeAt {n} (K U α f : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (valuedInRangeAt K U α f) ρ ↔
      ValuedInRange C (ρ K) (ρ U) (ρ α) (ρ f) := by
  simp only [valuedInRangeAt,ValuedInRange,realize_boundedAll C,Axioms.realize_all,
    Axioms.realize_imp,realize_pairMemAt C M,realize_rangeAt C M]
  rfl

include M in
theorem realize_closedBelowAt {n} (K U θ : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (closedBelowAt K U θ) ρ ↔ GlobalClosedBelow C (ρ K) (ρ U) (ρ θ) := by
  simp only [closedBelowAt,GlobalClosedBelow,realize_boundedAll C,Axioms.realize_all,
    Axioms.realize_imp,realize_graphForAt C M,realize_valuedInRangeAt C M,realize_rangeAt C M,
    realize,and_imp]
  rfl

def successorClosedAt {n} (κ K U Ω : Fin n) : Formula n :=
  .ex (.and (hartogsAt κ.succ 0) (.and (.mem Ω.succ 0) (closedBelowAt K.succ U.succ 0)))

def GlobalSuccessorClosed (κ K U Ω : GroundType C) : Prop :=
  ∃ θ : GroundType C, (θ.val.IsOrdinal ∧ ¬ AdmittedInjection C θ κ ∧
    (∀ β : GroundType C, β.val∈θ.val → AdmittedInjection C β κ)) ∧
    Ω.val∈θ.val ∧ GlobalClosedBelow C K U θ

include M in
theorem realize_successorClosedAt {n} (κ K U Ω : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (successorClosedAt κ K U Ω) ρ ↔
      GlobalSuccessorClosed C (ρ κ) (ρ K) (ρ U) (ρ Ω) := by
  simp only [successorClosedAt,GlobalSuccessorClosed,realize_hartogsAt C M,
    realize_closedBelowAt C M,realize]
  rfl

def globalCarrier (K U : GroundType C) : Set ZFSet.{u} :=
  {z | ∃ y : GroundType C, y.val=z ∧ GlobalRange C K U y}

theorem mem_globalCarrier_iff {K U y : GroundType C} :
    y.val∈globalCarrier C K U ↔ GlobalRange C K U y := by
  exact ⟨fun ⟨z,hz,h⟩ => (Subtype.ext hz : z=y) ▸ h,fun h => ⟨y,rfl,h⟩⟩

theorem globalCarrier_transitive {K U : GroundType C} {a b : ZFSet.{u}}
    (ha : a∈b) (hb : b∈globalCarrier C K U) : a∈globalCarrier C K U := by
  obtain ⟨b',rfl,hb⟩ := hb
  let a' : GroundType C := ⟨a,C.transitive ha b'.property⟩
  exact ⟨a',rfl,range_transitive C ha hb⟩

/-- The pure closure predicate is exactly closure for W-owned function
graphs into the definable global range, not an external family premise. -/
theorem globalClosedBelow_iff_ambient_graphs {K U θ : GroundType C} :
    GlobalClosedBelow C K U θ ↔
      ∀ α∈θ.val, ∀ f∈C.ground,
        (∃ t∈C.ground, GraphFunction f α t) →
        (∀ i∈α, ∀ y, ZFSet.pair i y∈f → y∈globalCarrier C K U) →
        f∈globalCarrier C K U := by
  constructor
  · intro h α hα f hf hgraph hval
    let a : GroundType C := ⟨α,C.transitive hα θ.property⟩
    let f' : GroundType C := ⟨f,hf⟩
    apply (mem_globalCarrier_iff C (y:=f')).mpr
    obtain ⟨t,ht,hg⟩ := hgraph
    exact h a hα f' ⟨⟨t,ht⟩,hg⟩ (fun i hi y hy => (mem_globalCarrier_iff C).mp (hval i.val hi y.val hy))
  · intro h a ha f' ⟨t,ht⟩ hval
    apply (mem_globalCarrier_iff C (y:=f')).mp
    refine h a.val ha f'.val f'.property ⟨t.val,t.property,ht⟩ (fun i hi y hy => ?_)
    obtain ⟨_,hyG⟩ := pair_components_ground C f'.property hy
    exact (mem_globalCarrier_iff C (y:=⟨y,hyG⟩)).mpr
      (hval ⟨i,C.transitive hi a.property⟩ hi ⟨y,hyG⟩ hy)

#print axioms KYGroundModel.GlobalUltrapowerSentence.globalClosedBelow_iff_ambient_graphs


def isConstantAt {n} (K a f : Fin n) : Formula n :=
  boundedAll K (pairMemAt f.succ 0 a.succ)

def IsConstant (K a f : GroundType C) : Prop :=
  ∀ i : GroundType C, i.val∈K.val → ZFSet.pair i.val a.val∈f.val

include M in
theorem realize_isConstantAt {n} (K a f : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (isConstantAt K a f) ρ ↔ IsConstant C (ρ K) (ρ a) (ρ f) := by
  simp only [isConstantAt,IsConstant,realize_boundedAll C,realize_pairMemAt C M]
  rfl

def diagonalAt {n} (K U a y : Fin n) : Formula n :=
  .ex (.and (isConstantAt K.succ a.succ 0) (valueAt K.succ U.succ 0 y.succ))

def GlobalDiagonal (K U a y : GroundType C) : Prop :=
  ∃ f : GroundType C, IsConstant C K a f ∧ GlobalValue C K U f y

include M in
theorem realize_diagonalAt {n} (K U a y : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (diagonalAt K U a y) ρ ↔ GlobalDiagonal C (ρ K) (ρ U) (ρ a) (ρ y) := by
  simp only [diagonalAt,GlobalDiagonal,realize_isConstantAt C M,realize_valueAt C M,realize]
  rfl

include M in
theorem exists_constant_graph (K a : GroundType C) :
    ∃ f : GroundType C, IsConstant C K a f ∧ OwnedFunction C K f := by
  let t : GroundType C := ⟨{a.val},singleton_ground C M a.property⟩
  let f : GroundType C := ⟨ZFSet.prod K.val t.val,prod_ground C M K.property t.property⟩
  have ha : a.val∈t.val := ZFSet.mem_singleton.mpr rfl
  refine ⟨f,fun i hi => ZFSet.pair_mem_prod.mpr ⟨hi,ha⟩,t,?_⟩
  refine ⟨fun i hi => ⟨a.val,ha,ZFSet.pair_mem_prod.mpr ⟨hi,ha⟩⟩,?_,?_⟩
  · intro p hp
    exact ZFSet.mem_prod.mp hp
  · intro i y z hy hz
    exact (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2).trans
      (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hz).2).symm

theorem large_eq_of_constant {K U a f g : GroundType C} (hU : K.val∈U.val)
    (hf : IsConstant C K a f) (hg : IsConstant C K a g) :
    LargeComparison C false K U f g := by
  exact ⟨K,hU,fun i => ⟨fun hi => ⟨hi,a,a,hf i hi,hg i hi,rfl⟩,fun h => h.1⟩⟩

include M in
theorem exists_unique_diagonal {K U : GroundType C}
    (H : GlobalCertificates C K U) (a : GroundType C) :
    ∃! y : GroundType C, GlobalDiagonal C K U a y := by
  obtain ⟨f,hf,hfg⟩ := exists_constant_graph C M K a
  obtain ⟨y,hy⟩ := value_exists C M H.ultrafilter.proper.1 H.charts hfg
  refine ⟨y,⟨f,hf,hy⟩,?_⟩
  rintro z ⟨g,hg,hz⟩
  exact ((H.consistent g f z y hz hy).1).mp
    (large_eq_of_constant C H.ultrafilter.proper.1 hg hf)

def criticalAt {n} (κ K U : Fin n) : Formula n :=
  .and (boundedAll κ (diagonalAt K.succ U.succ 0 0))
    (.ex (.and (ordinalAt 0) (.and (.mem κ.succ 0) (diagonalAt K.succ U.succ κ.succ 0))))

def GlobalCritical (κ K U : GroundType C) : Prop :=
  (∀ β : GroundType C, β.val∈κ.val → GlobalDiagonal C K U β β) ∧
  ∃ η : GroundType C, η.val.IsOrdinal ∧ κ.val∈η.val ∧ GlobalDiagonal C K U κ η

include M in
theorem realize_criticalAt {n} (κ K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (criticalAt κ K U) ρ ↔ GlobalCritical C (ρ κ) (ρ K) (ρ U) := by
  simp only [criticalAt,GlobalCritical,realize_boundedAll C,realize_diagonalAt C M,
    realize_ordinalAt C,realize]
  rfl

/-- This candidate carries a W-owned index SET K, unrelated to the
critical ordinal κ, and a proper ultrafilter U on K. No normality,
freeness, or completeness is required for the negative quantifier. -/
def globalCriticalUltrapowerAt {n} (κ K U : Fin n) : Formula n :=
  .and (properUltrafilterAt K U) (.and (choiceAt K U) (.and (allChartsAt K U)
    (.and (compatibleAt K U) (criticalAt κ K U))))

def GlobalCriticalUltrapower (κ K U : GroundType C) : Prop :=
  GlobalCertificates C K U ∧ RelationalChoice C K U ∧ GlobalCritical C κ K U

include M in
theorem realize_globalCriticalUltrapowerAt {n} (κ K U : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (globalCriticalUltrapowerAt κ K U) ρ ↔
      GlobalCriticalUltrapower C (ρ κ) (ρ K) (ρ U) := by
  simp only [globalCriticalUltrapowerAt,GlobalCriticalUltrapower,realize,
    realize_properUltrafilterAt C,realize_choiceAt C M,realize_allChartsAt C M,
    realize_compatibleAt C M,realize_criticalAt C M]
  exact ⟨fun ⟨u,c,h,e,k⟩ => ⟨⟨u,h,e⟩,c,k⟩,fun ⟨a,b,c⟩ =>
    ⟨a.ultrafilter,b,a.charts,a.consistent,c⟩⟩

#print axioms KYGroundModel.GlobalUltrapowerSentence.realize_globalCriticalUltrapowerAt


def uncountableCardinalAt {n} (κ Ω : Fin n) : Formula n :=
  .and (ordinalAt κ) (.and (.mem Ω κ) (boundedAll κ (.not (injectsAt κ.succ 0))))

def UncountableCardinal (κ Ω : GroundType C) : Prop :=
  κ.val.IsOrdinal ∧ Ω.val∈κ.val ∧
    ∀ α : GroundType C, α.val∈κ.val → ¬ AdmittedInjection C κ α

include M in
theorem realize_uncountableCardinalAt {n} (κ Ω : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (uncountableCardinalAt κ Ω) ρ ↔ UncountableCardinal C (ρ κ) (ρ Ω) := by
  simp only [uncountableCardinalAt,UncountableCardinal,realize_ordinalAt C,
    realize_boundedAll C,realize_injectsAt C M,realize]
  rfl

def positiveWitnessAt {n} (normal : Bool) (κ : Fin n) : Formula n :=
  if normal then
    .ex (.and (normalMeasureAt κ.succ 0) (globalCriticalUltrapowerAt κ.succ κ.succ 0))
  else
    .ex (.ex (globalCriticalUltrapowerAt κ.succ.succ 1 0))

def PositiveWitness (normal : Bool) (κ : GroundType C) : Prop :=
  if normal then ∃ U : GroundType C, NormalOn C κ U ∧ GlobalCriticalUltrapower C κ κ U
  else ∃ K U : GroundType C, GlobalCriticalUltrapower C κ K U

include M in
theorem realize_positiveWitnessAt {n} (normal : Bool) (κ : Fin n)
    (ρ : Fin n → GroundType C) :
    realize GroundMem (positiveWitnessAt normal κ) ρ ↔ PositiveWitness C normal (ρ κ) := by
  cases normal <;> simp only [positiveWitnessAt,PositiveWitness,ite_true,ite_false,Bool.false_eq_true,
    realize,realize_normalMeasureAt C M,realize_globalCriticalUltrapowerAt C M] <;> rfl

def noClosedAt {n} (κ Ω : Fin n) : Formula n :=
  .not (.ex (.ex (.and (globalCriticalUltrapowerAt κ.succ.succ 1 0)
    (successorClosedAt κ.succ.succ 1 0 Ω.succ.succ))))

def NoClosed (κ Ω : GroundType C) : Prop :=
  ¬ ∃ K U : GroundType C, GlobalCriticalUltrapower C κ K U ∧
    GlobalSuccessorClosed C κ K U Ω

include M in
theorem realize_noClosedAt {n} (κ Ω : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (noClosedAt κ Ω) ρ ↔ NoClosed C (ρ κ) (ρ Ω) := by
  simp only [noClosedAt,NoClosed,realize,realize_globalCriticalUltrapowerAt C M,
    realize_successorClosedAt C M]
  rfl

/-- One closed pure membership sentence about a global ultrapower.
With normal=true, the positive witness is a normal measure on κ.
The negative witness ALWAYS ranges over arbitrary W-owned index sets
and proper ultrafilters. -/
def PhiKY (normal : Bool := false) : Formula 0 :=
  .ex (.ex (.and (omegaAt 0) (.and (uncountableCardinalAt 1 0)
    (.and (positiveWitnessAt normal 1) (noClosedAt 1 0)))))

def GlobalTargetStatement (normal : Bool) : Prop :=
  ∃ κ Ω : GroundType C, Ω.val=Ordinal.omega0.{u}.toZFSet ∧
    UncountableCardinal C κ Ω ∧ PositiveWitness C normal κ ∧ NoClosed C κ Ω

include M in
theorem realize_PhiKY (normal : Bool) :
    realize (GroundMem (C:=C)) (PhiKY normal) Axioms.emptyEnv ↔ GlobalTargetStatement C normal := by
  simp only [PhiKY,GlobalTargetStatement,realize_omegaAt C M,realize_uncountableCardinalAt C M,
    realize_positiveWitnessAt C M,realize_noClosedAt C M,realize]
  rfl

#print axioms KYGroundModel.GlobalUltrapowerSentence.realize_PhiKY

end
end KYGroundModel.GlobalUltrapowerSentence
