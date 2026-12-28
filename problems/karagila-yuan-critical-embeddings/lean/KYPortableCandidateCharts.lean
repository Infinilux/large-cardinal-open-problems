import KYFiniteRowCriticalPhi
import KYPortableMeasureSyntax
import KYSyntacticInternalTransitiveBound
import KYSyntacticInternalOrderSyntax

/-! Native semantics for the literal arbitrary candidate in Q4.2.
This uses the given charts and compatibility in the same source model,
with no external collapse, well-foundedness, or normality. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableCandidate

open InternalLos KYGroundModel GroundDischarge GroundHS GroundRank ZFSyntax
open KYGroundModel.UltrapowerSentence
open KYGroundModel.UltrapowerChoiceSentence
open KYGroundModel.GlobalUltrapowerSentence
open KYGroundModel.PortableMeasure (Graph edge edge_read Large IsTrace
  realize_arrow realize_bAll realize_bEx realize_trace)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 610000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ProperMeasure (K U : A) : Prop :=
  (R K U ∧ ∀ s, R s U → sub R s K ∧ ∃ i, R i s) ∧
  (∀ s, R s U → ∀ t, sub R t K ∧ sub R s t → R t U) ∧
  (∀ s, R s U → ∀ t, R t U → Large R K U (fun i => R i s ∧ R i t)) ∧
  (∀ s, sub R s K → R s U ∨ Large R K U (fun i => ¬ R i s))

theorem realize_properMeasure {n} (K U : Fin n) (ρ : Fin n → A) :
    realize R (properUltrafilterAt K U) ρ ↔ ProperMeasure R (ρ K) (ρ U) := by
  simp only [properUltrafilterAt,properAt,upwardAt,intersectionAt,complementAt,
    CriticalSentenceParts.subsetAt,CriticalSentenceParts.emptyAt,IsTrace,
    realize_bAll,realize_bEx,realize_trace,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_disj,realize,not_forall,not_not,ProperMeasure,sub]
  rfl

def ChoiceFor (K U : A) : Prop :=
  ∀ L, (∀ i, R i K → ∃ x, edge R M L i x) →
    ∃ s, R s U ∧ ∃ T g, Graph R M g s T ∧ sub R g L

theorem realize_choiceFor {n} (K U : Fin n) (ρ : Fin n → A) :
    realize R (choiceAt K U) ρ ↔ ChoiceFor R M (ρ K) (ρ U) := by
  simp only [choiceAt,relationTotalAt,partialChoiceAt,ChoiceFor,
    realize_bAll,realize_bEx,realize_arrow R M,realize_pairMemAt_any R M,
    CriticalSentenceParts.subsetAt,sub,edge,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_nativeTransitive {n} (t : Fin n) (ρ : Fin n → A) :
    realize R (transAt t) ρ ↔ InternalTransitive R (ρ t) := by
  simp only [transAt,Axioms.realize_all,Axioms.realize_imp,realize]
  exact ⟨fun h x y hxy hyt => h y hyt x hxy,fun h y hyt x hxy => h x y hxy hyt⟩

def PointFor (mem : Bool) (i f g : A) : Prop :=
  ∃ x y, edge R M f i x ∧ edge R M g i y ∧ (if mem then R x y else x=y)

def Compare (mem : Bool) (K U f g : A) : Prop :=
  Large R K U (fun i => PointFor R M mem i f g)

theorem realize_pointFor {n} (mem : Bool) (i f g : Fin n) (ρ : Fin n → A) :
    realize R (pointAt mem i f g) ρ ↔ PointFor R M mem (ρ i) (ρ f) (ρ g) := by
  cases mem <;> simp only [pointAt,PointFor,Bool.false_eq_true,ite_false,ite_true,
    realize,realize_pairMemAt_any R M,edge] <;> rfl

theorem realize_compare {n} (mem : Bool) (K U f g : Fin n) (ρ : Fin n → A) :
    realize R (largeAt mem K U f g) ρ ↔ Compare R M mem (ρ K) (ρ U) (ρ f) (ρ g) := by
  simp only [largeAt,Compare,Large,IsTrace,realize_bEx,realize_trace,realize_pointFor R M]
  rfl

def Class (K U B q f : A) : Prop :=
  ∀ g, R g q ↔ R g B ∧ Compare R M false K U g f

theorem realize_class {n} (K U B q f : Fin n) (ρ : Fin n → A) :
    realize R (classAt K U B q f) ρ ↔ Class R M (ρ K) (ρ U) (ρ B) (ρ q) (ρ f) := by
  simp only [classAt,Class,Axioms.realize_all,Axioms.realize_equiv,realize_compare R M,realize]
  rfl

def QuotientRelationFor (K U Q S : A) : Prop :=
  ∀ p, R p S ↔ ∃ q r, R q Q ∧ R r Q ∧ p=pair R M q r ∧
    ∃ f g, R f q ∧ R g r ∧ Compare R M true K U f g

theorem realize_quotientRelationFor {n} (K U Q S : Fin n) (ρ : Fin n → A) :
    realize R (quotientRelationAt K U Q S) ρ ↔ QuotientRelationFor R M (ρ K) (ρ U) (ρ Q) (ρ S) := by
  simp only [quotientRelationAt,QuotientRelationFor,Axioms.realize_all,Axioms.realize_equiv,realize_bEx,
    realize_pairAt_any R M,realize_compare R M,realize]
  constructor
  · intro h p
    exact (h p).trans ⟨fun ⟨q,hq,r,hr,he,f,hf,g,hg,hl⟩ => ⟨q,r,hq,hr,he,f,g,hf,hg,hl⟩,
      fun ⟨q,r,hq,hr,he,f,g,hf,hg,hl⟩ => ⟨q,hq,r,hr,he,f,hf,g,hg,hl⟩⟩
  · intro h p
    exact (h p).trans ⟨fun ⟨q,r,hq,hr,he,f,g,hf,hg,hl⟩ => ⟨q,hq,r,hr,he,f,hf,g,hg,hl⟩,
      fun ⟨q,hq,r,hr,he,f,hf,g,hg,hl⟩ => ⟨q,r,hq,hr,he,f,g,hf,hg,hl⟩⟩

structure CollapseFor (F Q T S : A) : Prop where
  transitive : InternalTransitive R T
  graph : Graph R M F Q T
  onto : ∀ y, R y T → ∃ a, R a Q ∧ edge R M F a y
  injective : ∀ a, R a Q → ∀ b, R b Q → ∀ y, R y T →
    edge R M F a y ∧ edge R M F b y → a=b
  iso : ∀ a, R a Q → ∀ b, R b Q → ∀ x, R x T → ∀ y, R y T →
    edge R M F a x ∧ edge R M F b y → (edge R M S a b ↔ R x y)

theorem realize_collapseFor {n} (F Q T S : Fin n) (ρ : Fin n → A) :
    realize R (collapseAt F Q T S) ρ ↔ CollapseFor R M (ρ F) (ρ Q) (ρ T) (ρ S) := by
  simp only [collapseAt,ontoAt,oneToOneAt,relationIsoAt,realize_nativeTransitive R,
    realize_arrow R M,realize_bAll,realize_bEx,realize_pairMemAt_any R M,
    Axioms.realize_imp,Axioms.realize_equiv,realize]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.transitive,h.graph,h.onto,h.injective,h.iso⟩⟩

structure ChartFor (K U t B Q S F T : A) : Prop where
  carrier : InternalTransitive R t
  pool : ∀ f, R f B ↔ Graph R M f K t
  quotient : ∀ q, R q Q ↔ ∃ f, R f B ∧ Class R M K U B q f
  relation : QuotientRelationFor R M K U Q S
  collapse : CollapseFor R M F Q T S

theorem realize_chartFor {n} (K U t B Q S F T : Fin n) (ρ : Fin n → A) :
    realize R (chartAt K U t B Q S F T) ρ ↔ ChartFor R M (ρ K) (ρ U) (ρ t) (ρ B) (ρ Q) (ρ S) (ρ F) (ρ T) := by
  simp only [chartAt,poolAt,quotientAt,realize_nativeTransitive R,realize_arrow R M,realize_class R M,
    realize_quotientRelationFor R M,realize_collapseFor R M,realize_bEx,Axioms.realize_all,Axioms.realize_equiv,realize]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.carrier,h.pool,h.quotient,h.relation,h.collapse⟩⟩

def Charts (K U : A) : Prop :=
  ∀ t, InternalTransitive R t → ∃ B Q S F T, ChartFor R M K U t B Q S F T

theorem realize_charts {n} (K U : Fin n) (ρ : Fin n → A) :
    realize R (allChartsAt K U) ρ ↔ Charts R M (ρ K) (ρ U) := by
  simp only [allChartsAt,chartExistsAt,Charts,realize_nativeTransitive R,realize_chartFor R M,
    Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

def Value (K U f y : A) : Prop :=
  ∃ t B Q S F T, ChartFor R M K U t B Q S F T ∧
    ∃ q, R q Q ∧ R f q ∧ edge R M F q y

theorem realize_value {n} (K U f y : Fin n) (ρ : Fin n → A) :
    realize R (valueAt K U f y) ρ ↔ Value R M (ρ K) (ρ U) (ρ f) (ρ y) := by
  simp only [valueAt,representativeAt,realize_bEx,realize_chartFor R M,realize_pairMemAt_any R M,Value,edge,realize]
  rfl

theorem range_exact (K U y : A) :
    FiniteRowTransfer.Range R K U y ↔ ∃ t B Q S F T, ChartFor R M K U t B Q S F T ∧ R y T := by
  simp only [FiniteRowTransfer.Range,realize_chartFor R M]
  rfl

def Compatibility (K U : A) : Prop :=
  ∀ f g x y, Value R M K U f x → Value R M K U g y →
    (Compare R M false K U f g ↔ x=y) ∧ (Compare R M true K U f g ↔ R x y)

theorem realize_compatibility {n} (K U : Fin n) (ρ : Fin n → A) :
    realize R (compatibleAt K U) ρ ↔ Compatibility R M (ρ K) (ρ U) := by
  simp only [compatibleAt,linkedAt,Compatibility,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_equiv,realize_value R M,realize_compare R M,realize,and_imp]
  rfl

structure Certificate (K U : A) : Prop where
  proper : ProperMeasure R K U
  chooser : ChoiceFor R M K U
  charts : Charts R M K U
  compatible : Compatibility R M K U

theorem candidate_of_realization {n} (k K U : Fin n) (ρ : Fin n → A)
    (h : realize R (globalCriticalUltrapowerAt k K U) ρ) : Certificate R M (ρ K) (ρ U) := by
  simp only [globalCriticalUltrapowerAt,realize,realize_properMeasure R,realize_choiceFor R M,
    realize_charts R M,realize_compatibility R M] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

include M in
theorem range_transitive (K U : A) : FiniteRowTransfer.Transitive R (FiniteRowTransfer.Range R K U) := by
  intro a b hab hb
  obtain ⟨t,B,Q,S,F,T,h,hbT⟩ := (range_exact R M K U b).1 hb
  exact (range_exact R M K U a).2 ⟨t,B,Q,S,F,T,h,h.collapse.transitive _ _ hab hbT⟩

def Owned (K f : A) : Prop := ∃ t, Graph R M f K t

theorem value_owned {K U f y : A} (h : Value R M K U f y) : Owned R M K f := by
  obtain ⟨t,B,Q,S,F,T,h,q,hq,hf,_⟩ := h
  obtain ⟨g,_,hg⟩ := (h.quotient q).1 hq
  exact ⟨t,(h.pool f).1 ((hg f).1 hf).1⟩

theorem value_in_range {K U f y : A} (h : Value R M K U f y) : FiniteRowTransfer.Range R K U y := by
  obtain ⟨t,B,Q,S,F,T,h,q,_,_,he⟩ := h
  exact (range_exact R M K U y).2 ⟨t,B,Q,S,F,T,h,(edge_read R M h.collapse.graph he).2⟩

theorem compare_refl {K U f : A} (hu : R K U) (hf : Owned R M K f) :
    Compare R M false K U f f := by
  obtain ⟨t,hf⟩ := hf
  refine ⟨K,hu,fun i => ⟨fun hi => ⟨hi,?_⟩,And.left⟩⟩
  obtain ⟨x,_,hx⟩ := hf.total i hi
  exact ⟨x,x,hx,hx,rfl⟩

theorem range_has_rep {K U y : A} (hu : R K U) (hy : FiniteRowTransfer.Range R K U y) :
    ∃ f, Value R M K U f y := by
  obtain ⟨t,B,Q,S,F,T,h,hT⟩ := (range_exact R M K U y).1 hy
  obtain ⟨q,hq,he⟩ := h.collapse.onto y hT
  obtain ⟨f,hf,hClass⟩ := (h.quotient q).1 hq
  exact ⟨f,t,B,Q,S,F,T,h,q,hq,
    (hClass f).2 ⟨hf,compare_refl R M hu ⟨t,(h.pool f).1 hf⟩⟩,he⟩

theorem graph_mono {f K s t : A} (h : Graph R M f K s) (hs : sub R s t) :
    Graph R M f K t := by
  refine ⟨?_,?_,h.single⟩
  · intro i hi
    obtain ⟨y,hy,he⟩ := h.total i hi
    exact ⟨y,hs y hy,he⟩
  · intro z hz
    obtain ⟨i,y,hi,hy,he⟩ := h.entries z hz
    exact ⟨i,y,hi,hs y hy,he⟩

theorem value_exists {K U f : A} (H : Certificate R M K U) (hf : Owned R M K f) :
    ∃ y, Value R M K U f y := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,hst,_,ht⟩ := InternalOmega.exists_common_transitive_bound R M s s
  have hTrans : InternalTransitive R t := fun x y hxy hy => ht hxy hy
  obtain ⟨B,Q,S,F,T,h⟩ := H.charts t hTrans
  have hfB := (h.pool f).2 (graph_mono R M hs (fun i hi => ht hi hst))
  let code : Def R (fun g => Compare R M false K U g f) :=
    ⟨3,largeAt false 1 2 0 3,![K,U,f],fun g => realize_compare R M false 1 2 0 3 (extend g ![K,U,f])⟩
  let q := sep R M B code
  have hq : Class R M K U B q f := fun g => mem_sep R M B code g
  have hqQ := (h.quotient q).2 ⟨f,hfB,hq⟩
  obtain ⟨y,_,he⟩ := h.collapse.graph.total q hqQ
  exact ⟨y,t,B,Q,S,F,T,h,q,hqQ,(hq f).2 ⟨hfB,compare_refl R M H.proper.1.1 ⟨s,hs⟩⟩,he⟩

theorem value_unique {K U f x y : A} (H : Certificate R M K U)
    (hx : Value R M K U f x) (hy : Value R M K U f y) : x=y :=
  ((H.compatible f f x y hx hy).1).1 (compare_refl R M H.proper.1.1 (value_owned R M hx))

def Constant (K a f : A) : Prop := ∀ i, R i K → edge R M f i a

def Diagonal (K U a y : A) : Prop := ∃ f, Constant R M K a f ∧ Value R M K U f y

theorem realize_diagonal {n} (K U a y : Fin n) (ρ : Fin n → A) :
    realize R (diagonalAt K U a y) ρ ↔ Diagonal R M (ρ K) (ρ U) (ρ a) (ρ y) := by
  simp only [diagonalAt,isConstantAt,Diagonal,Constant,realize_bAll,realize_pairMemAt_any R M,
    edge,realize_value R M,realize]
  rfl

theorem exists_constant (K a : A) : ∃ f, Constant R M K a f ∧ Owned R M K f := by
  let t := single R M a
  let f := product R M K t
  have ha : R a t := (mem_single R M a a).2 rfl
  refine ⟨f,fun i hi => (pair_mem_product R M K t i a).2 ⟨hi,ha⟩,t,?_⟩
  refine ⟨fun i hi => ⟨a,ha,(pair_mem_product R M K t i a).2 ⟨hi,ha⟩⟩,
    fun p hp => (mem_product R M K t p).1 hp,?_⟩
  intro i y z hy hz
  exact ((mem_single R M a y).1 ((pair_mem_product R M K t i y).1 hy).2).trans
    ((mem_single R M a z).1 ((pair_mem_product R M K t i z).1 hz).2).symm

theorem constant_compare {K U a f g : A} (hU : R K U)
    (hf : Constant R M K a f) (hg : Constant R M K a g) : Compare R M false K U f g :=
  ⟨K,hU,fun i => ⟨fun hi => ⟨hi,a,a,hf i hi,hg i hi,rfl⟩,And.left⟩⟩

theorem exists_unique_diagonal {K U : A} (H : Certificate R M K U) (a : A) :
    ∃! y, Diagonal R M K U a y := by
  obtain ⟨f,hc,hf⟩ := exists_constant R M K a
  obtain ⟨y,hy⟩ := value_exists R M H hf
  refine ⟨y,⟨f,hc,hy⟩,?_⟩
  rintro z ⟨g,hg,hz⟩
  exact ((H.compatible g f z y hz hy).1).1 (constant_compare R M H.proper.1.1 hg hc)

noncomputable def diagonalMap {K U : A} (H : Certificate R M K U) (a : A) :
    Subtype (FiniteRowTransfer.Range R K U) := by
  let e : ∃ y, Diagonal R M K U a y := (exists_unique_diagonal R M H a).exists
  exact ⟨e.choose,by obtain ⟨_,_,h⟩ := e.choose_spec; exact value_in_range R M h⟩

theorem diagonalMap_exact {K U : A} (H : Certificate R M K U) (a y : A) :
    Diagonal R M K U a y ↔ (diagonalMap R M H a).val=y := by
  let e := exists_unique_diagonal R M H a
  have eh : Diagonal R M K U a (diagonalMap R M H a).val := e.exists.choose_spec
  exact ⟨fun h => (e.unique h eh).symm,fun he => he ▸ eh⟩

theorem diagonalMap_agreement {K U : A} (H : Certificate R M K U) {n}
    (k u a y : Fin n) (ρ : Fin n → A) (hk : ρ k=K) (hu : ρ u=U) :
    realize R (diagonalAt k u a y) ρ ↔ (diagonalMap R M H (ρ a)).val=ρ y := by
  rw [realize_diagonal R M,hk,hu,diagonalMap_exact R M H]

#print axioms candidate_of_realization
#print axioms range_transitive
#print axioms diagonalMap_agreement
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableCandidate
