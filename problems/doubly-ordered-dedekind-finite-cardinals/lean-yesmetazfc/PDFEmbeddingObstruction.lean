import SurjectiveOrder
import YesMetaZFC.Model.SetTheory.ProjectCompleteness
/-! The stronger PDFCard clause of Shen--Zhou Q16 (arXiv Q14)
fails already on a two-element ground order. -/
namespace ShenZhou
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Preorder_d / preorder_m (D R) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x∈D ∧ y∈D) ∧
    (∀ x∈D, Formula.satisfies_orderedPairMem_iff(x,x,R)) ∧
    ∀ x y z, Formula.satisfies_orderedPairMem_iff(x,y,R) →
      Formula.satisfies_orderedPairMem_iff(y,z,R) → Formula.satisfies_orderedPairMem_iff(x,z,R)⟫

set_predicate DoublyOrdered_d / doublyordered_m (D R S) in M using Z,Z.1,I :=
  ⟪preorder_sat_l(D,R) ∧ preorder_sat_l(D,S) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) →
      Formula.satisfies_orderedPairMem_iff(y,x,R) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → Formula.satisfies_orderedPairMem_iff(x,y,S)⟫

/-- A cardinal-order embedding is represented by actual sets with
the indicated cardinalities. For finite D, representatives of
cardinals require only finite choice, available in ZF. -/
set_predicate PDFRealization_d / pdfrealization_m (ω D R S) in M using Z,I :=
  ⟪∃ f, Formula.satisfies_isFunction_iff(f) ∧ Formula.satisfies_isDomain_iff(D,f) ∧
    (∀ x X, Formula.satisfies_orderedPairMem_iff(x,X,f) → powerdf_sat_l(ω,X)) ∧
    ∀ x y X Y, Formula.satisfies_orderedPairMem_iff(x,X,f) →
      Formula.satisfies_orderedPairMem_iff(y,Y,f) →
      (Formula.satisfies_orderedPairMem_iff(x,y,R) ↔ Formula.satisfies_cardinalLessOrEqual_iff(X,Y)) ∧
      (Formula.satisfies_orderedPairMem_iff(x,y,S) ↔ surjle_sat_l(X,Y))⟫

/-- Distinct equivalent points in the preorder cannot be
represented by PDF cardinalities. -/
theorem no_pdf_realization_of_preorder_cycle {ω D R S a b : M.Domain}
    (hw : M.IsOmega ω) (hD : DoublyOrdered_d Z D R S)
    (hab : a≠b) (has : M.PairMember I a b S) (hbs : M.PairMember I b a S) :
    ¬ PDFRealization_d Z ω D R S := by
  rintro ⟨f,hf,hdom,hPDF,hcmp⟩
  obtain ⟨ha,hb⟩ := hD.2.1.2.1 a b has
  obtain ⟨X,hX⟩ := (hdom a).mp ha
  obtain ⟨Y,hY⟩ := (hdom b).mp hb
  obtain ⟨i,hi⟩ := mutual_surjLE_equinumerous Z hw (hPDF a X hX)
    ((hcmp a b X Y hX hY).2.mp has) ((hcmp b a Y X hY hX).2.mp hbs)
  obtain ⟨j,hj⟩ := ZF.exists_inverseBijection Z I hi
  have har := (hcmp a b X Y hX hY).1.mpr ⟨i,hi.1⟩
  have hbr := (hcmp b a Y X hY hX).1.mpr ⟨j,hj.1⟩
  exact hab (hD.2.2.1 a b har hbr)

/-- The obstruction already holds for two freely supplied
representative sets, with no simultaneous choice assumption. -/
theorem no_two_pdf_cardinals {ω X Y : M.Domain} (hw : M.IsOmega ω)
    (hX : PowerDF_d Z ω X)
    (leXY : SurjLE_d Z X Y) (leYX : SurjLE_d Z Y X)
    (notLE : ¬ M.CardinalLessOrEqual I X Y) : False := by
  obtain ⟨f,hf⟩ := mutual_surjLE_equinumerous Z hw hX leXY leYX
  exact notLE ⟨f,hf.1⟩

set_predicate EqualityEdge_d / equalityedge_m (p) in M using I :=
  ⟪∃ a, kpair_sat_l(p,a,a)⟫

/-- The concrete source counterexample: two points, first relation
equality, second relation universal. -/
theorem two_point_obstruction {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ D R S a b, DoublyOrdered_d Z D R S ∧ a≠b ∧
      (∀ x, M.mem x D ↔ x=a ∨ x=b) ∧
      (∀ x y, M.PairMember I x y R ↔ M.mem x D ∧ M.mem y D ∧ x=y) ∧
      (∀ x y, M.PairMember I x y S ↔ M.mem x D ∧ M.mem y D) ∧
      ¬ PDFRealization_d Z ω D R S := by
  obtain ⟨a,ha,haω⟩ := hw.1.1
  obtain ⟨b,hb,hbω⟩ := hw.1.2 a haω
  have hab : a≠b := fun e => ha a (e.symm ▸ hb.predecessor_mem)
  obtainₛ D,hD := ⟪{a,b}⟫
  obtainₛ S,hS := ⟪D × D⟫ using I
  obtainₛ R,hR := ⟪p∈S | EqualityEdge_d(p)⟫ using I
  have sr x y : M.PairMember I x y S ↔ M.mem x D ∧ M.mem y D := by
    constructor
    · rintro ⟨p,hp,hps⟩
      obtain ⟨u,hu,v,hv,huv⟩ := (hS p).mp hps
      obtain ⟨rfl,rfl⟩ := I.injective hp huv
      exact ⟨hu,hv⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨p,hp⟩ := I.total x y
      exact ⟨p,hp,(hS p).mpr ⟨x,hx,y,hy,hp⟩⟩
  have rr x y : M.PairMember I x y R ↔ M.mem x D ∧ M.mem y D ∧ x=y := by
    constructor
    · rintro ⟨p,hp,hpR⟩
      obtain ⟨hpS,u,hu⟩ := (hR p).mp hpR
      obtain ⟨h1,h2⟩ := I.injective hp hu
      obtain ⟨hx,hy⟩ := (sr x y).mp ⟨p,hp,hpS⟩
      exact ⟨hx,hy,h1.trans h2.symm⟩
    · rintro ⟨hx,hy,eq⟩
      subst y
      obtain ⟨p,hp⟩ := I.total x x
      exact ⟨p,hp,(hR p).mpr ⟨(hS p).mpr ⟨x,hx,x,hx,hp⟩,x,hp⟩⟩
  have hPR : Preorder_d Z D R := ⟨fun p hp => by
      obtain ⟨_,u,hu⟩ := (hR p).mp hp
      exact ⟨u,u,hu⟩,
    fun x y h => ⟨((rr x y).mp h).1,((rr x y).mp h).2.1⟩,
    fun x hx => (rr x x).mpr ⟨hx,hx,rfl⟩,
    fun x y z hxy hyz => (rr x z).mpr ⟨((rr x y).mp hxy).1,((rr y z).mp hyz).2.1,
      ((rr x y).mp hxy).2.2.trans ((rr y z).mp hyz).2.2⟩⟩
  have hPS : Preorder_d Z D S := ⟨fun p hp => by
      obtain ⟨x,_,y,_,h⟩ := (hS p).mp hp
      exact ⟨x,y,h⟩,
    fun x y h => (sr x y).mp h,fun x hx => (sr x x).mpr ⟨hx,hx⟩,
    fun x y z hxy hyz => (sr x z).mpr ⟨((sr x y).mp hxy).1,((sr y z).mp hyz).2⟩⟩
  have doub : DoublyOrdered_d Z D R S := ⟨hPR,hPS,
    fun x y h _ => ((rr x y).mp h).2.2,
    fun x y h => (sr x y).mpr ⟨((rr x y).mp h).1,((rr x y).mp h).2.1⟩⟩
  have had := (hD a).mpr (Or.inl rfl)
  have hbd := (hD b).mpr (Or.inr rfl)
  exact ⟨D,R,S,a,b,doub,hab,hD,rr,sr,
    no_pdf_realization_of_preorder_cycle Z hw doub hab ((sr a b).mpr ⟨had,hbd⟩) ((sr b a).mpr ⟨hbd,had⟩)⟩

theorem question16_pdf_negative {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ D R S, DoublyOrdered_d Z D R S ∧ ¬ PDFRealization_d Z ω D R S := by
  obtain ⟨D,R,S,_,_,hd,_,_,_,_,hn⟩ := two_point_obstruction Z hw
  exact ⟨D,R,S,hd,hn⟩


/-- Fixed finite shape of the ground counterexample. All models of
ZF recognize the same equality/full-preorder two-point configuration. -/
set_predicate TwoPointOrder_d / twopointorder_m (D R S) in M using Z,Z.1,I :=
  ⟪doublyordered_sat_l(D,R,S) ∧ ∃ a b, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
    (∀ x, x∈D ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) ↔ x∈D ∧ y∈D ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,S) ↔ x∈D ∧ y∈D⟫

theorem fixed_two_point_no_pdf {ω D R S : M.Domain} (hw : M.IsOmega ω)
    (h : TwoPointOrder_d Z D R S) : ¬ PDFRealization_d Z ω D R S := by
  obtain ⟨hd,a,b,hne,hD,_,hS⟩ := h
  have ha := (hD a).mpr (Or.inl rfl)
  have hb := (hD b).mpr (Or.inr rfl)
  exact no_pdf_realization_of_preorder_cycle Z hw hd hne ((hS a b).mpr ⟨ha,hb⟩)
    ((hS b a).mpr ⟨hb,ha⟩)

theorem fixed_two_point_exists {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ D R S, TwoPointOrder_d Z D R S := by
  obtain ⟨D,R,S,a,b,hd,hne,hD,hR,hS,_⟩ := two_point_obstruction Z hw
  exact ⟨D,R,S,hd,a,b,hne,hD,hR,hS⟩

set_predicate Q16FixedPDFNegative_d / q16fixedpdfnegative_m () bound in M using Z,I :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) →
    (∃ D R S, twopointorder_sat_l(D,R,S)) ∧
    ∀ D R S, twopointorder_sat_l(D,R,S) → ¬ pdfrealization_sat_l(ω,D,R,S)⟫

noncomputable def q16FixedPDFNegativeSentence : Sentence :=
  ⟨q16fixedpdfnegative_m,q16fixedpdfnegative_m_freeClosed⟩

omit Z
theorem q16fixedpdfnegative_models (Z : M.Models ZF) : M.SatisfiesSentence q16FixedPDFNegativeSentence := by
  intro free
  exact (q16fixedpdfnegative_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw => ⟨fixed_two_point_exists Z hw,fun D R S h => fixed_two_point_no_pdf Z hw h⟩)

theorem q16fixedpdfnegative_derives_ZF : Derives ZF q16FixedPDFNegativeSentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q16fixedpdfnegative_models hN

set_predicate Q16PDFNegative_d / q16pdfnegative_m () bound in M using Z,I :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) → ∃ D R S,
    doublyordered_sat_l(D,R,S) ∧ ¬ pdfrealization_sat_l(ω,D,R,S)⟫

noncomputable def q16PDFNegativeSentence : Sentence := ⟨q16pdfnegative_m,q16pdfnegative_m_freeClosed⟩

omit Z
theorem q16pdfnegative_models (Z : M.Models ZF) : M.SatisfiesSentence q16PDFNegativeSentence := by
  intro free
  exact (q16pdfnegative_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw => question16_pdf_negative Z hw)

theorem q16pdfnegative_derives_ZF : Derives ZF q16PDFNegativeSentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q16pdfnegative_models hN

#print axioms no_two_pdf_cardinals
#print axioms no_pdf_realization_of_preorder_cycle
#print axioms two_point_obstruction
#print axioms question16_pdf_negative
#print axioms q16pdfnegative_derives_ZF
#print axioms q16fixedpdfnegative_derives_ZF
end ShenZhou
