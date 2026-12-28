import RankedWFTruth

/-!
Renaming for native ranked infinitary satisfaction, including the
well-foundedness quantifier. Pull back the actual target truth table
along internal bijections of nodes and assignments. The local structural
compatibility hypotheses concern only atom truth, syntax edges, and
the typed assignment-update relations, not global truth. Then the native
uniqueness theorem for ranked recursion proves full satisfaction
invariance at every internal rank.
-/
namespace RankedWFTruth
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention} (I : C.Interpretation M)

set_predicate WFaccess_d / wfaccess_m (Q p a b x y) in M using I :=
  ⟪∃ t w, OrderedPairConvention.Interpretation.satisfies_code_iff(t,x,y) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(w,t,b) ∧ Access_d(Q,p,a,w)⟫

theorem wfedge_access {As T Q p a q x y : M.Domain} :
    WFedge_d I As T Q p a q x y ↔
      ∃ b, M.mem b As ∧ WFaccess_d I Q p a b x y ∧ M.PairMember I q b T := by
  constructor
  · rintro ⟨b,hb,t,w,ht,hw,ha,hT⟩
    exact ⟨b,hb,⟨t,w,ht,hw,ha⟩,hT⟩
  · rintro ⟨b,hb,⟨t,w,ht,hw,ha⟩,hT⟩
    exact ⟨b,hb,t,w,ht,hw,ha,hT⟩

theorem pullback_table (Z : M.Models ZF) {N N' As As' F G T' : M.Domain}
    (hF : M.IsSetFunctionFromTo I F N N') (hG : M.IsSetFunctionFromTo I G As As') :
    ∃ P, ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
      (M.PairMember I p a P ↔ M.PairMember I p' a' T') := by
  obtainₛ B,hB := ⟪N × As⟫ using I
  obtainₛ P,hP := ⟪c∈B | ∃ p a p' a', OrderedPairConvention.Interpretation.satisfies_code_iff(c,p,a) ∧
    Formula.satisfies_orderedPairMem_iff(p,p',F) ∧ Formula.satisfies_orderedPairMem_iff(a,a',G) ∧
      Formula.satisfies_orderedPairMem_iff(p',a',T')⟫ using I
  refine ⟨P,fun p p' a a' hp ha => ?_⟩
  constructor
  · rintro ⟨c,hc,hcP⟩
    obtain_dep ⟨_,r,b,r',b',hc',hr,hb,hT⟩ := (hP c).mp hcP
    obtain ⟨rfl,rfl⟩ := I.injective hc hc'
    have e1 := hF.1.2 p p' r' hp hr
    have e2 := hG.1.2 a a' b' ha hb
    exact e1.symm ▸ e2.symm ▸ hT
  · intro h
    obtain_dep ⟨c,hc⟩ := I.total p a
    exact ⟨c,hc,(hP c).mpr ⟨(hB c).mpr ⟨p,hF.input_mem_of_pairMember hp,
      a,hG.input_mem_of_pairMember ha,hc⟩,p,a,p',a',hc,hp,ha,h⟩⟩

/-- Exact local renaming data; all edge and update comparisons are
between actual native graph entries. Conjunction constituent sets have
pointwise images (not just included images). -/
structure RenamingData (N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G : M.Domain) : Prop where
  nodes : M.IsSetBijectionFromTo I F N N'
  assigns : M.IsSetBijectionFromTo I G As As'
  atom : ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
    (M.PairMember I p a At ↔ M.PairMember I p' a' At')
  neg : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
    (M.PairMember I p q Neg ↔ M.PairMember I p' q' Neg')
  ex : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
    (M.PairMember I p q Ex ↔ M.PairMember I p' q' Ex')
  wf : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
    (M.PairMember I p q WF ↔ M.PairMember I p' q' WF')
  negDomain : ∀ p q, M.mem p N → M.PairMember I p q Neg → M.mem q N
  negDomain' : ∀ p q, M.mem p N' → M.PairMember I p q Neg' → M.mem q N'
  exDomain : ∀ p q, M.mem p N → M.PairMember I p q Ex → M.mem q N
  exDomain' : ∀ p q, M.mem p N' → M.PairMember I p q Ex' → M.mem q N'
  wfDomain : ∀ p q, M.mem p N → M.PairMember I p q WF → M.mem q N
  wfDomain' : ∀ p q, M.mem p N' → M.PairMember I p q WF' → M.mem q N'
  con : ∀ p p' U, M.PairMember I p p' F → M.PairMember I p U Con →
    ∃ U', M.PairMember I p' U' Con' ∧
      (∀ q, M.mem q U → ∃ q', M.mem q' U' ∧ M.PairMember I q q' F) ∧
      (∀ q', M.mem q' U' → ∃ q, M.mem q U ∧ M.PairMember I q q' F)
  con' : ∀ p p' U', M.PairMember I p p' F → M.PairMember I p' U' Con' →
    ∃ U, M.PairMember I p U Con ∧
      (∀ q, M.mem q U → ∃ q', M.mem q' U' ∧ M.PairMember I q q' F) ∧
      (∀ q', M.mem q' U' → ∃ q, M.mem q U ∧ M.PairMember I q q' F)
  access : ∀ p p' a a' b b', M.PairMember I p p' F → M.PairMember I a a' G →
    M.PairMember I b b' G → (Access_d I Q p a b ↔ Access_d I Q' p' a' b')
  wfAccess : ∀ p p' a a' b b' x y, M.PairMember I p p' F → M.PairMember I a a' G →
    M.PairMember I b b' G →
      (WFaccess_d I Q p a b x y ↔ WFaccess_d I Q' p' a' b' x y)

/-- Pullback commutes with the full local Tarski evaluator, including
WF. WF witnesses use unchanged actual values x,y; all sets B are
quantified over in the same ambient ZF model. -/
theorem eval_renaming {N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G P T' : M.Domain}
    (d : RenamingData I N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G)
    (read : ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
      (M.PairMember I p a P ↔ M.PairMember I p' a' T'))
    {p p' a a'} (hp : M.PairMember I p p' F) (ha : M.PairMember I a a' G) :
    Eval_d I At As P Neg Con Ex WF Q p a ↔ Eval_d I At' As' T' Neg' Con' Ex' WF' Q' p' a' := by
  have hpN := d.nodes.1.1.input_mem_of_pairMember hp
  have hpN' := d.nodes.1.1.output_mem_of_pairMember hp
  have wfRead (q q' : M.Domain) (hq : M.PairMember I q q' F) :
      WFtest_d I As P Q p a q ↔ WFtest_d I As' T' Q' p' a' q' := by
    have edge x y : WFedge_d I As P Q p a q x y ↔ WFedge_d I As' T' Q' p' a' q' x y := by
      rw [wfedge_access, wfedge_access]
      constructor
      · rintro ⟨b,hb,hacc,ht⟩
        obtain ⟨b',hb',hbb'⟩ := d.assigns.1.1.2.2 b hb
        exact ⟨b',hb',(d.wfAccess p p' a a' b b' x y hp ha hbb').mp hacc,
          (read q q' b b' hq hbb').mp ht⟩
      · rintro ⟨b',hb',hacc,ht⟩
        obtain ⟨b,hb,hbb'⟩ := d.assigns.2 b' hb'
        exact ⟨b,hb,(d.wfAccess p p' a a' b b' x y hp ha hbb').mpr hacc,
          (read q q' b b' hq hbb').mpr ht⟩
    constructor <;> intro h B hB
    · obtain ⟨y,hy,hmin⟩ := h B hB
      exact ⟨y,hy,fun x hx he => hmin x hx ((edge x y).mpr he)⟩
    · obtain ⟨y,hy,hmin⟩ := h B hB
      exact ⟨y,hy,fun x hx he => hmin x hx ((edge x y).mp he)⟩
  constructor
  · rintro (h|⟨q,hpq,ht⟩|⟨U,hU,hall⟩|⟨q,hpq,b,hb,hacc,ht⟩|⟨q,hpq,hw⟩)
    · exact Or.inl ((d.atom p p' a a' hp ha).mp h)
    · obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q (d.negDomain p q hpN hpq)
      exact Or.inr (Or.inl ⟨q',(d.neg p p' q q' hp hqq').mp hpq,
        fun ht' => ht ((read q q' a a' hqq' ha).mpr ht')⟩)
    · obtain ⟨U',hU',_,back⟩ := d.con p p' U hp hU
      exact Or.inr (Or.inr (Or.inl ⟨U',hU',fun q' hq' => by
        obtain ⟨q,hq,hqq'⟩ := back q' hq'
        exact (read q q' a a' hqq' ha).mp (hall q hq)⟩))
    · obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q (d.exDomain p q hpN hpq)
      obtain ⟨b',hb',hbb'⟩ := d.assigns.1.1.2.2 b hb
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q',(d.ex p p' q q' hp hqq').mp hpq,b',hb',
        (d.access p p' a a' b b' hp ha hbb').mp hacc,(read q q' b b' hqq' hbb').mp ht⟩)))
    · obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q (d.wfDomain p q hpN hpq)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q',(d.wf p p' q q' hp hqq').mp hpq,(wfRead q q' hqq').mp hw⟩)))
  · rintro (h|⟨q',hpq,ht⟩|⟨U',hU',hall⟩|⟨q',hpq,b',hb',hacc,ht⟩|⟨q',hpq,hw⟩)
    · exact Or.inl ((d.atom p p' a a' hp ha).mpr h)
    · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.negDomain' p' q' hpN' hpq)
      exact Or.inr (Or.inl ⟨q,(d.neg p p' q q' hp hqq').mpr hpq,
        fun ht' => ht ((read q q' a a' hqq' ha).mp ht')⟩)
    · obtain ⟨U,hU,forw,_⟩ := d.con' p p' U' hp hU'
      exact Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => by
        obtain ⟨q',hq',hqq'⟩ := forw q hq
        exact (read q q' a a' hqq' ha).mpr (hall q' hq')⟩))
    · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.exDomain' p' q' hpN' hpq)
      obtain ⟨b,hb,hbb'⟩ := d.assigns.2 b' hb'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,(d.ex p p' q q' hp hqq').mpr hpq,b,hb,
        (d.access p p' a a' b b' hp ha hbb').mpr hacc,(read q q' b b' hqq' hbb').mpr ht⟩)))
    · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.wfDomain' p' q' hpN' hpq)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q,(d.wf p p' q q' hp hqq').mpr hpq,(wfRead q q' hqq').mpr hw⟩)))

/-- Full truth invariance under genuine native syntax and assignment
renaming, with arbitrary internal sentence/formula ranks and the actual
well-foundedness quantifier. -/
theorem truth_renaming (Z : M.Models ZF)
    {N N' As As' At At' K rk Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G T T' : M.Domain}
    (d : RenamingData I N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G)
    (hK : M.IsOrdinal K) (hSyn : Syntax_d I N K rk Neg Con Ex WF)
    (hT : Truth_d I N At As T Neg Con Ex WF Q)
    (hT' : Truth_d I N' At' As' T' Neg' Con' Ex' WF' Q') :
    ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
      (M.PairMember I p a T ↔ M.PairMember I p' a' T') := by
  obtain ⟨P,read⟩ := pullback_table I Z (T':=T') d.nodes.1.1 d.assigns.1.1
  have hP : Truth_d I N At As P Neg Con Ex WF Q := by
    intro p hp a ha
    obtain ⟨p',hp',hfp⟩ := d.nodes.1.1.2.2 p hp
    obtain ⟨a',ha',hga⟩ := d.assigns.1.1.2.2 a ha
    exact (read p p' a a' hfp hga).trans
      ((hT' p' hp' a' ha').trans (eval_renaming I d read hfp hga).symm)
  intro p p' a a' hp ha
  exact (truth_agree I Z hK hSyn hT hP p (d.nodes.1.1.input_mem_of_pairMember hp)
    a (d.assigns.1.1.input_mem_of_pairMember ha)).trans (read p p' a a' hp ha)

#print axioms truth_renaming
end RankedWFTruth
