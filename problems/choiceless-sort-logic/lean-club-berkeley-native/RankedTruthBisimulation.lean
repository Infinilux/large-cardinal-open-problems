import RankedTruthRenaming

/-!
Semantic invariance under a bijection of formula nodes and a possibly
many-to-many native assignment correspondence. This is needed when
the image vocabulary contains extra labels: unused values can be
forgotten, so the assignment map need not be injective. Every
quantifier has a genuine back-and-forth on legal variants, including
both value coordinates of Q_WF. The proof uses the least internal
bad formula rank, with actual ZF Separation.
-/
namespace RankedWFTruth
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention} (I : C.Interpretation M)

structure BisimData (N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G : M.Domain) : Prop where
  nodes : M.IsSetBijectionFromTo I F N N'
  assign_mem : ∀ a a', M.PairMember I a a' G → M.mem a As ∧ M.mem a' As'
  atom : ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
      (M.PairMember I p a At ↔ M.PairMember I p' a' At')
  neg : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
      (M.PairMember I p q Neg ↔ M.PairMember I p' q' Neg')
  ex : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
      (M.PairMember I p q Ex ↔ M.PairMember I p' q' Ex')
  wf : ∀ p p' q q', M.PairMember I p p' F → M.PairMember I q q' F →
      (M.PairMember I p q WF ↔ M.PairMember I p' q' WF')
  negDomain' : ∀ p q, M.mem p N' → M.PairMember I p q Neg' → M.mem q N'
  exDomain' : ∀ p q, M.mem p N' → M.PairMember I p q Ex' → M.mem q N'
  wfDomain' : ∀ p q, M.mem p N' → M.PairMember I p q WF' → M.mem q N'
  con : ∀ p p' U, M.PairMember I p p' F → M.PairMember I p U Con →
    ∃ U', M.PairMember I p' U' Con' ∧
      (∀ q, M.mem q U → ∃ q', M.mem q' U' ∧ M.PairMember I q q' F) ∧
      (∀ q', M.mem q' U' → ∃ q, M.mem q U ∧ M.PairMember I q q' F)
  con' : ∀ p p' U', M.PairMember I p p' F → M.PairMember I p' U' Con' →
    ∃ U, M.PairMember I p U Con ∧
      (∀ q, M.mem q U → ∃ q', M.mem q' U' ∧ M.PairMember I q q' F) ∧
      (∀ q', M.mem q' U' → ∃ q, M.mem q U ∧ M.PairMember I q q' F)
  accessF : ∀ p p' a a' b, M.PairMember I p p' F → M.PairMember I a a' G →
    (∃ q, M.PairMember I p q Ex) → M.mem b As → Access_d I Q p a b →
      ∃ b', M.mem b' As' ∧ M.PairMember I b b' G ∧ Access_d I Q' p' a' b'
  accessB : ∀ p p' a a' b', M.PairMember I p p' F → M.PairMember I a a' G →
    (∃ q, M.PairMember I p' q Ex') → M.mem b' As' → Access_d I Q' p' a' b' →
      ∃ b, M.mem b As ∧ M.PairMember I b b' G ∧ Access_d I Q p a b
  wfAccessF : ∀ p p' a a' b x y, M.PairMember I p p' F → M.PairMember I a a' G →
    (∃ q, M.PairMember I p q WF) → M.mem b As → WFaccess_d I Q p a b x y →
      ∃ b', M.mem b' As' ∧ M.PairMember I b b' G ∧ WFaccess_d I Q' p' a' b' x y
  wfAccessB : ∀ p p' a a' b' x y, M.PairMember I p p' F → M.PairMember I a a' G →
    (∃ q, M.PairMember I p' q WF') → M.mem b' As' → WFaccess_d I Q' p' a' b' x y →
      ∃ b, M.mem b As ∧ M.PairMember I b b' G ∧ WFaccess_d I Q p a b x y

set_predicate AgreeBisimRank_d / agreebisimrank_m (F G rk T T' i) in M using I :=
  ⟪∀ p p' a a', Formula.satisfies_orderedPairMem_iff(p,p',F) →
    Formula.satisfies_orderedPairMem_iff(a,a',G) →
    Formula.satisfies_orderedPairMem_iff(p,i,rk) →
    (Formula.satisfies_orderedPairMem_iff(p,a,T) ↔ Formula.satisfies_orderedPairMem_iff(p',a',T'))⟫

/-- The exact relation of matching assignments suffices to preserve
all truth, even with extra unused variables in the image vocabulary. -/
theorem truth_bisimulation (Z : M.Models ZF)
    {N N' As As' At At' K rk Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G T T' : M.Domain}
    (d : BisimData I N N' As As' At At' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G)
    (hK : M.IsOrdinal K) (hSyn : Syntax_d I N K rk Neg Con Ex WF)
    (hT : Truth_d I N At As T Neg Con Ex WF Q)
    (hT' : Truth_d I N' At' As' T' Neg' Con' Ex' WF' Q') :
    ∀ p p' a a', M.PairMember I p p' F → M.PairMember I a a' G →
      (M.PairMember I p a T ↔ M.PairMember I p' a' T') := by
  classical
  obtainₛ L,hL := ⟪i∈K | ¬ AgreeBisimRank_d(F,G,rk,T,T',i)⟫ using I
  have agree : ∀ i, M.mem i K → AgreeBisimRank_d I F G rk T T' i := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hsub : M.MemberSubset L K := fun j hj => ((hL j).mp hj).1
    obtain ⟨k,hk,hleast⟩ := hK.least_eq_l Z.1 hsub ⟨i,(hL i).mpr ⟨hi,hno⟩⟩
    have hkK := hsub k hk
    have ih : ∀ j, M.mem j k → AgreeBisimRank_d I F G rk T T' j := by
      intro j hj
      apply Classical.byContradiction
      intro hn
      have hjL := (hL j).mpr ⟨hK.transitive k hkK j hj,hn⟩
      obtain (e|lt) := hleast j hjL
      · exact hK.wellOrder.linear.irrefl k hkK (e ▸ hj)
      · exact hK.wellOrder.linear.irrefl k hkK (hK.wellOrder.linear.trans k hkK j (hK.transitive k hkK j hj) k hkK lt hj)
    apply ((hL k).mp hk).2
    intro p p' a a' hp ha hpk
    have hpN := d.nodes.1.1.input_mem_of_pairMember hp
    have hpN' := d.nodes.1.1.output_mem_of_pairMember hp
    have hAs := d.assign_mem a a' ha
    have child := hSyn.2 p hpN k hpk
    have lower (q q' b b' : M.Domain) (hq : ChildBelow_d I N rk k q)
        (hqq' : M.PairMember I q q' F) (hbb' : M.PairMember I b b' G) :
        M.PairMember I q b T ↔ M.PairMember I q' b' T' := by
      obtain ⟨_,j,hj,hqj⟩ := hq
      exact ih j hj q q' b b' hqq' hbb' hqj
    have wfRead (q q' : M.Domain) (hq : M.PairMember I q q' F)
        (hchild : ChildBelow_d I N rk k q) (he : M.PairMember I p q WF) (he' : M.PairMember I p' q' WF') :
        WFtest_d I As T Q p a q ↔ WFtest_d I As' T' Q' p' a' q' := by
      have edge x y : WFedge_d I As T Q p a q x y ↔ WFedge_d I As' T' Q' p' a' q' x y := by
        rw [wfedge_access,wfedge_access]
        constructor
        · rintro ⟨b,hb,hacc,ht⟩
          obtain ⟨b',hb',hbb',hacc'⟩ := d.wfAccessF p p' a a' b x y hp ha ⟨q,he⟩ hb hacc
          exact ⟨b',hb',hacc',(lower q q' b b' hchild hq hbb').mp ht⟩
        · rintro ⟨b',hb',hacc,ht⟩
          obtain ⟨b,hb,hbb',hacc'⟩ := d.wfAccessB p p' a a' b' x y hp ha ⟨q',he'⟩ hb' hacc
          exact ⟨b,hb,hacc',(lower q q' b b' hchild hq hbb').mpr ht⟩
      constructor <;> intro h B hB
      · obtain ⟨y,hy,hmin⟩ := h B hB
        exact ⟨y,hy,fun x hx he => hmin x hx ((edge x y).mpr he)⟩
      · obtain ⟨y,hy,hmin⟩ := h B hB
        exact ⟨y,hy,fun x hx he => hmin x hx ((edge x y).mp he)⟩
    refine (hT p hpN a hAs.1).trans (Iff.trans ?_ (hT' p' hpN' a' hAs.2).symm)
    constructor
    · rintro (h|⟨q,hpq,ht⟩|⟨U,hU,hall⟩|⟨q,hpq,b,hb,hacc,ht⟩|⟨q,hpq,hw⟩)
      · exact Or.inl ((d.atom p p' a a' hp ha).mp h)
      · have hchild := child.1 q hpq
        obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q hchild.1
        exact Or.inr (Or.inl ⟨q',(d.neg p p' q q' hp hqq').mp hpq,
          fun ht' => ht ((lower q q' a a' hchild hqq' ha).mpr ht')⟩)
      · obtain ⟨U',hU',_,back⟩ := d.con p p' U hp hU
        exact Or.inr (Or.inr (Or.inl ⟨U',hU',fun q' hq' => by
          obtain ⟨q,hq,hqq'⟩ := back q' hq'
          exact (lower q q' a a' (child.2.1 U hU q hq) hqq' ha).mp (hall q hq)⟩))
      · have hchild := child.2.2.1 q hpq
        obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q hchild.1
        obtain ⟨b',hb',hbb',hacc'⟩ := d.accessF p p' a a' b hp ha ⟨q,hpq⟩ hb hacc
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q',(d.ex p p' q q' hp hqq').mp hpq,b',hb',
          hacc',(lower q q' b b' hchild hqq' hbb').mp ht⟩)))
      · have hchild := child.2.2.2 q hpq
        obtain ⟨q',_,hqq'⟩ := d.nodes.1.1.2.2 q hchild.1
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q',(d.wf p p' q q' hp hqq').mp hpq,(wfRead q q' hqq' hchild hpq ((d.wf p p' q q' hp hqq').mp hpq)).mp hw⟩)))
    · rintro (h|⟨q',hpq,ht⟩|⟨U',hU',hall⟩|⟨q',hpq,b',hb',hacc,ht⟩|⟨q',hpq,hw⟩)
      · exact Or.inl ((d.atom p p' a a' hp ha).mpr h)
      · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.negDomain' p' q' hpN' hpq)
        have he := (d.neg p p' q q' hp hqq').mpr hpq
        exact Or.inr (Or.inl ⟨q,he,
          fun ht' => ht ((lower q q' a a' (child.1 q he) hqq' ha).mp ht')⟩)
      · obtain ⟨U,hU,forw,_⟩ := d.con' p p' U' hp hU'
        exact Or.inr (Or.inr (Or.inl ⟨U,hU,fun q hq => by
          obtain ⟨q',hq',hqq'⟩ := forw q hq
          exact (lower q q' a a' (child.2.1 U hU q hq) hqq' ha).mpr (hall q' hq')⟩))
      · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.exDomain' p' q' hpN' hpq)
        have he := (d.ex p p' q q' hp hqq').mpr hpq
        obtain ⟨b,hb,hbb',hacc'⟩ := d.accessB p p' a a' b' hp ha ⟨q',hpq⟩ hb' hacc
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q,he,b,hb,hacc',
          (lower q q' b b' (child.2.2.1 q he) hqq' hbb').mpr ht⟩)))
      · obtain ⟨q,_,hqq'⟩ := d.nodes.2 q' (d.wfDomain' p' q' hpN' hpq)
        have he := (d.wf p p' q q' hp hqq').mpr hpq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q,he,(wfRead q q' hqq' (child.2.2.2 q he) he hpq).mpr hw⟩)))
  intro p p' a a' hp ha
  obtain ⟨i,hi,hpi⟩ := hSyn.1.2.2 p (d.nodes.1.1.input_mem_of_pairMember hp)
  exact agree i hi p p' a a' hp ha hpi

#print axioms truth_bisimulation
end RankedWFTruth
