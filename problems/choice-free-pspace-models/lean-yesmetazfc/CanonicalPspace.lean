import YesMetaZFC.SetTheory.Card.Finite
import YesMetaZFC.SetTheory.Card.CountablePair
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Tachtsis–Wajch, Questions 11.1 and 11.12 (arXiv:2510.11935v1).
All sets, families, finite size bounds and countability witnesses belong
to the model. No internal choice assumption is used. -/

namespace TachtsisWajch
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate CountSub_d / countsub_m (ω X D) in M using I :=
  ⟪D ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,ω)⟫

set_predicate SigmaClosed_d / sigmaclosed_m (ω X) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) →
    (∀ D ∈ F, CountSub_d(ω,X,D)) →
    ∀ U, (∀ x, x ∈ U ↔ ∃ D ∈ F, x ∈ D) →
    Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

set_predicate Trans_d / trans_m (A D) in M :=
  ⟪∀ e ∈ A, ∃ x ∈ e, x ∈ D⟫

set_predicate Essential_d / essential_m (ω X A x) in M using I :=
  ⟪∃ D, CountSub_d(ω,X,D) ∧ Trans_d(A,D) ∧
    ∃ e ∈ A, x ∈ e ∧ x ∈ D ∧ ∀ y ∈ e, y ∈ D → Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

set_predicate EssentialSet_d / essentialset_m (ω X A U) in M using I :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∧ Essential_d(ω,X,A,x)⟫

set_predicate EdgeBound_d / edgebound_m (X A n) in M using I :=
  ⟪∀ e ∈ A, e ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(e,n)⟫

set_predicate FiniteEdges_d / finiteedges_m (ω X A) in M using I :=
  ⟪∀ e ∈ A, e ⊆ X ∧ Finite_d(ω,e)⟫

set_predicate TrimFamily_d / trimfamily_m (A x B) in M :=
  ⟪∀ a, a ∈ B ↔ ∃ e ∈ A, x ∈ e ∧ ∀ y, y ∈ a ↔ y ∈ e ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

set_predicate BoundFamily_d / boundfamily_m (A n B) in M using I :=
  ⟪∀ e, e ∈ B ↔ e ∈ A ∧ Formula.satisfies_cardinalLessOrEqual_iff(e,n)⟫

set_predicate BoundedEssentials_d / boundedessentials_m (ω X n) in M using I :=
  ⟪∀ A U, EdgeBound_d(X,A,n) → EssentialSet_d(ω,X,A,U) →
    Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

variable (Z : M.Models ZF)
include Z

theorem essential_set_exists {ω X A : M.Domain} :
    ∃ U, EssentialSet_d I ω X A U := by
  obtainₛ U, hU := ⟪x ∈ X | Essential_d(ω,X,A,x)⟫ using I
  exact ⟨U,hU⟩

theorem essential_unique {ω X A U V : M.Domain}
    (hU : EssentialSet_d I ω X A U) (hV : EssentialSet_d I ω X A V) : U = V :=
  Z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm)

theorem count_subset {ω D E : M.Domain} (h : M.CardinalLessOrEqual I E ω)
    (sub : M.MemberSubset D E) : M.CardinalLessOrEqual I D ω := by
  obtainₛ F,hF := ⟪D ↪ E⟫ using I via sub
  obtain ⟨G,hG⟩ := h
  exact ZF.exists_compositionInjection Z I hF hG

theorem trim_exists (I : 𝒞.Interpretation M) (A x : M.Domain) :
    ∃ B, TrimFamily_d A x B := by
  obtainₛ C, hC := ⟪e ∈ A | x ∈ e⟫
  obtainₛ B, hB, f, hf, hg := ⟪e ∈ C ↦ a | ∀ y, y ∈ a ↔ y ∈ e ∧ y ≠ x⟫ using I
  case total => exact fun e _ => ZF.erase_set_l Z x e
  case unique => exact fun _ _ a b h₁ h₂ => Z.1.eq_of_same_members a b (fun y => (h₁ y).trans (h₂ y).symm)
  refine ⟨B,fun a => ?_⟩
  constructor
  · rintro ha
    obtain ⟨e,he,her⟩ := (hB a).mp ha
    exact ⟨e,((hC e).mp he).1,((hC e).mp he).2,her⟩
  · rintro ⟨e,he,hx,ha⟩
    exact (hB a).mpr ⟨e,(hC e).mpr ⟨he,hx⟩,ha⟩

theorem trim_unique {A x B C : M.Domain}
    (hB : TrimFamily_d A x B) (hC : TrimFamily_d A x C) : B = C :=
  Z.1.eq_of_same_members B C (fun a => (hB a).trans (hC a).symm)

set_predicate TrimEssentials_d / trimessentials_m (ω X A x U) in M using I :=
  ⟪∃ B, TrimFamily_d(A,x,B) ∧ EssentialSet_d(ω,X,B,U)⟫

theorem trimessentials_exists {ω X A x : M.Domain} :
    ∃ U, TrimEssentials_d I ω X A x U := by
  obtain ⟨B,hB⟩ := trim_exists Z I A x
  obtain ⟨U,hU⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := B)
  exact ⟨U,B,hB,hU⟩

theorem trimessentials_unique {ω X A x U V : M.Domain}
    (hU : TrimEssentials_d I ω X A x U) (hV : TrimEssentials_d I ω X A x V) : U = V := by
  obtain ⟨B,hB,hU⟩ := hU
  obtain ⟨C,hC,hV⟩ := hV
  have h := trim_unique Z hB hC
  subst C
  exact essential_unique I Z hU hV

theorem count_image {ω C F G : M.Domain} (hω : M.IsOmega ω)
    (hC : M.CardinalLessOrEqual I C ω) (fn : M.IsSetFunctionFromTo I F C G)
    (onto : M.IsSetSurjectiveOnto I F C G) : M.CardinalLessOrEqual I G ω :=
  ZF.ordinal_image_bound_l I Z (hω.isOrdinal (ZF.modelsKP Z)) hC fn onto

/-- The union of all private hits of countable transversals of bounded-edge
families is countable.  Induction is on the model's actual natural numbers. -/
theorem bounded_essentials {ω X : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) :
    ∀ n, M.mem n ω → BoundedEssentials_d I ω X n := by
  apply hω.induction (fun n => BoundedEssentials_d I ω X n)
  · obtainₛ S,hS := ⟪n ∈ ω | BoundedEssentials_d(ω,X,n)⟫ using I
    exact ⟨S,hS⟩
  · intro n h0 A U hA hU
    obtain ⟨F,hF⟩ := KP.exists_empty (ZF.modelsKP Z)
    apply count_subset I Z (ZF.finite_countable_l I Z hω (ZF.finite_empty_l I Z hω hF))
    intro d hd
    obtain ⟨_,D,_,_,e,he,hde,_,_⟩ := (hU d).mp hd
    obtain ⟨f,hf⟩ := (hA e he).2
    obtain ⟨y,hy,_⟩ := hf.1.2.2 d hde
    exact (h0 y hy).elim
  · intro n hn ih s hs A U hA hU
    by_cases hne : ∃ C, CountSub_d I ω X C ∧ Trans_d A C
    · obtain ⟨C,hC,hitC⟩ := hne
      obtainₛ G, hG, F, fn, edges := ⟪x ∈ C ↦ V | TrimEssentials_d(ω,X,A,x,V)⟫ using I
      case total => exact fun x _ => trimessentials_exists I Z
      case unique => exact fun _ _ _ _ hV hW => trimessentials_unique I Z hV hW
      have countG := count_image I Z hω hC.2 fn
        (fun V hV => ((hG V).mp hV).imp fun x hx => ⟨hx.1,(edges x V).mpr hx⟩)
      have smallG : ∀ V, M.mem V G → CountSub_d I ω X V := by
        intro V hV
        obtain ⟨x,hx,B,hB,hV⟩ := (hG V).mp hV
        refine ⟨fun y hy => ((hV y).mp hy).1, ih B V ?_ hV⟩
        intro a ha
        obtain ⟨e,he,hxe,ha⟩ := (hB a).mp ha
        refine ⟨fun y hy => (hA e he).1 y ((ha y).mp hy).1, ?_⟩
        exact ZF.delete_bound_l I Z hs (hA e he).2 hxe ha
      obtain ⟨W,hW⟩ := KP.exists_union (ZF.modelsKP Z) G
      have countW := hσ G countG smallG W hW
      obtain ⟨R,hR⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) C W
      have countR := ZF.countable_union_two_l I Z hω hC.2 countW hR
      apply count_subset I Z countR
      intro d hd
      obtain ⟨_,D,hD,hitD,e,he,hde,hdD,hpriv⟩ := (hU d).mp hd
      by_cases hdC : M.mem d C
      · exact (hR d).mpr (Or.inl hdC)
      · obtain ⟨x,hxe,hxC⟩ := hitC e he
        have hxD : ¬M.mem x D := fun v => hdC ((hpriv x hxe v) ▸ hxC)
        obtain ⟨B,hB⟩ := trim_exists Z I A x
        obtain ⟨V,hV⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := B)
        have hVG : M.mem V G := (hG V).mpr ⟨x,hxC,B,hB,hV⟩
        have hitB : Trans_d B D := by
          intro a ha
          obtain ⟨f,hf,_,ha⟩ := (hB a).mp ha
          obtain ⟨y,hyf,hyD⟩ := hitD f hf
          exact ⟨y,(ha y).mpr ⟨hyf,fun eq => hxD (eq ▸ hyD)⟩,hyD⟩
        obtain ⟨a,ha⟩ := ZF.erase_set_l Z x e
        have haB := (hB a).mpr ⟨e,he,hxe,ha⟩
        have hdx : d ≠ x := fun eq => hxD (eq ▸ hdD)
        exact (hR d).mpr (Or.inr ((hW d).mpr ⟨V,hVG,
          (hV d).mpr ⟨hD.1 d hdD,D,hD,hitB,a,haB,(ha d).mpr ⟨hde,hdx⟩,hdD,
            fun y hy hyD => hpriv y ((ha y).mp hy).1 hyD⟩⟩))
    · obtain ⟨F,hF⟩ := KP.exists_empty (ZF.modelsKP Z)
      apply count_subset I Z (ZF.finite_countable_l I Z hω (ZF.finite_empty_l I Z hω hF))
      intro x hx
      obtain ⟨_,D,hD,hT,_⟩ := (hU x).mp hx
      exact (hne ⟨D,hD,hT⟩).elim


set_predicate BoundEssentials_d / boundessentials_m (ω X A n U) in M using I :=
  ⟪∃ B, BoundFamily_d(A,n,B) ∧ EssentialSet_d(ω,X,B,U)⟫

theorem boundessentials_exists {ω X A n : M.Domain} :
    ∃ U, BoundEssentials_d I ω X A n U := by
  obtainₛ B,hB := ⟪e ∈ A | Formula.satisfies_cardinalLessOrEqual_iff(e,n)⟫ using I
  obtain ⟨U,hU⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := B)
  exact ⟨U,B,hB,hU⟩

theorem boundessentials_unique {ω X A n U V : M.Domain}
    (hU : BoundEssentials_d I ω X A n U) (hV : BoundEssentials_d I ω X A n V) : U = V := by
  obtain ⟨B,hB,hU⟩ := hU
  obtain ⟨C,hC,hV⟩ := hV
  have h := Z.1.eq_of_same_members B C (fun e => (hB e).trans (hC e).symm)
  subst C
  exact essential_unique I Z hU hV

theorem essentials_countable {ω X A U : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) (hA : FiniteEdges_d I ω X A)
    (hU : EssentialSet_d I ω X A U) : M.CardinalLessOrEqual I U ω := by
  obtainₛ G, hG, F, fn, edges := ⟪n ∈ ω ↦ V | BoundEssentials_d(ω,X,A,n,V)⟫ using I
  case total => exact fun _ _ => boundessentials_exists I Z
  case unique => exact fun _ _ _ _ => boundessentials_unique I Z
  obtainₛ identity, hid := ⟪idₛ(ω)⟫ using I
  have countG := count_image I Z hω ⟨identity,hid.1⟩ fn
    (fun V hV => ((hG V).mp hV).imp fun n hn => ⟨hn.1,(edges n V).mpr hn⟩)
  have smallG : ∀ V, M.mem V G → CountSub_d I ω X V := by
    intro V hV
    obtain ⟨n,hn,B,hB,hV⟩ := (hG V).mp hV
    refine ⟨fun x hx => ((hV x).mp hx).1,bounded_essentials I Z hω hσ n hn B V ?_ hV⟩
    intro e he
    obtain ⟨heA,heN⟩ := (hB e).mp he
    exact ⟨(hA e heA).1,heN⟩
  obtain ⟨W,hW⟩ := KP.exists_union (ZF.modelsKP Z) G
  apply count_subset I Z (hσ G countG smallG W hW)
  intro d hd
  obtain ⟨hxd,D,hD,hitD,e,he,hde,hdD,hpriv⟩ := (hU d).mp hd
  obtain ⟨n,hn,heN⟩ := (hA e he).2
  obtainₛ B,hB := ⟪a ∈ A | Formula.satisfies_cardinalLessOrEqual_iff(a,n)⟫ using I
  obtain ⟨V,hV⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := B)
  have hVG := (hG V).mpr ⟨n,hn,B,hB,hV⟩
  exact (hW d).mpr ⟨V,hVG,(hV d).mpr ⟨hxd,D,hD,
    fun a ha => hitD a ((hB a).mp ha).1,e,(hB e).mpr ⟨he,heN⟩,hde,hdD,hpriv⟩⟩

set_predicate SmallIntersection_d / smallintersection_m (D e n) in M using I :=
  ⟪∃ R, (∀ x, x ∈ R ↔ x ∈ D ∧ x ∈ e) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R,n)⟫

set_predicate HitBound_d / hitbound_m (ω X A e n) in M using I :=
  ⟪∃ D, CountSub_d(ω,X,D) ∧ Trans_d(A,D) ∧ SmallIntersection_d(D,e,n)⟫

/-- If a countable transversal exists, the set of private hits is itself a transversal.
Instead of scanning a whole enumeration, minimize the finite number of hits
of a chosen edge. This is the finite private-edge argument in internal ZF. -/
theorem essentials_transversal {ω X A U C : M.Domain} (hω : M.IsOmega ω)
    (hA : FiniteEdges_d I ω X A) (hU : EssentialSet_d I ω X A U)
    (hC : CountSub_d I ω X C) (hitC : Trans_d A C) : Trans_d A U := by
  intro e heA
  obtain ⟨n,hn,hbound⟩ := (hA e heA).2
  obtainₛ R,hR := ⟪x ∈ C | x ∈ e⟫
  have hRbound : M.CardinalLessOrEqual I R n := by
    obtainₛ f,hf := ⟪R ↪ e⟫ using I via (fun x hx => ((hR x).mp hx).2)
    obtain ⟨g,hg⟩ := hbound
    exact ZF.exists_compositionInjection Z I hf hg
  obtainₛ S,hS := ⟪k ∈ ω | HitBound_d(ω,X,A,e,k)⟫ using I
  have hnS := (hS n).mpr ⟨hn,C,hC,hitC,R,hR,hRbound⟩
  obtain ⟨m,hmS,hmin⟩ := (hω.isOrdinal (ZF.modelsKP Z)).least_eq_l Z.1
    (fun k hk => ((hS k).mp hk).1) ⟨n,hnS⟩
  obtain ⟨hmω,D,hD,hitD,T,hT,hTb⟩ := (hS m).mp hmS
  obtain ⟨d,hde,hdD⟩ := hitD e heA
  have hdT := (hT d).mpr ⟨hdD,hde⟩
  have hmne : ∃ i, M.mem i m := by
    obtain ⟨f,hf⟩ := hTb
    obtain ⟨i,hi,_⟩ := hf.1.2.2 d hdT
    exact ⟨i,hi⟩
  obtain ⟨k,hkω,hpred⟩ := hω.exists_predecessor_of_mem_of_nonempty Z hmω hmne
  refine ⟨d,hde,?_⟩
  apply Classical.byContradiction
  intro hdu
  obtainₛ D',hD' := ⟪y ∈ D | y ≠ d⟫
  have hD'sub : M.MemberSubset D' D := fun y hy => ((hD' y).mp hy).1
  have countD' : CountSub_d I ω X D' := ⟨fun y hy => hD.1 y (hD'sub y hy),count_subset I Z hD.2 hD'sub⟩
  have hitD' : Trans_d A D' := by
    intro a ha
    by_cases hhit : ∃ y, M.mem y a ∧ M.mem y D'
    · exact hhit
    · exfalso
      apply hdu
      have priv : ∀ y, M.mem y a → M.mem y D → y = d := by
        intro y hya hyD
        apply Classical.byContradiction; intro hneq
        exact hhit ⟨y,hya,(hD' y).mpr ⟨hyD,hneq⟩⟩
      obtain ⟨y,hya,hyD⟩ := hitD a ha
      have hda : M.mem d a := priv y hya hyD ▸ hya
      exact (hU d).mpr ⟨hD.1 d hdD,D,hD,hitD,a,ha,hda,hdD,priv⟩
  obtainₛ T',hT' := ⟪y ∈ T | y ≠ d⟫
  have hTb' := ZF.delete_bound_l I Z hpred hTb hdT hT'
  have hT'inter : ∀ y, M.mem y T' ↔ M.mem y D' ∧ M.mem y e := by
    intro y
    constructor
    · intro hy
      obtain ⟨hy,hneq⟩ := (hT' y).mp hy
      obtain ⟨hyD,hye⟩ := (hT y).mp hy
      exact ⟨(hD' y).mpr ⟨hyD,hneq⟩,hye⟩
    · rintro ⟨hyD',hye⟩
      obtain ⟨hyD,hneq⟩ := (hD' y).mp hyD'
      exact (hT' y).mpr ⟨(hT y).mpr ⟨hyD,hye⟩,hneq⟩
  have hkS := (hS k).mpr ⟨hkω,D',countD',hitD',T',hT'inter,hTb'⟩
  rcases hmin k hkS with eq | hmk
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) m (eq ▸ hpred.predecessor_mem)
  · exact (hω.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.irrefl m hmω
      ((hω.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.trans m hmω k hkω m hmω hmk hpred.predecessor_mem)


/-- Definition 3.1(iv) for the actual finite-subset carrier. -/
set_predicate FiniteCarrier_d / finitecarrier_m (ω X P) in M using I :=
  ⟪∀ y, y ∈ P ↔ y ⊆ X ∧ Finite_d(ω,y)⟫

set_predicate Avoids_d / avoids_m (p z) in M :=
  ⟪∀ x ∈ p, x ∉ z⟫

set_predicate BasicIncluded_d / basicincluded_m (P p z V) in M :=
  ⟪∀ y ∈ P, p ⊆ y → Avoids_d(y,z) → y ∈ V⟫

set_predicate Open_d / open_m (ω X P V) in M using I :=
  ⟪V ⊆ P ∧ ∀ p ∈ V, ∃ z, CountSub_d(ω,X,z) ∧ Avoids_d(p,z) ∧
    BasicIncluded_d(P,p,z,V)⟫

/-- A P-space means that each internal countable family of opens has
an open intersection; the intersection of the empty family is P. -/
set_predicate Pspace_d / pspace_m (ω X P) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) →
    (∀ V ∈ F, Open_d(ω,X,P,V)) →
    ∀ W, (∀ y, y ∈ W ↔ y ∈ P ∧ ∀ V ∈ F, y ∈ V) → Open_d(ω,X,P,W)⟫

set_predicate BadEdge_d / badedge_m (P p V e) in M :=
  ⟪e ∈ P ∧ ∃ y ∈ P, p ⊆ y ∧ y ∉ V ∧
    ∀ x, x ∈ e ↔ x ∈ y ∧ x ∉ p⟫

set_predicate BadFamily_d / badfamily_m (P p V A) in M :=
  ⟪∀ e, e ∈ A ↔ BadEdge_d(P,p,V,e)⟫

set_predicate CanonicalBad_d / canonicalbad_m (ω X P p V U) in M using I :=
  ⟪∃ A, BadFamily_d(P,p,V,A) ∧ EssentialSet_d(ω,X,A,U)⟫

theorem canonical_bad_exists {ω X P p V : M.Domain} :
    ∃ U, CanonicalBad_d I ω X P p V U := by
  obtainₛ A,hA := ⟪e ∈ P | BadEdge_d(P,p,V,e)⟫
  obtain ⟨U,hU⟩ := essential_set_exists I Z (ω := ω) (X := X) (A := A)
  exact ⟨U,A,fun e => ⟨fun he => ((hA e).mp he).2,fun he => (hA e).mpr ⟨he.1,he⟩⟩,hU⟩

theorem canonical_bad_unique {ω X P p V U U' : M.Domain}
    (hU : CanonicalBad_d I ω X P p V U) (hU' : CanonicalBad_d I ω X P p V U') : U = U' := by
  obtain ⟨A,hA,hU⟩ := hU
  obtain ⟨B,hB,hU'⟩ := hU'
  have h := Z.1.eq_of_same_members A B (fun e => (hA e).trans (hB e).symm)
  subst B
  exact essential_unique I Z hU hU'

theorem finite_carrier_exists {ω X : M.Domain} :
    ∃ P, FiniteCarrier_d I ω X P := by
  obtain ⟨Q,hQ⟩ := ZF.exists_powerSet Z X
  obtainₛ P,hP := ⟪y ∈ Q | Finite_d(ω,y)⟫ using I
  exact ⟨P,fun y => ((hP y).trans (and_congr (hQ y) Iff.rfl))⟩

theorem canonical_neighborhood {ω X P p V U : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) (hP : FiniteCarrier_d I ω X P)
    (hpV : M.mem p V) (hV : Open_d I ω X P V)
    (hU : CanonicalBad_d I ω X P p V U) :
    CountSub_d I ω X U ∧ Avoids_d p U ∧ BasicIncluded_d P p U V := by
  obtain ⟨A,hA,hU⟩ := hU
  have hfin : FiniteEdges_d I ω X A := fun e he => (hP e).mp ((hA e).mp he).1
  have countU := essentials_countable I Z hω hσ hfin hU
  obtain ⟨z,hz,disj,basic⟩ := hV.2 p hpV
  have hitz : Trans_d A z := by
    intro e he
    obtain ⟨_,y,hy,hpy,hyV,he⟩ := (hA e).mp he
    apply Classical.byContradiction
    intro hh
    apply hyV
    apply basic y hy hpy
    intro x hxy hxz
    have hxp : ¬ M.mem x p := fun v => disj x v hxz
    exact hh ⟨x,(he x).mpr ⟨hxy,hxp⟩,hxz⟩
  have hitU := essentials_transversal I Z hω hfin hU hz hitz
  refine ⟨⟨fun x hx => ((hU x).mp hx).1,countU⟩,?_,?_⟩
  · intro x hxp hxU
    obtain ⟨_,_,_,_,e,he,hxe,_,_⟩ := (hU x).mp hxU
    obtain ⟨_,y,_,_,_,hdiff⟩ := (hA e).mp he
    exact ((hdiff x).mp hxe).2 hxp
  · intro y hy hpy disjYU
    apply Classical.byContradiction
    intro hyV
    obtainₛ e,he := ⟪x ∈ y | x ∉ p⟫
    have heY : M.MemberSubset e y := fun x hx => ((he x).mp hx).1
    have heP : M.mem e P := (hP e).mpr ⟨fun x hx => ((hP y).mp hy).1 x (heY x hx),
      ZF.finite_subset_l I Z ((hP y).mp hy).2 heY⟩
    have heA := (hA e).mpr ⟨heP,y,hy,hpy,hyV,he⟩
    obtain ⟨x,hxe,hxU⟩ := hitU e heA
    exact disjYU x (heY x hxe) hxU

theorem sigmaClosed_pspace {ω X P : M.Domain} (hω : M.IsOmega ω)
    (hσ : SigmaClosed_d I ω X) (hP : FiniteCarrier_d I ω X P) :
    Pspace_d I ω X P := by
  intro F countF hF W hW
  refine ⟨fun y hy => ((hW y).mp hy).1,?_⟩
  intro p hp
  have hp' := (hW p).mp hp
  obtainₛ G,hG,f,hf,reads := ⟪V ∈ F ↦ U | CanonicalBad_d(ω,X,P,p,V,U)⟫ using I
  case total => exact fun _ _ => canonical_bad_exists I Z
  case unique => exact fun _ _ _ _ => canonical_bad_unique I Z
  have countG := count_image I Z hω countF hf
    (fun U hu => ((hG U).mp hu).imp fun V hv => ⟨hv.1,(reads V U).mpr hv⟩)
  have spec : ∀ U, M.mem U G → CountSub_d I ω X U ∧ Avoids_d p U := by
    intro U hU
    obtain ⟨V,hV,canon⟩ := (hG U).mp hU
    exact ⟨(canonical_neighborhood I Z hω hσ hP (hp'.2 V hV) (hF V hV) canon).1,
      (canonical_neighborhood I Z hω hσ hP (hp'.2 V hV) (hF V hV) canon).2.1⟩
  obtain ⟨z,hz⟩ := KP.exists_union (ZF.modelsKP Z) G
  refine ⟨z,⟨fun x hx => by
      obtain ⟨U,hU,hxU⟩ := (hz x).mp hx
      exact (spec U hU).1.1 x hxU,
    hσ G countG (fun U hU => (spec U hU).1) z hz⟩,
    fun x hxp hxz => by
      obtain ⟨U,hU,hxU⟩ := (hz x).mp hxz
      exact (spec U hU).2 x hxp hxU,?_⟩
  intro y hy hpy disj
  refine (hW y).mpr ⟨hy,?_⟩
  intro V hV
  obtain ⟨U,hU,hread⟩ := hf.2.2 V hV
  have canon := ((reads V U).mp hread).2
  have inc := (canonical_neighborhood I Z hω hσ hP (hp'.2 V hV) (hF V hV) canon).2.2
  exact inc y hy hpy (fun x hxy hxU => disj x hxy ((hz x).mpr ⟨U,hU,hxU⟩))

set_predicate BasicZero_d / basiczero_m (P D V) in M :=
  ⟪∀ y, y ∈ V ↔ y ∈ P ∧ Avoids_d(y,D)⟫

theorem basiczero_exists {P D : M.Domain} :
    ∃ V, BasicZero_d P D V := by
  obtainₛ V,hV := ⟪y ∈ P | Avoids_d(y,D)⟫
  exact ⟨V,hV⟩

theorem basiczero_unique {P D V W : M.Domain} (hV : BasicZero_d P D V)
    (hW : BasicZero_d P D W) : V = W :=
  Z.1.eq_of_same_members V W (fun y => (hV y).trans (hW y).symm)

omit Z in
theorem basiczero_open {ω X P D V : M.Domain} (hD : CountSub_d I ω X D)
    (hV : BasicZero_d P D V) : Open_d I ω X P V :=
  ⟨fun y hy => ((hV y).mp hy).1,fun p hp =>
    ⟨D,hD,((hV p).mp hp).2,fun y hy _ disj => (hV y).mpr ⟨hy,disj⟩⟩⟩

theorem pspace_sigmaClosed {ω X P : M.Domain} (hω : M.IsOmega ω)
    (hP : FiniteCarrier_d I ω X P) (hps : Pspace_d I ω X P) :
    SigmaClosed_d I ω X := by
  intro F countF hF U hU
  obtainₛ G,hG,f,hf,reads := ⟪D ∈ F ↦ V | BasicZero_d(P,D,V)⟫ using I
  case total => exact fun D _ => basiczero_exists Z
  case unique => exact fun _ _ _ _ => basiczero_unique Z
  have countG := count_image I Z hω countF hf
    (fun V hV => ((hG V).mp hV).imp fun D hD => ⟨hD.1,(reads D V).mpr hD⟩)
  have openG : ∀ V, M.mem V G → Open_d I ω X P V := by
    intro V hV
    obtain ⟨D,hD,hV'⟩ := (hG V).mp hV
    exact basiczero_open I (hF D hD) hV'
  obtainₛ W,hW := ⟪y ∈ P | ∀ V ∈ G, y ∈ V⟫
  have openW := hps G countG openG W hW
  obtain ⟨e,he⟩ := KP.exists_empty (ZF.modelsKP Z)
  have heP := (hP e).mpr ⟨fun x hx => (he x hx).elim,ZF.finite_empty_l I Z hω he⟩
  have heW : M.mem e W := (hW e).mpr ⟨heP,fun V hV => by
    obtain ⟨D,_,hV'⟩ := (hG V).mp hV
    exact (hV' e).mpr ⟨heP,fun x hx => (he x hx).elim⟩⟩
  obtain ⟨z,hz,_,hbase⟩ := openW.2 e heW
  apply count_subset I Z hz.2
  intro x hx
  obtain ⟨D,hD,hxD⟩ := (hU x).mp hx
  apply Classical.byContradiction
  intro hxz
  obtainₛ y,hy := ⟪{x}⟫
  have hyfin : Finite_d I ω y := ZF.finite_insert_l I Z hω (ZF.finite_empty_l I Z hω he)
    (fun v => (hy v).trans ⟨Or.inr,fun h => h.elim (fun hv => (he v hv).elim) id⟩)
  have hyP : M.mem y P := (hP y).mpr ⟨fun v hv => (hy v).mp hv ▸ (hF D hD).1 x hxD,hyfin⟩
  have hyW := hbase y hyP (fun v hv => (he v hv).elim) (fun v hv => (hy v).mp hv ▸ hxz)
  obtain ⟨V,hV,hread⟩ := hf.2.2 D hD
  have hyV := ((hW y).mp hyW).2 V hV
  exact (((((reads D V).mp hread).2) y).mp hyV).2 x ((hy x).mpr rfl) hxD

theorem local_criterion {ω X P : M.Domain} (hω : M.IsOmega ω)
    (hP : FiniteCarrier_d I ω X P) :
    Pspace_d I ω X P ↔ SigmaClosed_d I ω X :=
  ⟨pspace_sigmaClosed I Z hω hP,fun h => sigmaClosed_pspace I Z hω h hP⟩


set_predicate CUC_d / cuc_m (ω) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) →
    (∀ D ∈ F, Formula.satisfies_cardinalLessOrEqual_iff(D,ω)) →
    ∀ U, (∀ x, x ∈ U ↔ ∃ D ∈ F, x ∈ D) →
    Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

set_predicate PS0_d / ps0_m (ω) in M using I :=
  ⟪∀ X, ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) →
    ∃ P, FiniteCarrier_d(ω,X,P) ∧ Pspace_d(ω,X,P)⟫

set_predicate PS1_d / ps1_m (ω) in M using I :=
  ⟪∀ X, ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) →
    ∃ Y, Y ⊆ X ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(Y,ω) ∧
    ∃ P, FiniteCarrier_d(ω,Y,P) ∧ Pspace_d(ω,Y,P)⟫

omit Z in
theorem cuc_local {ω X : M.Domain} (h : CUC_d I ω) : SigmaClosed_d I ω X :=
  fun F hF count U hU => h F hF (fun D hD => (count D hD).2) U hU

theorem question_11_1 {ω : M.Domain} (hω : M.IsOmega ω)
    (h : CUC_d I ω) : PS0_d I ω := by
  intro X _
  obtain ⟨P,hP⟩ := finite_carrier_exists I Z (ω := ω) (X := X)
  exact ⟨P,hP,sigmaClosed_pspace I Z hω (cuc_local I h) hP⟩

omit Z in
theorem ps0_ps1 {ω : M.Domain} (h : PS0_d I ω) : PS1_d I ω :=
  fun X hX => ⟨X,fun _ hx => hx,hX,h X hX⟩

theorem ps1_cuc {ω : M.Domain} (hω : M.IsOmega ω) (h : PS1_d I ω) : CUC_d I ω := by
  intro F hF count U hU
  apply Classical.byContradiction
  intro hn
  obtain ⟨Y,hY,hYn,P,hP,hps⟩ := h U hn
  have hσ := pspace_sigmaClosed I Z hω hP hps
  obtainₛ G,hG,f,hf,reads := ⟪D ∈ F ↦ E | ∀ x, x ∈ E ↔ x ∈ D ∧ x ∈ Y⟫ using I
  case total =>
    intro D _
    obtainₛ E,hE := ⟪x ∈ D | x ∈ Y⟫
    exact ⟨E,hE⟩
  case unique => exact fun _ _ E E' h₁ h₂ => Z.1.eq_of_same_members E E' (fun x => (h₁ x).trans (h₂ x).symm)
  have countG := count_image I Z hω hF hf
    (fun E hE => ((hG E).mp hE).imp fun D hd => ⟨hd.1,(reads D E).mpr hd⟩)
  have smallG : ∀ E, M.mem E G → CountSub_d I ω Y E := by
    intro E hE
    obtain ⟨D,hD,hE⟩ := (hG E).mp hE
    exact ⟨fun x hx => ((hE x).mp hx).2,count_subset I Z (count D hD) (fun x hx => ((hE x).mp hx).1)⟩
  have unionY : ∀ x, M.mem x Y ↔ ∃ E, M.mem E G ∧ M.mem x E := by
    intro x
    constructor
    · intro hx
      obtain ⟨D,hD,hxD⟩ := (hU x).mp (hY x hx)
      obtain ⟨E,hE,read⟩ := hf.2.2 D hD
      exact ⟨E,hE,(((reads D E).mp read).2 x).mpr ⟨hxD,hx⟩⟩
    · rintro ⟨E,hE,hx⟩
      exact (smallG E hE).1 x hx
  exact hYn (hσ G countG smallG Y unionY)

/-- Source Question 11.12: both implications of Theorem 7.4(b) reverse. -/
theorem question_11_12 {ω : M.Domain} (hω : M.IsOmega ω) :
    (CUC_d I ω ↔ PS0_d I ω) ∧ (CUC_d I ω ↔ PS1_d I ω) ∧
      (PS0_d I ω ↔ PS1_d I ω) :=
  ⟨⟨question_11_1 I Z hω,fun h => ps1_cuc I Z hω (ps0_ps1 I h)⟩,
    ⟨fun h => ps0_ps1 I (question_11_1 I Z hω h),ps1_cuc I Z hω⟩,
    ⟨ps0_ps1 I,fun h => question_11_1 I Z hω (ps1_cuc I Z hω h)⟩⟩

end TachtsisWajch

#print axioms TachtsisWajch.bounded_essentials
#print axioms TachtsisWajch.essentials_countable
#print axioms TachtsisWajch.essentials_transversal
#print axioms TachtsisWajch.local_criterion
#print axioms TachtsisWajch.question_11_1
#print axioms TachtsisWajch.question_11_12
