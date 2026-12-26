import Goldberg.RankIndexBound
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! A choice-free ordinal product bound. If all wellordered quotients of
A have order type below κ, and κ is at most an infinite wellordered
cardinal α, an internal surjection A × α → μ cannot have μ a strictly
larger initial ordinal. The proof canonically enumerates the sections,
not a chosen family of section witnesses. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate ProductValue / productValue_m[𝒞] (p i y f) in M using I :=
  ⟪∃ t, pairCodes(t,p,i) ∧ rd_entry0_sat_l(t,y,f)⟫

set_predicate ProductSection / productSection_m[𝒞] (A i f S) in M using I :=
  ⟪∀ y, y ∈ S ↔ ∃ a ∈ A, ProductValue(a,i,y,f)⟫

set_predicate SectionRank / sectionRank_m[𝒞] (A i y j f) in M using I :=
  ⟪∃ S τ g, ProductSection(A,i,f,S) ∧ Or_subset_rank_d(S,τ,g) ∧ rd_entry0_sat_l(y,j,g)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem productValue_of_pair {A α D μ f a i : M.Domain}
    (prod : M.IsCartesianProduct J D A α) (fn : M.IsSetFunctionFromTo J f D μ)
    (aa : M.mem a A) (ia : M.mem i α) : ∃ y, M.mem y μ ∧ ProductValue J a i y f := by
  obtain ⟨p,pair⟩ := (J).total a i
  obtain ⟨y,ym,py⟩ := fn.2.2 p ((prod p).mpr ⟨a,aa,i,ia,pair⟩)
  exact ⟨y,ym,p,pair,py⟩

theorem productValue_unique {D μ f a i y v : M.Domain}
    (fn : M.IsSetFunctionFromTo J f D μ)
    (h : ProductValue J a i y f) (h' : ProductValue J a i v f) : y = v := by
  obtain ⟨p,hp,py⟩ := h
  obtain ⟨q,hq,qv⟩ := h'
  obtain rfl := (J).unique hp hq
  exact fn.1.2 p y v py qv

theorem product_section_onto {A α D μ f i : M.Domain}
    (prod : M.IsCartesianProduct J D A α) (fn : M.IsSetFunctionFromTo J f D μ)
    (ia : M.mem i α) : ∃ S, ProductSection J A i f S ∧ M.MemberSubset S μ ∧ ModelOnto z A S := by
  obtainₛ S,hS := ⟪y ∈ μ | ∃ a ∈ A, ProductValue(a,i,y,f)⟫ using J
  have secSpec : ProductSection J A i f S := fun y => (hS y).trans ⟨And.right,fun h =>
    ⟨h.elim fun a ha => ha.2.elim fun p hp => fn.output_mem_of_pairMember hp.2,h⟩⟩
  have sub : M.MemberSubset S μ := fun y hy => ((hS y).mp hy).1
  obtainₛ g,gf,read := ⟪a ∈ A ↦ y ∈ S | ProductValue(a,i,y,f)⟫ using J
  · intro a aa
    obtain ⟨y,_,h⟩ := productValue_of_pair z prod fn aa ia
    exact ⟨y,h⟩
  · intro a _ x y h h'
    exact productValue_unique z fn h h'
  · intro a y aa h
    exact (secSpec y).mpr ⟨a,aa,h⟩
  · exact ⟨S,secSpec,sub,g,gf,fun y hy => by
      obtain ⟨a,aa,av⟩ := (secSpec y).mp hy
      exact ⟨a,aa,(read a y).mpr ⟨aa,av⟩⟩⟩

/-- For each section the rank graph exists and its domain ordinal is
strictly below κ. -/
theorem sectionRank_exists {A α D μ f κ i y : M.Domain}
    (prod : M.IsCartesianProduct J D A α) (fn : M.IsSetFunctionFromTo J f D μ)
    (oμ : M.IsOrdinal μ) (oκ : M.IsOrdinal κ)
    (short : ∀ τ, M.IsOrdinal τ → M.MemberSubset κ τ → ¬ModelOnto z A τ)
    (ia : M.mem i α) (inSec : ∃ a, M.mem a A ∧ ProductValue J a i y f) :
    ∃ j, M.mem j κ ∧ SectionRank J A i y j f := by
  obtain ⟨S,sec,sub,onto⟩ := product_section_onto z prod fn ia
  obtain ⟨τ,g,rank⟩ := or_subset_rank_l J z oμ sub
  have tk : M.mem τ κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rank.1 oκ with eq | lt | gt
    · exact (short τ rank.1 (eq ▸ fun _ h => h)
        (modelOnto_comp z onto ⟨g,rank.2.1.1.1,rank.2.1.2⟩)).elim
    · exact lt
    · exact (short τ rank.1 (rank.1.transitive κ gt)
        (modelOnto_comp z onto ⟨g,rank.2.1.1.1,rank.2.1.2⟩)).elim
  obtain ⟨j,jt,yj⟩ := rank.2.1.1.1.2.2 y ((sec y).mpr inSec)
  exact ⟨j,oκ.transitive τ tk j jt,S,τ,g,sec,rank,yj⟩

theorem sectionRank_injective {A μ f D i y y' j : M.Domain}
    (fn : M.IsSetFunctionFromTo J f D μ) (oμ : M.IsOrdinal μ)
    (h : SectionRank J A i y j f) (h' : SectionRank J A i y' j f) : y = y' := by
  obtain ⟨S,τ,g,sec,rank,yj⟩ := h
  obtain ⟨S',τ',g',sec',rank',y'j⟩ := h'
  obtain rfl := z.1.eq_of_same_members S S' (fun v => (sec v).trans (sec' v).symm)
  have sub : M.MemberSubset S μ := fun v hv => by
    obtain ⟨a,_,p,_,pv⟩ := (sec v).mp hv
    exact fn.output_mem_of_pairMember pv
  obtain ⟨k,_,yk⟩ := rank'.2.1.1.1.2.2 y (rank.2.1.1.1.input_mem_of_pairMember yj)
  have eq := or_subset_rank_restrict_l J z oμ
    (fun v => ⟨fun h => ⟨h,sub v h⟩,And.left⟩) rank rank' yj yk
  exact rank'.2.1.1.2 y y' j (eq.symm ▸ yk) y'j

/-- Every section coordinate has a unique ordinal rank. It follows
from the comparison of literally the same ordinal subset, not from
the existence of a choice of enumerations. -/
theorem sectionRank_unique {A μ f D i y j j' : M.Domain}
    (fn : M.IsSetFunctionFromTo J f D μ) (oμ : M.IsOrdinal μ)
    (h : SectionRank J A i y j f) (h' : SectionRank J A i y j' f) : j = j' := by
  obtain ⟨S,τ,g,sec,rank,yj⟩ := h
  obtain ⟨S',τ',g',sec',rank',y'j⟩ := h'
  obtain rfl := z.1.eq_of_same_members S S' (fun v => (sec v).trans (sec' v).symm)
  have sub : M.MemberSubset S μ := fun v hv => by
    obtain ⟨a,_,p,_,pv⟩ := (sec v).mp hv
    exact fn.output_mem_of_pairMember pv
  exact or_subset_rank_restrict_l J z oμ
    (fun v => ⟨fun h => ⟨h,sub v h⟩,And.left⟩) rank rank' yj y'j

/-- A strictly larger cardinal cannot be a quotient of this product.
A canonical injection into α×α chooses *least section index*, then
the ordinal rank of the value in that secSpec. -/
theorem no_onto_product_of_small_sections {ω A α κ μ D : M.Domain}
    (hw : M.IsOmega ω) (ca : M.IsInfiniteCardinal J ω α) (cm : M.IsCardinal J μ)
    (am : M.mem α μ) (oκ : M.IsOrdinal κ) (ka : M.MemberSubset κ α)
    (short : ∀ τ, M.IsOrdinal τ → M.MemberSubset κ τ → ¬ModelOnto z A τ)
    (prod : M.IsCartesianProduct J D A α) : ¬ModelOnto z D μ := by
  rintro ⟨f,fn,onto⟩
  obtainₛ P,hP := ⟪α × α⟫ using J
  obtainₛ h,hf,read := ⟪y ∈ μ ↦ p ∈ P |
    ∃ i ∈ α, ∃ j ∈ α, pairCodes(p,i,j) ∧ SectionRank(A,i,y,j,f) ∧
      ∀ k ∈ i, ¬ ∃ a ∈ A, ProductValue(a,k,y,f)⟫ using J
  · intro y ym
    obtain ⟨p,pD,py⟩ := onto y ym
    obtain ⟨a,aa,i,ia,pair⟩ := (prod p).mp pD
    obtainₛ S,hs := ⟪i ∈ α | ∃ a ∈ A, ProductValue(a,i,y,f)⟫ using J
    obtain ⟨j,jS,min⟩ := ca.1.1.least_eq_l z.1 (fun x hx => ((hs x).mp hx).1)
      ⟨i,(hs i).mpr ⟨ia,a,aa,p,pair,py⟩⟩
    obtain ⟨ja,sec⟩ := (hs j).mp jS
    obtain ⟨k,kk,rk⟩ := sectionRank_exists z prod fn cm.1 oκ short ja sec
    obtain ⟨q,pq⟩ := (J).total j k
    refine ⟨q,j,ja,k,ka k kk,pq,rk,fun t tj ht => ?_⟩
    rcases min t ((hs t).mpr ⟨ca.1.1.transitive j ja t tj,ht⟩) with e | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) j (e.symm ▸ tj)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) j ((ca.1.1.mem ja).transitive t tj j lt)
  · intro y _ p q hp hq
    obtain ⟨i,ia,j,ja,ip,rp,mp⟩ := hp
    obtain ⟨k,ka,l,la,kq,rq,mq⟩ := hq
    have sec {u v : M.Domain} (r : SectionRank J A u y v f) : ∃ a, M.mem a A ∧ ProductValue J a u y f := by
      obtain ⟨S,τ,g,s,r,yg⟩ := r
      exact (s y).mp (r.2.1.1.1.input_mem_of_pairMember yg)
    have eq : i = k := by
      rcases ca.1.1.compare_eq_l z.1 ia ka with eq | lt | gt
      · exact eq
      · exact (mq i lt (sec rp)).elim
      · exact (mp k gt (sec rq)).elim
    subst k
    obtain rfl := sectionRank_unique z fn cm.1 rp rq
    exact (J).unique ip kq
  · intro y p ym hp
    obtain ⟨i,ia,j,ja,pair,_,_⟩ := hp
    exact (hP p).mpr ⟨i,ia,j,ja,pair⟩
  · have inject : M.IsSetInjectionFromTo J h μ P := ⟨hf,fun y y' p hy hy' => by
      obtain ⟨_,i,_,j,_,pair,rp,_⟩ := (read y p).mp hy
      obtain ⟨_,k,_,l,_,pair',rq,_⟩ := (read y' p).mp hy'
      obtain ⟨rfl,rfl⟩ := (J).injective pair pair'
      exact sectionRank_injective z fn cm.1 rp rq⟩
    have bound : M.CardinalLessOrEqual J P α :=
      ZF.infinite_product_l J z hw ca
        (ZF.exists_inclusionInjection z J (fun _ h => h))
        (ZF.exists_inclusionInjection z J (fun _ h => h)) hP
    obtain ⟨g,gf⟩ := bound
    have le := cm.eq_or_mem_of_cardinalLessOrEqual z J ca.1
      (ZF.exists_compositionInjection z J inject gf)
    rcases le with e | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (e.symm ▸ am)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (cm.1.transitive α am μ lt)

end Goldberg.Internal
