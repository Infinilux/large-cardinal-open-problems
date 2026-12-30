import KYRemark32FiniteProduct
import KYSyntacticLeastOwnedOrdinal
import KYPortableCohenFreshPool

/-! Cardinal multiplication and the ordinal packing used by short
supports. This proof lives in arbitrary membership models of ZF;
the least counterexample is found by internal Separation/Foundation. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
set_option Elab.async false
set_option maxHeartbeats 1600000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "ω" => InternalOmega.omega R M

private def badSquare (k : A) : Prop :=
  CodedInitial R M k ∧ sub R ω k ∧
    ¬ ∃ F, CodedInjection R M (product R M k k) k F

private noncomputable def badSquareDef : Def R (badSquare R M) := by
  let φ : Formula 2 := (PriorEastonStages.cardAt 0).and
    ((FiniteRowTransfer.subsetAt 1 0).and (.not (.ex ((productAt 0 1 1).and (embedsAt 0 1)))))
  refine ⟨1,φ,![ω],fun k => ?_⟩
  simp only [φ,badSquare,realize,realize_cardAt_internal R M,FiniteRowTransfer.realize_subset,
    realize_productAt R M,realize_embedsAt R M]
  change (CodedInitial R M k ∧ sub R ω k ∧ ¬∃ p, p=product R M k k ∧
    ∃ F, CodedInjection R M p k F) ↔ _
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    not_congr ⟨fun ⟨_,rfl,F,hF⟩ => ⟨F,hF⟩,fun ⟨F,hF⟩ => ⟨_,rfl,F,hF⟩⟩))

theorem infinite_initial_square {K : A}
    (hK : CodedInitial R M K) (hωK : sub R ω K) :
    ∃ F, CodedInjection R M (product R M K K) K F := by
  classical
  by_contra fail
  obtain ⟨k,⟨⟨hk,hω,bad⟩,least⟩,_⟩ := unique_least_owned_ordinal R M (badSquareDef R M)
    (fun _ h => h.1.1) ⟨K,hK,hωK,fail⟩
  have ow := NativeTarski.coded_omega R M
  have limit (a : A) (ha : R a k) : R (InternalOmega.succ R M a) k := by
    rcases CodedOrdinal.eq_or_mem_of_sub R M ow hk.1 hω with eq|lt
    · exact eq ▸ (InternalOmega.omega_inductive R M).2 a (eq.symm ▸ ha)
    · exact PortableCohen.internal_initial_succ_closed R M hk lt ha
  apply bad (coded_square_of_no_short_square_embedding R M hk.1 limit ?_)
  intro b hb
  rintro ⟨F,hF⟩
  by_cases fin : R b ω
  · obtain ⟨n,hn,J,hJ⟩ := finite_product_nat_bound R M fin fin
    obtain ⟨I,hI⟩ := coded_inclusion R M hω
    obtain ⟨G,hG⟩ := coded_compose R M hI hF
    exact no_owned_omega_into_internal_nat R M n hn (coded_compose R M hG hJ)
  have ob := CodedOrdinal.member R M hk.1 hb
  have hbω := CodedOrdinal.sub_of_not_mem R M ow ob fin
  obtain ⟨d,D,hd,hdI,hD⟩ := least_coded_initial_type R M ob
  obtain ⟨E,hE⟩ := coded_inverse_bijection R M hD
  have hdω : sub R ω d := by
    apply CodedOrdinal.sub_of_not_mem R M ow hdI.1
    intro dfin
    obtain ⟨I,hI⟩ := coded_inclusion R M hbω
    exact no_owned_omega_into_internal_nat R M d dfin (coded_compose R M hI hE.toCodedInjection)
  have hdk : R d k := hd.elim (fun eq => eq.symm ▸ hb) (fun h => hk.1.1 _ _ h hb)
  have good : ∃ S, CodedInjection R M (product R M d d) d S := by
    by_contra h
    exact least d hdk ⟨hdI,hdω,h⟩
  obtain ⟨S,hS⟩ := good
  obtain ⟨J,hJ⟩ := coded_product R M hE.toCodedInjection hE.toCodedInjection
  obtain ⟨U,hU⟩ := coded_compose R M hF hJ
  exact CodedInitial.no_injection_to_member R M hk hdk (coded_compose R M hU hS)

theorem ordinal_product_pack_below {lam a b : A} (hlam : CodedOrdinal R lam)
    (hω : sub R ω lam) (ha : R a lam) (hb : R b lam) :
    ∃ ξ, R ξ lam ∧ ∃ F, CodedInjection R M (product R M a b) ξ F := by
  have oa := CodedOrdinal.member R M hlam ha
  have ob := CodedOrdinal.member R M hlam hb
  obtain ⟨c,hc,hac,hbc⟩ : ∃ c, R c lam ∧ sub R a c ∧ sub R b c := by
    rcases CodedOrdinal.sub_or_sub R M oa ob with h|h
    · exact ⟨b,hb,h,fun _ e => e⟩
    · exact ⟨a,ha,fun _ e => e,h⟩
  obtain ⟨I,hI⟩ := coded_inclusion R M hac
  obtain ⟨J,hJ⟩ := coded_inclusion R M hbc
  obtain ⟨P,hP⟩ := coded_product R M hI hJ
  by_cases finite : R c ω
  · obtain ⟨n,hn,F,hF⟩ := finite_product_nat_bound R M finite finite
    rcases coded_compose R M hP hF with ⟨S,hS⟩
    exact ⟨n,hω n hn,S,hS⟩
  have oc := CodedOrdinal.member R M hlam hc
  have hωc := CodedOrdinal.sub_of_not_mem R M (NativeTarski.coded_omega R M) oc finite
  obtain ⟨d,D,hd,hdI,hD⟩ := least_coded_initial_type R M oc
  obtain ⟨E,hE⟩ := coded_inverse_bijection R M hD
  have hωd : sub R ω d := by
    apply CodedOrdinal.sub_of_not_mem R M (NativeTarski.coded_omega R M) hdI.1
    intro dfin
    obtain ⟨T,hT⟩ := coded_inclusion R M hωc
    exact no_owned_omega_into_internal_nat R M d dfin (coded_compose R M hT hE.toCodedInjection)
  have hdl : R d lam := hd.elim (fun eq => eq.symm ▸ hc) (fun h => hlam.1 _ _ h hc)
  obtain ⟨S,hS⟩ := infinite_initial_square R M hdI hωd
  obtain ⟨T,hT⟩ := coded_product R M hE.toCodedInjection hE.toCodedInjection
  obtain ⟨U,hU⟩ := coded_compose R M hP hT
  exact ⟨d,hdl,coded_compose R M hU hS⟩

#print axioms infinite_initial_square
#print axioms ordinal_product_pack_below
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
