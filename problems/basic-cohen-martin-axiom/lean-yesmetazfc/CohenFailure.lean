import CohenPoset
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

/-- All finite cylinders meet A outside any internally finite subset. -/
set_predicate InfiniteCylinders_d / infcyl_m (ω A) in M using I :=
  ⟪(∀ a∈A,a⊆ω) ∧ ∀ n∈ω, ∀ s, s⊆n → ∀ F, Finite_d(ω,F) →
    ∃ a∈A, a∉F ∧ Prefix_d(a,n,s)⟫
/-- A cannot be partitioned into two sets meeting every finite cylinder. -/
set_predicate NoSplit_d / nosplit_m (ω A) in M :=
  ⟪∀ B, B⊆A → ¬ (∀ n∈ω, ∀ s, s⊆n →
    (∃ a∈B, Prefix_d(a,n,s)) ∧ (∃ a∈A, a∉B ∧ Prefix_d(a,n,s)))⟫
set_predicate DenseBlock_d / denseblock_m (A P n s k E) in M using Z,I :=
  ⟪∀ p, p∈E ↔ p∈P ∧ ∃ a∈A, Prefix_d(a,n,s) ∧ Formula.satisfies_orderedPairMem_iff(a,k,p)⟫
set_predicate DenseIndex_d / denseindex_m (ω F two t) in M using I :=
  ⟪∃ q k n s, kpair_sat_l(t,q,k) ∧ kpair_sat_l(q,n,s) ∧ n∈ω ∧ s∈F ∧ s⊆n ∧ k∈two⟫
set_predicate IndexedBlock_d / indexedblock_m (A P t E) in M using Z,I :=
  ⟪∃ q k n s, kpair_sat_l(t,q,k) ∧ kpair_sat_l(q,n,s) ∧ DenseBlock_d(A,P,n,s,k,E)⟫
set_predicate Dense_d / dense_m (P R E) in M using I :=
  ⟪E⊆P ∧ ∀ p∈P, ∃ q∈E, Formula.satisfies_orderedPairMem_iff(q,p,R)⟫
set_predicate Filter_d / filter_m (P R H) in M using I :=
  ⟪H⊆P ∧ (∃ p∈H,p∈H) ∧
    (∀ p∈H, ∀ q∈P, Formula.satisfies_orderedPairMem_iff(p,q,R) → q∈H) ∧
      ∀ p∈H, ∀ q∈H, ∃ r∈H,
        Formula.satisfies_orderedPairMem_iff(r,p,R) ∧ Formula.satisfies_orderedPairMem_iff(r,q,R)⟫

theorem block_dense {ω A two P R n s k E : M.Domain} (hw : M.IsOmega ω)
    (hA : InfiniteCylinders_d Z ω A) (hn : M.mem n ω) (hs : M.MemberSubset s n)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hR : ReverseInclusion_d Z P R) (hk : M.mem k two)
    (hE : DenseBlock_d Z A P n s k E) : Dense_d Z P R E := by
  refine ⟨fun p hp => ((hE p).mp hp).1,fun p hp => ?_⟩
  obtain ⟨D,hD,read⟩ := finite_domain Z hw ((hP p).mp hp)
  obtain ⟨a,ha,hnot,hpref⟩ := hA.2 n hn s hs D hD
  obtain ⟨q,hq,hsub,hak⟩ := ZF.fn_insert_l I Z hw ((hP p).mp hp) ha hk
    (fun h => hnot ((read a).mpr h))
  exact ⟨q,(hE q).mpr ⟨(hP q).mpr hq,a,ha,hpref,hak⟩,
    (hR.2 q p).mpr ⟨(hP q).mpr hq,hp,hsub⟩⟩

theorem countable_dense_blocks {ω A two P R : M.Domain} (hw : M.IsOmega ω)
    (hA : InfiniteCylinders_d Z ω A)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hR : ReverseInclusion_d Z P R) (hfin : Finite_d I ω two) :
    ∃ D, M.CardinalLessOrEqual I D ω ∧ (∀ E, M.mem E D → Dense_d Z P R E) ∧
      ∀ n, M.mem n ω → ∀ s, M.MemberSubset s n → ∀ k, M.mem k two →
      ∃ E, M.mem E D ∧ DenseBlock_d Z A P n s k E := by
  obtain ⟨F,_,_,hF,_,_,bF,_,_⟩ := countable_test_space Z hw
  obtainₛ Q,hQ := ⟪ω × F⟫ using I
  have bQ := ZF.countable_product_l I Z hw (ZF.exists_inclusionInjection Z I (fun _ h => h)) bF hQ
  obtainₛ J₀,hJ₀ := ⟪Q × two⟫ using I
  have bJ₀ := ZF.countable_product_l I Z hw bQ (ZF.finite_countable_l I Z hw hfin) hJ₀
  obtainₛ J,hJ := ⟪t∈J₀ | DenseIndex_d(ω,F,two,t)⟫ using I
  obtain ⟨e₀,he₀⟩ := bJ₀
  obtain ⟨incl,hincl⟩ : M.CardinalLessOrEqual I J J₀ := ZF.exists_inclusionInjection Z I (fun j hj => ((hJ j).mp hj).1)
  have bJ := ZF.exists_compositionInjection Z I hincl he₀
  obtainₛ D,hD,f,hf,read := ⟪t∈J ↦ E | IndexedBlock_d(A,P,t,E)⟫ using I
  case total =>
    intro t ht
    obtain ⟨_,q,k,n,s,htq,hqns,hn,hs,hsub,hk⟩ := (hJ t).mp ht
    obtainₛ E,hE := ⟪p∈P | ∃ a∈A, Prefix_d(a,n,s) ∧ Formula.satisfies_orderedPairMem_iff(a,k,p)⟫ using I
    exact ⟨E,q,k,n,s,htq,hqns,hE⟩
  case unique =>
    intro t _ E E' hE hE'
    obtain ⟨q,k,n,s,htq,hqns,hblock⟩ := hE
    obtain ⟨q',k',n',s',htq',hqns',hblock'⟩ := hE'
    obtain ⟨rfl,rfl⟩ := I.injective htq htq'
    obtain ⟨rfl,rfl⟩ := I.injective hqns hqns'
    exact Z.1.eq_of_same_members E E' (fun p => (hblock p).trans (hblock' p).symm)
  have onto : M.IsSetSurjectiveOnto I f J D := fun E hE => by
    obtain ⟨t,ht,hblock⟩ := (hD E).mp hE
    exact ⟨t,ht,(read t E).mpr ⟨ht,hblock⟩⟩
  have Dcount := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) bJ hf onto
  refine ⟨D,Dcount,?_,?_⟩
  · intro E hE
    obtain ⟨t,ht,q,k,n,s,htq,hqns,hblock⟩ := (hD E).mp hE
    obtain ⟨_,q',k',n',s',htq',hqns',hn,hs,hsub,hk⟩ := (hJ t).mp ht
    obtain ⟨rfl,rfl⟩ := I.injective htq htq'
    obtain ⟨rfl,rfl⟩ := I.injective hqns hqns'
    exact block_dense Z hw hA hn hsub hP hR hk hblock
  · intro n hn s hsub k hk
    have hs : M.mem s F := (hF s).mpr ⟨fun j hj => (hw.isOrdinal K).transitive n hn j (hsub j hj),
      ⟨n,hn,ZF.exists_inclusionInjection Z I hsub⟩⟩
    obtain ⟨q,hq⟩ := I.total n s
    obtain ⟨t,ht⟩ := I.total q k
    have htJ := (hJ t).mpr ⟨(hJ₀ t).mpr ⟨q,(hQ q).mpr ⟨n,hn,s,hs,hq⟩,k,hk,ht⟩,
      q,k,n,s,ht,hq,hn,hs,hsub,hk⟩
    obtain ⟨E,hE,hte⟩ := hf.2.2 t htJ
    obtain ⟨_,q',k',n',s',ht',hq',hblock⟩ := (read t E).mp hte
    obtain ⟨rfl,rfl⟩ := I.injective ht ht'
    obtain ⟨rfl,rfl⟩ := I.injective hq hq'
    exact ⟨E,hE,hblock⟩

theorem no_meeting_filter {ω A two zero one P R D : M.Domain}
    (hsplit : NoSplit_d ω A)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hR : ReverseInclusion_d Z P R)
    (hTwo0 : M.mem zero two) (hTwo1 : M.mem one two) (hne : zero≠one)
    (blocks : ∀ n, M.mem n ω → ∀ s, M.MemberSubset s n → ∀ k, M.mem k two →
      ∃ E, M.mem E D ∧ DenseBlock_d Z A P n s k E) :
    ¬ ∃ H, Filter_d Z P R H ∧ ∀ E, M.mem E D → ∃ p, M.mem p H ∧ M.mem p E := by
  rintro ⟨H,hH,meet⟩
  obtainₛ B,hB := ⟪a∈A | ∃ p∈H, Formula.satisfies_orderedPairMem_iff(a,one,p)⟫ using I
  apply hsplit B (fun a ha => ((hB a).mp ha).1)
  intro n hn s hs
  have hit k (hk : M.mem k two) : ∃ p, M.mem p H ∧ ∃ a, M.mem a A ∧ Prefix_d a n s ∧ M.PairMember I a k p := by
    obtain ⟨E,hE,read⟩ := blocks n hn s hs k hk
    obtain ⟨p,hp,hpE⟩ := meet E hE
    exact ⟨p,hp,((read p).mp hpE).2⟩
  obtain ⟨p,hp,a,ha,hpref,hak⟩ := hit one hTwo1
  obtain ⟨q,hq,b,hb,hpref',hbk⟩ := hit zero hTwo0
  refine ⟨⟨a,(hB a).mpr ⟨ha,p,hp,hak⟩,hpref⟩,b,hb,?_ ,hpref'⟩
  intro hbB
  obtain ⟨_,r,hr,hbr⟩ := (hB b).mp hbB
  obtain ⟨t,ht,htq,htr⟩ := hH.2.2.2 q hq r hr
  have qsub := ((hR.2 t q).mp htq).2.2
  have rsub := ((hR.2 t r).mp htr).2.2
  have hpT := (hP t).mp (hH.1 t ht)
  have lift (p : M.Domain) (hs : M.MemberSubset p t) (k : M.Domain) (hb : M.PairMember I b k p) :
      M.PairMember I b k t := by
    obtain ⟨x,hx,hxp⟩ := hb
    exact ⟨x,hx,hs x hxp⟩
  exact hne (hpT.1.1.2 b zero one (lift q qsub zero hbk) (lift r rsub one hbr))

/-- The source's counterexample to MA(aleph_0): a nonempty actual
ccc partial order and at most countably many dense sets with no filter
meeting them all. The stronger sigma-centered assertion is recorded. -/
set_predicate Counterexample_d / counterexample_m (ω) in M using Z,I :=
  ⟪∃ P R D, (∃ p∈P,p∈P) ∧ PartialOrder_d(P,R) ∧ CCC_d(ω,P,R) ∧
    (∃ code, CountableCentered_d(ω,P,R,code)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,ω) ∧
    (∀ E∈D, Dense_d(P,R,E)) ∧
    ¬ ∃ H, Filter_d(P,R,H) ∧ ∀ E∈D, ∃ p∈H,p∈E⟫

theorem irresolvable_reals_imply_not_MA {ω A : M.Domain} (hw : M.IsOmega ω)
    (hA : InfiniteCylinders_d Z ω A) (hsplit : NoSplit_d ω A) :
    Counterexample_d Z ω := by
  obtain ⟨zero,hzero,hz⟩ := hw.1.1
  obtain ⟨one,hone,ho⟩ := hw.1.2 zero hz
  have ne : zero≠one := fun e => hzero zero (e.symm ▸ hone.predecessor_mem)
  obtainₛ two,hTwo := ⟪{zero,one}⟫
  have fin : Finite_d I ω two := by
    obtainₛ singleton,hs := ⟪{zero}⟫
    have f := ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw hzero)
      (fun x => (hs x).trans (or_iff_right (hzero x)).symm)
    exact ZF.finite_insert_l I Z hw f (fun x => (hTwo x).trans (or_congr (hs x).symm Iff.rfl))
  obtain ⟨P,hP⟩ := ZF.fn_set_l I Z ω A two
  obtain ⟨R,hR,hoR⟩ := reverse_exists Z P
  obtain ⟨ccc,cent⟩ := poset_CCC_centered Z hw hA.1 hP hTwo ne hR
  obtain ⟨D,bD,hd,blocks⟩ := countable_dense_blocks Z hw hA hP hR fin
  have ep := (hP zero).mpr (ZF.fn_empty_l I Z hw hzero)
  exact ⟨P,R,D,⟨zero,ep,ep⟩,hoR,ccc,cent,bD,hd,
    no_meeting_filter Z hsplit hP hR ((hTwo zero).mpr (Or.inl rfl))
      ((hTwo one).mpr (Or.inr rfl)) ne blocks⟩

set_predicate CohenBridge_d / cohenbridge_m () bound in M using Z,I :=
  ⟪∀ ω A, Formula.satisfies_isOmega_iff(ω) → InfiniteCylinders_d(ω,A) →
    NoSplit_d(ω,A) → Counterexample_d(ω)⟫

noncomputable def cohenBridgeSentence : Sentence := ⟨cohenbridge_m,cohenbridge_m_freeClosed⟩

omit Z
theorem cohenbridge_models (Z : M.Models ZF) : M.SatisfiesSentence cohenBridgeSentence := by
  intro free
  exact (cohenbridge_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω A hw hA hs => irresolvable_reals_imply_not_MA Z hw hA hs)

theorem cohenbridge_derives_ZF : Derives ZF cohenBridgeSentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact cohenbridge_models hN

#print axioms irresolvable_reals_imply_not_MA
#print axioms cohenbridge_derives_ZF
#print axioms poset_CCC_centered
#print axioms no_meeting_filter

end BasicCohenNative
