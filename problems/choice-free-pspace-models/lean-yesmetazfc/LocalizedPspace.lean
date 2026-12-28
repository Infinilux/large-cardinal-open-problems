import WellOrderableCrowdedPspace
import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs

/-! Tachtsis–Wajch Q11.3(1) and Q11.4. All objects and maps are internal
to arbitrary models of ZF; no countable choice is used. -/
namespace TachtsisWajch
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (Z : M.Models ZF)
include Z

omit Z in
theorem restricted_wellorder {R X D : M.Domain} (hR : M.IsSetCodedWellOrder I R X)
    (hD : M.MemberSubset D X) : M.IsSetCodedWellOrder I R D := by
  refine ⟨⟨hR.linear.1,⟨fun x hx => hR.linear.2.1.1 x (hD x hx),
    fun x hx y hy z hz => hR.linear.2.1.2 x (hD x hx) y (hD y hy) z (hD z hz)⟩,
    fun x hx y hy => hR.linear.2.2 x (hD x hx) y (hD y hy)⟩,
    fun A hA hne => hR.least A (fun x hx => hD x (hA x hx)) hne⟩

set_predicate FirstCover_d / firstcover_m (F f x D i) in M using I :=
  ⟪D ∈ F ∧ x ∈ D ∧ Formula.satisfies_orderedPairMem_iff(D,i,f) ∧
    ∀ E ∈ F, x ∈ E → ∀ j, Formula.satisfies_orderedPairMem_iff(E,j,f) → j ∉ i⟫

set_predicate RankPair_d / rankpair_m (R F f x p) in M using I :=
  ⟪∃ D i k, FirstCover_d(F,f,x,D,i) ∧ Formula.satisfies_isWellOrderCollapseValue_iff(R,D,x,k) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,k)⟫

theorem firstcover_exists {ω F f x : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetInjectionFromTo I f F ω) (hx : ∃ D, M.mem D F ∧ M.mem x D) :
    ∃ D i, FirstCover_d I F f x D i := by
  obtainₛ A,hA := ⟪i ∈ ω | ∃ D ∈ F, x ∈ D ∧ ⟨D,i⟩[_] ∈ f⟫ using I
  obtain ⟨D,hD,hxD⟩ := hx
  obtain ⟨i,hi,hiD⟩ := hf.1.2.2 D hD
  have wo := hω.isOrdinal (ZF.modelsKP Z)
  obtain ⟨j,hj,hmin⟩ := wo.least_eq_l Z.1 (fun j hj => ((hA j).mp hj).1)
    ⟨i,(hA i).mpr ⟨hi,D,hD,hxD,hiD⟩⟩
  obtain ⟨hjω,E,hE,hxE,hjE⟩ := (hA j).mp hj
  refine ⟨E,j,hE,hxE,hjE,fun B hB hxB k hk hklt => ?_⟩
  have hkω := hf.1.output_mem_of_pairMember hk
  rcases hmin k ((hA k).mpr ⟨hkω,B,hB,hxB,hk⟩) with eq | hgt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ hklt)
  · exact wo.wellOrder.linear.irrefl j hjω (wo.wellOrder.linear.trans j hjω k hkω j hjω hgt hklt)

theorem firstcover_unique {ω F f x D E i j : M.Domain} (hω : M.IsOmega ω)
    (hf : M.IsSetInjectionFromTo I f F ω)
    (hD : FirstCover_d I F f x D i) (hE : FirstCover_d I F f x E j) :
    D = E ∧ i = j := by
  rcases (hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1
    (hf.1.output_mem_of_pairMember hD.2.2.1) (hf.1.output_mem_of_pairMember hE.2.2.1) with eq | hij | hji
  · exact ⟨hf.2 D E i hD.2.2.1 (eq.symm ▸ hE.2.2.1),eq⟩
  · exact (hE.2.2.2 D hD.1 hD.2.1 i hD.2.2.1 hij).elim
  · exact (hD.2.2.2 E hE.1 hE.2.1 j hE.2.2.1 hji).elim

/-- Countable families of countable subsets of any internally wellordered set
are countable, if Hartogs(ω)=ω₁ is regular. -/
theorem regular_omega1_local_sigma {ω κ X R : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (reg : M.IsCofinality I κ κ)
    (hR : M.IsSetCodedWellOrder I R X) : SigmaClosed_d I ω X := by
  intro F countF hF U hU
  obtainₛ A,hA,g,hg,readA := ⟪D ∈ F ↦ α | Formula.satisfies_isWellOrderType_iff(R,D,α)⟫ using I
  case total =>
    intro D hD
    obtain ⟨α,hα,_⟩ := ZF.wellOrderType_existsUnique Z I (restricted_wellorder I hR (hF D hD).1)
    exact ⟨α,hα⟩
  case unique =>
    intro D hD α β ha hb
    obtain ⟨_,_,uniq⟩ := ZF.wellOrderType_existsUnique Z I (restricted_wellorder I hR (hF D hD).1)
    exact (uniq α ha).trans (uniq β hb).symm
  have countA := count_image I Z hω countF hg
    (fun α ha => ((hA α).mp ha).imp fun D hD => ⟨hD.1,(readA D α).mpr hD⟩)
  have subA : M.MemberSubset A κ := by
    intro α ha
    obtain ⟨D,hD,ht⟩ := (hA α).mp ha
    have hRd := restricted_wellorder I hR (hF D hD).1
    have ao := ht.isOrdinal Z I hRd
    obtain ⟨f,hf⟩ := (ht.equinumerous Z I hRd).symm Z I
    obtain ⟨u,hu⟩ := (hF D hD).2
    exact (hκ.2 α ao).mpr (ZF.exists_compositionInjection Z I hf.1 hu)
  have limκ : M.IsLimitOrdinal κ := by
    obtain ⟨f,hf⟩ := reg.2.1
    exact hf.1
  have boundedA : M.IsBoundedSubsetOfOrdinal A κ := by
    rcases Structure.bounded_or_cofinalSubset Z limκ subA with b | c
    · exact b
    · have coω := (ZF.cf_omega_countable_l I Z hω).mpr ⟨A,c,countA⟩
      have eq := reg.eq coω
      have hωκ := (hκ.2 ω (hω.isOrdinal (ZF.modelsKP Z))).mpr (ZF.exists_inclusionInjection Z I (fun _ hx => hx))
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ hωκ)).elim
  obtain ⟨b,hb,hbound⟩ := boundedA.exists_bound
  have countB := (hκ.2 b (hκ.1.mem hb)).mp hb
  obtainₛ P,hP := ⟪ω × b⟫ using I
  have countP := ZF.countable_product_l I Z hω (ZF.exists_inclusionInjection Z I (fun _ hx => hx)) countB hP
  obtain ⟨f,hf⟩ := countF
  have ht_rank {D i x : M.Domain} (hd : FirstCover_d I F f x D i) :
      ∃ k, M.IsWellOrderCollapseValue I R D x k ∧ M.mem k b := by
    obtain ⟨α,ha,hread⟩ := hg.2.2 D hd.1
    have ht := ((readA D α).mp hread).2
    have hRd := restricted_wellorder I hR (hF D hd.1).1
    obtain ⟨t,htf,htr⟩ := ht
    obtain ⟨k,hxk⟩ := (htf.2.1 x).mp hd.2.1
    have hkα := (htr k).mpr ⟨x,hxk⟩
    refine ⟨k,htf.collapseValue_of_pairMember Z I hRd hd.2.1 hxk,?_⟩
    rcases hbound α ha with eq | hab
    · exact eq ▸ hkα
    · exact (hκ.1.mem hb).transitive α hab k hkα
  obtainₛ H,hH,reads := ⟪x ∈ U ↦ p ∈ P | RankPair_d(R,F,f,x,p)⟫ using I
  case total =>
    intro x hx
    obtain ⟨D,i,hd⟩ := firstcover_exists I Z hω hf ((hU x).mp hx)
    obtain ⟨k,hk,hkb⟩ := ht_rank hd
    obtain ⟨p,hp⟩ := I.total i k
    exact ⟨p,D,i,k,hd,hk,hp⟩
  case unique =>
    intro x _ p q hp hq
    obtain ⟨D,i,k,hd,hk,hp⟩ := hp
    obtain ⟨E,j,l,he,hl,hq⟩ := hq
    obtain ⟨de,ij⟩ := firstcover_unique I Z hω hf hd he
    subst E
    subst j
    obtain ⟨_,_,uniq⟩ := ZF.wellOrderCollapseValue_existsUnique Z I (restricted_wellorder I hR (hF D hd.1).1) x hd.2.1
    have eq := (uniq k hk).trans (uniq l hl).symm
    subst l
    exact I.unique hp hq
  case bound =>
    intro x p hx h
    obtain ⟨D,i,k,hd,hk,hp⟩ := h
    obtain ⟨l,hl,hlb⟩ := ht_rank hd
    obtain ⟨_,_,uniq⟩ := ZF.wellOrderCollapseValue_existsUnique Z I (restricted_wellorder I hR (hF D hd.1).1) x hd.2.1
    have eq := (uniq k hk).trans (uniq l hl).symm
    exact (hP p).mpr ⟨i,hf.1.output_mem_of_pairMember hd.2.2.1,k,eq.symm ▸ hlb,hp⟩
  have injH : M.IsSetInjectionFromTo I H U P := by
    refine ⟨hH,?_⟩
    intro x y p hx hy
    obtain ⟨_,D,i,k,hd,hk,hpx⟩ := (reads x p).mp hx
    obtain ⟨_,E,j,l,he,hl,hpy⟩ := (reads y p).mp hy
    obtain ⟨ij,kl⟩ := I.injective hpx hpy
    subst j
    subst l
    have de := hf.2 D E i hd.2.2.1 he.2.2.1
    subst E
    have hRd := restricted_wellorder I hR (hF D hd.1).1
    obtain ⟨α,hα,_⟩ := ZF.wellOrderType_existsUnique Z I hRd
    obtain ⟨t,htf,_⟩ := hα
    obtain ⟨kx,hxk⟩ := (htf.2.1 x).mp hd.2.1
    obtain ⟨ky,hyk⟩ := (htf.2.1 y).mp he.2.1
    obtain ⟨_,_,ux⟩ := ZF.wellOrderCollapseValue_existsUnique Z I hRd x hd.2.1
    obtain ⟨_,_,uy⟩ := ZF.wellOrderCollapseValue_existsUnique Z I hRd y he.2.1
    have ex := (ux kx (htf.collapseValue_of_pairMember Z I hRd hd.2.1 hxk)).trans (ux k hk).symm
    have ey := (uy ky (htf.collapseValue_of_pairMember Z I hRd he.2.1 hyk)).trans (uy k hl).symm
    exact htf.isSetInjective Z I hRd x y k (ex ▸ hxk) (ey ▸ hyk)
  obtain ⟨j,hj⟩ := countP
  exact ZF.exists_compositionInjection Z I injH hj

theorem question_11_3_1 {ω κ X R P : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (reg : M.IsCofinality I κ κ)
    (hR : M.IsSetCodedWellOrder I R X) (hP : FiniteCarrier_d I ω X P) :
    Pspace_d I ω X P :=
  sigmaClosed_pspace I Z hω (regular_omega1_local_sigma I Z hω hκ reg hR) hP


set_predicate AllWOFinitePspaces_d / allwofinitepspaces_m (ω) in M using I :=
  ⟪∀ X R P, ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) →
    Formula.satisfies_isSetCodedWellOrder_iff(R,X) →
    FiniteCarrier_d(ω,X,P) → Pspace_d(ω,X,P)⟫

theorem Hartogs_omega_limit {ω κ : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) : M.IsLimitOrdinal κ := by
  have hωκ := (hκ.2 ω (hω.isOrdinal (ZF.modelsKP Z))).mpr
    (ZF.exists_inclusionInjection Z I (fun _ hx => hx))
  exact ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω)
    ⟨hκ.isCardinal Z,ZF.exists_inclusionInjection Z I (hκ.1.transitive.memberSubset hωκ)⟩

theorem omega1_sigma_regular {ω κ : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (hσ : SigmaClosed_d I ω κ) : M.IsCofinality I κ κ := by
  have limκ := Hartogs_omega_limit I Z hω hκ
  obtain ⟨cf,hcf⟩ := ZF.cofinality_exists_l I Z limκ
  rcases hcf.2.2 κ (limκ.hasCofinalOrdinalSequence_self Z I) with eq | hcfκ
  · exact eq ▸ hcf
  · exfalso
    have countcf := (hκ.2 cf hcf.1.1).mp hcfκ
    obtain ⟨f,hf⟩ := hcf.2.1
    obtain ⟨A,hA⟩ := ZF.exists_range_of_setFunction Z I hf.isSetFunctionFromTo.1 hf.isSetFunctionFromTo.2.1
    have funA : M.IsSetFunctionFromTo I f cf A := ⟨hf.isSetFunctionFromTo.1,hf.isSetFunctionFromTo.2.1,
      fun i hi => by
        obtain ⟨a,_,ha⟩ := hf.isSetFunctionFromTo.2.2 i hi
        exact ⟨a,(hA a).mpr ⟨i,ha⟩,ha⟩⟩
    have countA := count_image I Z hω countcf funA (fun a ha => ((hA a).mp ha).imp fun i hi => ⟨funA.input_mem_of_pairMember hi,hi⟩)
    have cofA := hf.range_isCofinalSubset Z.1 hA
    exact hκ.not_cardinalLessOrEqual (ZF.modelsKP Z)
      (hσ A countA (fun a ha => ⟨hκ.1.transitive.memberSubset (cofA.2.1 a ha),
        (hκ.2 a (hκ.1.mem (cofA.2.1 a ha))).mp (cofA.2.1 a ha)⟩) κ cofA.2.2)

set_predicate OrdinalRelation_d / ordinalrelation_m (κ R) in M using I :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) ↔ x ∈ κ ∧ y ∈ κ ∧ x ∈ y⟫

theorem ordinal_wellorder_exists {κ : M.Domain} (hκ : M.IsOrdinal κ) :
    ∃ R, M.IsSetCodedWellOrder I R κ := by
  obtainₛ P,hP := ⟪κ × κ⟫ using I
  obtainₛ R,hR := ⟪p ∈ P | ∃ x y, OrderedPairConvention.Interpretation.satisfies_code_iff(p,x,y) ∧ x ∈ y⟫ using I
  have rel : OrdinalRelation_d I κ R := by
    intro x y
    constructor
    · rintro ⟨p,hcode,hp⟩
      obtain ⟨hpP,a,b,hab,ha⟩ := (hR p).mp hp
      obtain ⟨u,hu,v,hv,huv⟩ := (hP p).mp hpP
      obtain ⟨rfl,rfl⟩ := I.injective hcode hab
      obtain ⟨rfl,rfl⟩ := I.injective hcode huv
      exact ⟨hu,hv,ha⟩
    · rintro ⟨hx,hy,hxy⟩
      obtain ⟨p,hp⟩ := I.total x y
      exact ⟨p,hp,(hR p).mpr ⟨(hP p).mpr ⟨x,hx,y,hy,hp⟩,x,y,hp,hxy⟩⟩
  refine ⟨R,⟨⟨fun p hp => by
    obtain ⟨_,x,y,hxy,_⟩ := (hR p).mp hp
    exact ⟨x,y,hxy⟩,
    ⟨fun x hx hr => hκ.wellOrder.linear.irrefl x hx ((rel x x).mp hr).2.2,
    fun x hx y hy z hz hxy hyz => (rel x z).mpr ⟨hx,hz,
      hκ.wellOrder.linear.trans x hx y hy z hz ((rel x y).mp hxy).2.2 ((rel y z).mp hyz).2.2⟩⟩,
    ?_⟩,?_⟩⟩
  · intro x hx y hy
    rcases hκ.compare_eq_l Z.1 hx hy with eq | hxy | hyx
    · exact Or.inl (fun a => eq ▸ Iff.rfl)
    · exact Or.inr (Or.inl ((rel x y).mpr ⟨hx,hy,hxy⟩))
    · exact Or.inr (Or.inr ((rel y x).mpr ⟨hy,hx,hyx⟩))
  · intro A hA hne
    obtain ⟨a,ha,hmin⟩ := hκ.least_eq_l Z.1 hA hne
    exact ⟨a,ha,fun x hx => (hmin x hx).elim (fun eq => Or.inl (fun y => eq ▸ Iff.rfl))
      (fun ax => Or.inr ((rel a x).mpr ⟨hA a ha,hA x hx,ax⟩))⟩

theorem question_11_3_1_iff {ω κ : M.Domain} (hω : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) : M.IsCofinality I κ κ ↔ AllWOFinitePspaces_d I ω := by
  constructor
  · intro reg X R P _ hR hP
    exact question_11_3_1 I Z hω hκ reg hR hP
  · intro hps
    obtain ⟨R,hR⟩ := ordinal_wellorder_exists I Z hκ.1
    obtain ⟨P,hP⟩ := finite_carrier_exists I Z (ω := ω) (X := κ)
    exact omega1_sigma_regular I Z hω hκ
      (pspace_sigmaClosed I Z hω hP (hps κ R P (hκ.not_cardinalLessOrEqual (ZF.modelsKP Z)) hR hP))


/- The DLO form of countable union: models carry the orders, not merely
the assertion that every set independently admits some order. -/
set_predicate DLO_d / dlo_m (X R) in M using I :=
  ⟪Formula.satisfies_isSetCodedLinearOrder_iff(R,X) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x ∈ X ∧ y ∈ X⟫

set_predicate DLOPair_d / dlopair_m (ω p) in M using I :=
  ⟪∃ D R, OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,R) ∧
    (∃ x ∈ D, x ∈ D) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D,ω) ∧ DLO_d(D,R)⟫

set_predicate DLOUnion_d / dlounion_m (F U) in M using I :=
  ⟪∀ x, x ∈ U ↔ ∃ p ∈ F, ∃ D R, OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,R) ∧ x ∈ D⟫

set_predicate CUCDLO_d / cucdlo_m (ω) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) → (∀ p ∈ F, DLOPair_d(ω,p)) →
    ∀ U, DLOUnion_d(F,U) → Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

set_predicate RestrictedOrder_d / restrictedorder_m (D R S) in M using I :=
  ⟪∀ p, p ∈ S ↔ p ∈ R ∧ ∃ x y, OrderedPairConvention.Interpretation.satisfies_code_iff(p,x,y) ∧ x ∈ D ∧ y ∈ D⟫

set_predicate RestrictedOrderPair_d / restrictedorderpair_m (D R p) in M using I :=
  ⟪∃ S, RestrictedOrder_d(D,R,S) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,S)⟫

theorem restrictedOrder_exists {D R : M.Domain} : ∃ S, RestrictedOrder_d I D R S := by
  obtainₛ S,hS := ⟪p ∈ R | ∃ x y, OrderedPairConvention.Interpretation.satisfies_code_iff(p,x,y) ∧ x ∈ D ∧ y ∈ D⟫ using I
  exact ⟨S,hS⟩

omit Z in
theorem restrictedOrder_pair_iff {D R S x y : M.Domain} (hS : RestrictedOrder_d I D R S) :
    M.PairMember I x y S ↔ M.PairMember I x y R ∧ M.mem x D ∧ M.mem y D := by
  constructor
  · rintro ⟨p,hcode,hp⟩
    obtain ⟨hpR,a,b,hab,ha,hb⟩ := (hS p).mp hp
    obtain ⟨rfl,rfl⟩ := I.injective hcode hab
    exact ⟨⟨p,hcode,hpR⟩,ha,hb⟩
  · rintro ⟨⟨p,hp,hpR⟩,hx,hy⟩
    exact ⟨p,hp,(hS p).mpr ⟨hpR,x,y,hp,hx,hy⟩⟩

omit Z in
theorem restrictedOrder_dlo {D X R S : M.Domain}
    (hR : M.IsSetCodedLinearOrder I R X) (sub : M.MemberSubset D X)
    (hS : RestrictedOrder_d I D R S) : DLO_d I D S := by
  refine ⟨⟨fun p hp => by
    obtain ⟨_,x,y,hxy,_,_⟩ := (hS p).mp hp
    exact ⟨x,y,hxy⟩,
    ⟨fun x hx h => hR.2.1.1 x (sub x hx) ((restrictedOrder_pair_iff I hS).mp h).1,
    fun x hx y hy z hz hxy hyz => (restrictedOrder_pair_iff I hS).mpr
      ⟨hR.2.1.2 x (sub x hx) y (sub y hy) z (sub z hz)
        ((restrictedOrder_pair_iff I hS).mp hxy).1 ((restrictedOrder_pair_iff I hS).mp hyz).1,hx,hz⟩⟩,
    ?_⟩,fun x y h => ((restrictedOrder_pair_iff I hS).mp h).2⟩
  intro x hx y hy
  rcases hR.2.2 x (sub x hx) y (sub y hy) with eq | xy | yx
  · exact Or.inl eq
  · exact Or.inr (Or.inl ((restrictedOrder_pair_iff I hS).mpr ⟨xy,hx,hy⟩))
  · exact Or.inr (Or.inr ((restrictedOrder_pair_iff I hS).mpr ⟨yx,hy,hx⟩))

theorem CUCDLO_local_sigma {ω X R : M.Domain} (hω : M.IsOmega ω)
    (h : CUCDLO_d I ω) (hR : M.IsSetCodedLinearOrder I R X) : SigmaClosed_d I ω X := by
  intro F countF hF U hU
  obtainₛ F',hF' := ⟪D ∈ F | ∃ x ∈ D, x ∈ D⟫
  have countF' := count_subset I Z countF (fun D hD => ((hF' D).mp hD).1)
  obtainₛ G,hG,f,hf,reads := ⟪D ∈ F' ↦ p | RestrictedOrderPair_d(D,R,p)⟫ using I
  case total =>
    intro D _
    obtain ⟨S,hS⟩ := restrictedOrder_exists I Z (D := D) (R := R)
    obtain ⟨p,hp⟩ := I.total D S
    exact ⟨p,S,hS,hp⟩
  case unique =>
    intro D _ p q hp hq
    obtain ⟨S,hS,hp⟩ := hp
    obtain ⟨T,hT,hq⟩ := hq
    have eq := Z.1.eq_of_same_members S T (fun x => (hS x).trans (hT x).symm)
    subst T
    exact I.unique hp hq
  have countG := count_image I Z hω countF' hf
    (fun p hp => ((hG p).mp hp).imp fun D hD => ⟨hD.1,(reads D p).mpr hD⟩)
  have pairs : ∀ p, M.mem p G → DLOPair_d I ω p := by
    intro p hp
    obtain ⟨D,hD,S,hS,hp⟩ := (hG p).mp hp
    obtain ⟨hDF,hne⟩ := (hF' D).mp hD
    exact ⟨D,S,hp,hne,(hF D hDF).2,restrictedOrder_dlo I hR (hF D hDF).1 hS⟩
  have unionU : DLOUnion_d I G U := by
    intro x
    constructor
    · intro hx
      obtain ⟨D,hD,hxD⟩ := (hU x).mp hx
      obtain ⟨p,hp,hread⟩ := hf.2.2 D ((hF' D).mpr ⟨hD,x,hxD,hxD⟩)
      obtain ⟨S,_,hcode⟩ := ((reads D p).mp hread).2
      exact ⟨p,hp,D,S,hcode,hxD⟩
    · rintro ⟨p,hp,D,S,hcode,hxD⟩
      obtain ⟨E,hE,T,_,hcode'⟩ := (hG p).mp hp
      obtain ⟨rfl,rfl⟩ := I.injective hcode hcode'
      exact (hU x).mpr ⟨D,((hF' D).mp hE).1,hxD⟩
  exact h G countG pairs U unionU

set_predicate AllLOFinitePspaces_d / alllofinitepspaces_m (ω) in M using I :=
  ⟪∀ X R P, ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω) →
    DLO_d(X,R) → FiniteCarrier_d(ω,X,P) → Pspace_d(ω,X,P)⟫

theorem cucdlo_pspace {ω : M.Domain} (hω : M.IsOmega ω) (h : CUCDLO_d I ω) :
    AllLOFinitePspaces_d I ω := by
  intro X R P _ hR hP
  exact sigmaClosed_pspace I Z hω (CUCDLO_local_sigma I Z hω h hR.1) hP

/- Reverse: tag each given ordered set with its family member.
Its induced lexicographic order uses the given injection F→ω and given
linear orders. Construct one countable family of blocks, not a chosen
sequence of enumerations of the individual sets. -/

set_predicate TagCarrier_d / tagcarrier_m (F T) in M using I :=
  ⟪∀ t, t ∈ T ↔ ∃ p ∈ F, ∃ D R x, OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,R) ∧
    x ∈ D ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫

set_predicate TagLess_d / tagless_m (f t s) in M using I :=
  ⟪∃ p q x y i j, OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(s,q,y) ∧
    Formula.satisfies_orderedPairMem_iff(p,i,f) ∧ Formula.satisfies_orderedPairMem_iff(q,j,f) ∧
    (i ∈ j ∨ (Formula.satisfies_extensionalEq_iff_eq(p,q) ∧ ∃ D R,
      OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,R) ∧ Formula.satisfies_orderedPairMem_iff(x,y,R)))⟫

set_predicate TagOrder_d / tagorder_m (T f L) in M using I :=
  ⟪∀ t s, Formula.satisfies_orderedPairMem_iff(t,s,L) ↔ t ∈ T ∧ s ∈ T ∧ TagLess_d(f,t,s)⟫

set_predicate TagBlock_d / tagblock_m (T p B) in M using I :=
  ⟪∀ t, t ∈ B ↔ t ∈ T ∧ ∃ x, OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫

theorem tagcarrier_exists {F U : M.Domain} (hU : DLOUnion_d I F U) :
    ∃ T, TagCarrier_d I F T := by
  obtainₛ P,hP := ⟪F × U⟫ using I
  obtainₛ T,hT := ⟪t ∈ P | ∃ p ∈ F, ∃ D R x,
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,D,R) ∧ x ∈ D ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫ using I
  refine ⟨T,fun t => ⟨fun ht => ((hT t).mp ht).2,?_⟩⟩
  rintro ⟨p,hp,D,R,x,hpDR,hx,ht⟩
  exact (hT t).mpr ⟨(hP t).mpr ⟨p,hp,x,(hU x).mpr ⟨p,hp,D,R,hpDR,hx⟩,ht⟩,p,hp,D,R,x,hpDR,hx,ht⟩

theorem tagorder_exists {T f : M.Domain} :
    ∃ L, M.IsSetRelation I L ∧ TagOrder_d I T f L := by
  obtainₛ P,hP := ⟪T × T⟫ using I
  obtainₛ L,hL := ⟪a ∈ P | ∃ t s, OrderedPairConvention.Interpretation.satisfies_code_iff(a,t,s) ∧ TagLess_d(f,t,s)⟫ using I
  refine ⟨L,fun a ha => by
    obtain ⟨_,t,s,hs,_⟩ := (hL a).mp ha
    exact ⟨t,s,hs⟩,fun t s => ?_⟩
  constructor
  · rintro ⟨a,ha,hmem⟩
    obtain ⟨haP,t',s',ha',hl⟩ := (hL a).mp hmem
    obtain ⟨u,hu,v,hv,huv⟩ := (hP a).mp haP
    obtain ⟨rfl,rfl⟩ := I.injective ha ha'
    obtain ⟨rfl,rfl⟩ := I.injective ha huv
    exact ⟨hu,hv,hl⟩
  · rintro ⟨ht,hs,hl⟩
    obtain ⟨a,ha⟩ := I.total t s
    exact ⟨a,ha,(hL a).mpr ⟨(hP a).mpr ⟨t,ht,s,hs,ha⟩,t,s,ha,hl⟩⟩

omit Z in
theorem tagLess_iff {f t s p q x y i j D R : M.Domain}
    (hf : M.IsSetInjectionFromTo I f F ω)
    (ht : I.Codes t p x) (hs : I.Codes s q y)
    (hp : M.PairMember I p i f) (hq : M.PairMember I q j f)
    (hpDR : I.Codes p D R) :
    TagLess_d I f t s ↔ M.mem i j ∨ (p = q ∧ M.PairMember I x y R) := by
  constructor
  · rintro ⟨p',q',x',y',i',j',ht',hs',hp',hq',h⟩
    obtain ⟨rfl,rfl⟩ := I.injective ht ht'
    obtain ⟨rfl,rfl⟩ := I.injective hs hs'
    have ei := hf.1.1.2 p i i' hp hp'
    have ej := hf.1.1.2 q j j' hq hq'
    subst i'
    subst j'
    rcases h with h | ⟨eq,E,S,hES,hxy⟩
    · exact Or.inl h
    · obtain ⟨rfl,rfl⟩ := I.injective hpDR hES
      exact Or.inr ⟨eq,hxy⟩
  · intro h
    refine ⟨p,q,x,y,i,j,ht,hs,hp,hq,?_⟩
    exact h.elim Or.inl (fun ⟨eq,hxy⟩ => Or.inr ⟨eq,D,R,hpDR,hxy⟩)

theorem taggedOrder_dlo {ω F T f L : M.Domain} (hω : M.IsOmega ω)
    (pairs : ∀ p, M.mem p F → DLOPair_d I ω p)
    (hf : M.IsSetInjectionFromTo I f F ω) (hT : TagCarrier_d I F T)
    (hLrel : M.IsSetRelation I L) (hL : TagOrder_d I T f L) : DLO_d I T L := by
  have wo := hω.isOrdinal (ZF.modelsKP Z)
  refine ⟨⟨hLrel,⟨?_,?_⟩,?_⟩,fun t s h => ⟨((hL t s).mp h).1,((hL t s).mp h).2.1⟩⟩
  · intro t ht h
    obtain ⟨p,hp,D,R,x,hpDR,hx,hcode⟩ := (hT t).mp ht
    obtain ⟨D',R',hpDR',_,_,hR⟩ := pairs p hp
    obtain ⟨rfl,rfl⟩ := I.injective hpDR hpDR'
    obtain ⟨i,hi,hpi⟩ := hf.1.2.2 p hp
    rcases (tagLess_iff I hf hcode hcode hpi hpi hpDR).mp ((hL t t).mp h).2.2 with hii | ⟨_,hxx⟩
    · exact wo.wellOrder.linear.irrefl i hi hii
    · exact hR.1.2.1.1 x hx hxx
  · intro t ht s hs u hu hts hsu
    obtain ⟨p,hp,D,R,x,hpDR,hx,htc⟩ := (hT t).mp ht
    obtain ⟨q,hq,E,S,y,hqES,hy,hsc⟩ := (hT s).mp hs
    obtain ⟨r,hr,B,V,z,hrBV,hz,huc⟩ := (hT u).mp hu
    obtain ⟨i,hi,hpi⟩ := hf.1.2.2 p hp
    obtain ⟨j,hj,hqj⟩ := hf.1.2.2 q hq
    obtain ⟨k,hk,hrk⟩ := hf.1.2.2 r hr
    have a := (tagLess_iff I hf htc hsc hpi hqj hpDR).mp ((hL t s).mp hts).2.2
    have b := (tagLess_iff I hf hsc huc hqj hrk hqES).mp ((hL s u).mp hsu).2.2
    apply (hL t u).mpr
    refine ⟨ht,hu,(tagLess_iff I hf htc huc hpi hrk hpDR).mpr ?_⟩
    rcases a with hij | ⟨eq,hxy⟩ <;> rcases b with hjk | ⟨eq',hyz⟩
    · exact Or.inl (wo.wellOrder.linear.trans i hi j hj k hk hij hjk)
    · subst r
      have jk := hf.1.1.2 q j k hqj hrk
      exact Or.inl (jk ▸ hij)
    · subst q
      have ij := hf.1.1.2 p i j hpi hqj
      exact Or.inl (ij.symm ▸ hjk)
    · subst q
      subst r
      obtain ⟨rfl,rfl⟩ := I.injective hpDR hqES
      obtain ⟨rfl,rfl⟩ := I.injective hpDR hrBV
      obtain ⟨D',R',hpDR',_,_,hR⟩ := pairs p hp
      obtain ⟨rfl,rfl⟩ := I.injective hpDR hpDR'
      exact Or.inr ⟨rfl,hR.1.2.1.2 x hx y hy z hz hxy hyz⟩
  · intro t ht s hs
    obtain ⟨p,hp,D,R,x,hpDR,hx,htc⟩ := (hT t).mp ht
    obtain ⟨q,hq,E,S,y,hqES,hy,hsc⟩ := (hT s).mp hs
    obtain ⟨i,hi,hpi⟩ := hf.1.2.2 p hp
    obtain ⟨j,hj,hqj⟩ := hf.1.2.2 q hq
    rcases wo.compare_eq_l Z.1 hi hj with eq | hij | hji
    · subst j
      have eq := hf.2 p q i hpi hqj
      subst q
      obtain ⟨rfl,rfl⟩ := I.injective hpDR hqES
      obtain ⟨D',R',hpDR',_,_,hR⟩ := pairs p hp
      obtain ⟨rfl,rfl⟩ := I.injective hpDR hpDR'
      rcases hR.1.2.2 x hx y hy with eq | hxy | hyx
      · have ex := Z.1.eq_of_same_members x y eq
        subst y
        have et := I.unique htc hsc
        exact Or.inl (fun a => et ▸ Iff.rfl)
      · exact Or.inr (Or.inl ((hL t s).mpr ⟨ht,hs,(tagLess_iff I hf htc hsc hpi hqj hpDR).mpr (Or.inr ⟨rfl,hxy⟩)⟩))
      · exact Or.inr (Or.inr ((hL s t).mpr ⟨hs,ht,(tagLess_iff I hf hsc htc hqj hpi hpDR).mpr (Or.inr ⟨rfl,hyx⟩)⟩))
    · exact Or.inr (Or.inl ((hL t s).mpr ⟨ht,hs,(tagLess_iff I hf htc hsc hpi hqj hpDR).mpr (Or.inl hij)⟩))
    · exact Or.inr (Or.inr ((hL s t).mpr ⟨hs,ht,(tagLess_iff I hf hsc htc hqj hpi hqES).mpr (Or.inl hji)⟩))

set_predicate TagProjection_d / tagprojection_m (t x) in M using I :=
  ⟪∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫

theorem allLO_pspace_cucdlo {ω : M.Domain} (hω : M.IsOmega ω)
    (hps : AllLOFinitePspaces_d I ω) : CUCDLO_d I ω := by
  intro F countF pairs U hU
  obtain ⟨f,hf⟩ := countF
  obtain ⟨T,hT⟩ := tagcarrier_exists I Z hU
  obtain ⟨L,hLrel,hL⟩ := tagorder_exists I Z (T := T) (f := f)
  have hlo := taggedOrder_dlo I Z hω pairs hf hT hLrel hL
  have countT : M.CardinalLessOrEqual I T ω := by
    by_cases hc : M.CardinalLessOrEqual I T ω
    · exact hc
    · obtain ⟨P,hP⟩ := finite_carrier_exists I Z (ω := ω) (X := T)
      have hσ := pspace_sigmaClosed I Z hω hP (hps T L P hc hlo hP)
      obtainₛ G,hG,g,hg,reads := ⟪p ∈ F ↦ B | TagBlock_d(T,p,B)⟫ using I
      case total =>
        intro p _
        obtainₛ B,hB := ⟪t ∈ T | ∃ x, OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫ using I
        exact ⟨B,hB⟩
      case unique => exact fun _ _ B C hB hC => Z.1.eq_of_same_members B C (fun t => (hB t).trans (hC t).symm)
      have countG := count_image I Z hω ⟨f,hf⟩ hg
        (fun B hB => ((hG B).mp hB).imp fun p hp => ⟨hp.1,(reads p B).mpr hp⟩)
      have smallG : ∀ B, M.mem B G → CountSub_d I ω T B := by
        intro B hB
        obtain ⟨p,hp,hB⟩ := (hG B).mp hB
        obtain ⟨D,R,hpDR,_,countD,_⟩ := pairs p hp
        obtainₛ j,hj,jread := ⟪t ∈ B ↦ x ∈ D | OrderedPairConvention.Interpretation.satisfies_code_iff(t,p,x)⟫ using I
        case total => exact fun t ht => ((hB t).mp ht).2
        case unique => exact fun _ _ x y hx hy => (I.injective hx hy).2
        case bound =>
          intro t x ht htx
          obtain ⟨q,hq,E,S,y,hqES,hy,hty⟩ := (hT t).mp ((hB t).mp ht).1
          obtain ⟨rfl,rfl⟩ := I.injective htx hty
          obtain ⟨rfl,rfl⟩ := I.injective hpDR hqES
          exact hy
        have injJ : M.IsSetInjectionFromTo I j B D := ⟨hj,fun t s x ht hs => I.unique ((jread t x).mp ht).2 ((jread s x).mp hs).2⟩
        obtain ⟨k,hk⟩ := countD
        exact ⟨fun t ht => ((hB t).mp ht).1,ZF.exists_compositionInjection Z I injJ hk⟩
      have unionT : M.IsUnionOf T G := by
        intro t
        constructor
        · intro ht
          obtain ⟨p,hp,D,R,x,hpDR,hx,htc⟩ := (hT t).mp ht
          obtain ⟨B,hB,hread⟩ := hg.2.2 p hp
          exact ⟨B,hB,(((reads p B).mp hread).2 t).mpr ⟨ht,x,htc⟩⟩
        · rintro ⟨B,hB,ht⟩
          exact (smallG B hB).1 t ht
      exact hσ G countG smallG T unionT
  obtainₛ j,hj,jread := ⟪t ∈ T ↦ x ∈ U | TagProjection_d(t,x)⟫ using I
  case total =>
    intro t ht
    obtain ⟨p,_,_,_,x,_,_,htx⟩ := (hT t).mp ht
    exact ⟨x,p,htx⟩
  case unique =>
    intro t _ x y hx hy
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact (I.injective hp hq).2
  case bound =>
    intro t x ht hx
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq,D,R,y,hqDR,hy,hty⟩ := (hT t).mp ht
    obtain ⟨rfl,rfl⟩ := I.injective hp hty
    exact (hU x).mpr ⟨p,hq,D,R,hqDR,hy⟩
  have onto : M.IsSetSurjectiveOnto I j T U := by
    intro x hx
    obtain ⟨p,hp,D,R,hpDR,hxD⟩ := (hU x).mp hx
    obtain ⟨t,ht⟩ := I.total p x
    have htT := (hT t).mpr ⟨p,hp,D,R,x,hpDR,hxD,ht⟩
    exact ⟨t,htT,(jread t x).mpr ⟨htT,p,ht⟩⟩
  exact count_image I Z hω countT hj onto

/-- Source Q11.4, with actual internal linear orders and their tagged sum. -/
theorem question_11_4 {ω : M.Domain} (hω : M.IsOmega ω) :
    CUCDLO_d I ω ↔ AllLOFinitePspaces_d I ω :=
  ⟨cucdlo_pspace I Z hω,allLO_pspace_cucdlo I Z hω⟩

/-- The literal Definition 2.4(19) version in which the family is given by
an ω-indexed sequence of nonempty linearly ordered countable sets. -/
set_predicate CUCDLOSequence_d / cucdlosequence_m (ω) in M using I :=
  ⟪∀ F f, Formula.satisfies_isFunctionFromTo_iff(f,ω,F) ∧
    Formula.satisfies_isSurjectiveOnto_iff(f,ω,F) → (∀ p ∈ F, DLOPair_d(ω,p)) →
    ∀ U, DLOUnion_d(F,U) → Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

theorem cucdlo_sequence_iff {ω : M.Domain} (hω : M.IsOmega ω) :
    CUCDLOSequence_d I ω ↔ CUCDLO_d I ω := by
  constructor
  · intro h F countF pairs U hU
    by_cases hne : ∃ p, M.mem p F
    · obtain ⟨p,hp⟩ := hne
      obtain ⟨g,hg⟩ := countF
      obtain ⟨f,hf,read⟩ := ZF.injection_retract_l I Z hg (fun _ hx => hx) hp
      have onto : M.IsSetSurjectiveOnto I f ω F := by
        intro x hx
        obtain ⟨i,hi,hxi⟩ := hg.1.2.2 x hx
        exact ⟨i,hi,read x i hxi⟩
      exact h F f ⟨hf,onto⟩ pairs U hU
    · exact ZF.finite_countable_l I Z hω (ZF.finite_empty_l I Z hω
        (fun x hx => by obtain ⟨p,hp,_⟩ := (hU x).mp hx; exact hne ⟨p,hp⟩))
  · intro h F f ⟨hf,onto⟩ pairs U hU
    have countF := count_image I Z hω (ZF.exists_inclusionInjection Z I (fun _ hx => hx)) hf onto
    exact h F countF pairs U hU

theorem question_11_4_literal {ω : M.Domain} (hω : M.IsOmega ω) :
    CUCDLOSequence_d I ω ↔ AllLOFinitePspaces_d I ω :=
  (cucdlo_sequence_iff I Z hω).trans (question_11_4 I Z hω)

end TachtsisWajch

#print axioms TachtsisWajch.regular_omega1_local_sigma
#print axioms TachtsisWajch.question_11_3_1
#print axioms TachtsisWajch.question_11_3_1_iff
#print axioms TachtsisWajch.CUCDLO_local_sigma
#print axioms TachtsisWajch.taggedOrder_dlo
#print axioms TachtsisWajch.question_11_4

#print axioms TachtsisWajch.question_11_4_literal
