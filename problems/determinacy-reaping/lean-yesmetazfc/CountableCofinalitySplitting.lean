import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
import YesMetaZFC.SetTheory.Card.Cofinality
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

namespace BahrkeTrang
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (hE : Extensional M)

set_predicate Increasing_d / increasing_m (f) in M using I :=
  ⟪∀ i j u v, i∈j → Formula.satisfies_orderedPairMem_iff(i,u,f) →
    Formula.satisfies_orderedPairMem_iff(j,v,f) → u∈v⟫

theorem ord_inc_value (Z : M.Models ZF) {α β f : M.Domain}
    (hα : M.IsOrdinal α) (_hβ : M.IsOrdinal β) (hf : M.IsSetFunctionFromTo I f α β)
    (hinc : Increasing_d I f) :
    ∀ i v, M.PairMember I i v f → ¬ M.mem v i := by
  obtainₛ D,hD := ⟪i∈α | ∃ v∈i, Formula.satisfies_orderedPairMem_iff(i,v,f)⟫ using I
  intro i v hiv hvi
  obtain ⟨j,hj,hmin⟩ := hα.least_eq_l Z.1 (fun k hk => ((hD k).mp hk).1)
    ⟨i,(hD i).mpr ⟨hf.input_mem_of_pairMember hiv,v,hvi,hiv⟩⟩
  obtain ⟨hjα,w,hwj,hjw⟩ := (hD j).mp hj
  have hwα := hα.transitive j hjα w hwj
  obtain ⟨t,htβ,hwt⟩ := hf.2.2 w hwα
  have htw := hinc w j t w hwj hwt hjw
  rcases hmin w ((hD w).mpr ⟨hwα,t,htw,hwt⟩) with e|hjw'
  · exact hα.wellOrder.linear.irrefl j hjα (e ▸ hwj)
  · exact hα.wellOrder.linear.irrefl j hjα (hα.wellOrder.linear.trans j hjα w hwα j hjα hjw' hwj)

theorem ord_inc_dom_le (Z : M.Models ZF) {α β f : M.Domain}
    (hα : M.IsOrdinal α) (hβ : M.IsOrdinal β) (hf : M.IsSetFunctionFromTo I f α β)
    (hinc : Increasing_d I f) : α=β ∨ M.mem α β := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hα hβ with e|h|h
  · exact Or.inl e
  · exact Or.inr h
  · obtain ⟨v,hv,hβv⟩ := hf.2.2 β h
    exact False.elim (ord_inc_value I Z hα hβ hf hinc β v hβv hv)

/-- Every set of ordinals has its actual increasing enumeration by an
internal ordinal. -/
theorem ordinal_subset_enum (Z : M.Models ZF) {κ X : M.Domain}
    (hκ : M.IsOrdinal κ) (hX : M.MemberSubset X κ) :
    ∃ θ f, M.IsOrdinal θ ∧ M.IsSetBijectionFromTo I f θ X ∧ Increasing_d I f := by
  obtain ⟨R,θ,hR,hwell,ht⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I hκ hX
  have hθ := ht.isOrdinal Z I hwell
  obtain ⟨c,hc,hr⟩ := ht
  have hcf : M.IsSetFunctionFromTo I c X θ := by
    refine ⟨hc.1,hc.2.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := (hc.2.1 x).mp hx
    exact ⟨y,(hr y).mpr ⟨x,hy⟩,hy⟩
  have hcb : M.IsSetBijectionFromTo I c X θ := ⟨⟨hcf,hc.isSetInjective Z I hwell⟩,fun y hy => by
    obtain ⟨x,hxy⟩ := (hr y).mp hy
    exact ⟨x,hcf.input_mem_of_pairMember hxy,hxy⟩⟩
  obtain ⟨f,hf,hread⟩ := ZF.exists_inverseBijectionWithPairs Z I hcb
  refine ⟨θ,f,hθ,hf,?_⟩
  intro i j u v hij hiu hjv
  exact ((hR u v).mp ((hc.relation_iff_mem Z I hwell
    ((hread i u).mp hiu) ((hread j v).mp hjv)).mpr hij)).2.2

theorem ordinal_enum_fun_to_bound {κ X θ f : M.Domain}
    (hX : M.MemberSubset X κ) (hf : M.IsSetFunctionFromTo I f θ X) :
    M.IsSetFunctionFromTo I f θ κ := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro i hi
  obtain ⟨v,hv,hiv⟩ := hf.2.2 i hi
  exact ⟨v,hX v hv,hiv⟩

/-- If x has the cardinality of κ, deleting an initial bounded segment
still leaves order type κ. The proof uses only well-orderable cardinal
arithmetic, including when κ is a singular successor in ZF. -/
theorem tail_enum (Z : M.Models ZF) {ω κ x r : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hwκ : ω=κ ∨ M.mem ω κ)
    (hx : M.MemberSubset x κ) (hxe : M.Equinumerous I x κ) (hr : M.mem r κ) :
    ∃ U f, (∀ y, M.mem y U ↔ M.mem y x ∧ ¬ M.mem y r) ∧
      M.IsSetBijectionFromTo I f κ U ∧ Increasing_d I f := by
  obtainₛ U,hU := ⟪y∈x | y∉r⟫
  obtain ⟨θ,f,hθ,hf,hinc⟩ := ordinal_subset_enum I Z hκ.1 (fun y hy => hx y ((hU y).mp hy).1)
  have hto := ordinal_enum_fun_to_bound I (fun y hy => hx y ((hU y).mp hy).1) hf.1.1
  have hθle := ord_inc_dom_le I Z hθ hκ.1 hto hinc
  have hn : ¬ M.mem θ κ := by
    intro hθκ
    obtainₛ V,hV := ⟪y∈x | y∈r⟫
    have Vr := ZF.exists_inclusionInjection Z I (fun y hy => ((hV y).mp hy).2)
    obtain ⟨q,hq,_⟩ := ZF.exists_inverseBijectionWithPairs Z I hf
    have union : M.IsUnionOfTwo x U V := by
      intro y
      classical
      constructor
      · intro hy
        by_cases h : M.mem y r
        · exact Or.inr ((hV y).mpr ⟨hy,h⟩)
        · exact Or.inl ((hU y).mpr ⟨hy,h⟩)
      · rintro (hy|hy)
        · exact ((hU y).mp hy).1
        · exact ((hV y).mp hy).1
    have finish ν (hν : M.mem ν κ) (hxν : M.CardinalLessOrEqual I x ν) : False := by
      obtain ⟨q,hq⟩ := hxν
      obtain ⟨g,hg⟩ := hxe.symm Z I
      have κν := ZF.exists_compositionInjection Z I hg.1 hq
      have νκ := ZF.exists_inclusionInjection Z I (hκ.1.transitive ν hν)
      exact hκ.2 ν hν (ZF.equinumerous_of_cardinalLessOrEqual Z I νκ κν)
    rcases hwκ with eq|hωκ
    · subst κ
      obtain ⟨ν,hν,hbound⟩ := ZF.finite_union_size_l I Z hw hθκ hr
      exact finish ν hν (hbound U V x union ⟨q,hq.1⟩ Vr)
    · obtain ⟨ν,hν,hνinf,hrν,hθν⟩ := ZF.common_cardinal_l I Z hκ.1 hωκ hr hθκ
      obtain ⟨a,ha⟩ := Vr
      obtain ⟨b,hb⟩ := hrν
      obtain ⟨c,hc⟩ := hθν
      have Vν := ZF.exists_compositionInjection Z I ha hb
      have Uν := ZF.exists_compositionInjection Z I hq.1 hc
      exact finish ν hν (ZF.infinite_union_two_l I Z hw hνinf Uν Vν union)
  rcases hθle with e|h
  · subst θ
    exact ⟨U,f,hU,hf,hinc⟩
  · exact False.elim (hn h)

set_predicate Growth_d / growth_m (ω ρ x n m) in M using I :=
  ⟪n∈m ∧ m∈ω ∧ ∃ r s, Formula.satisfies_orderedPairMem_iff(n,r,ρ) ∧
    Formula.satisfies_orderedPairMem_iff(m,s,ρ) ∧
    ∃ f, Formula.satisfies_isFunctionFromTo_iff(f,r,x) ∧ Increasing_d(f) ∧
      ∀ i v, Formula.satisfies_orderedPairMem_iff(i,v,f) → v∉r ∧ v∈s⟫

theorem cofinal_read {ω κ ρ : M.Domain}
    (hρ : M.IsCofinalOrdinalSequence I ρ ω κ) {v : M.Domain} (hv : M.mem v κ) :
    ∃ j s, M.mem j ω ∧ M.PairMember I j s ρ ∧ M.mem v s := by
  obtain ⟨R,hR,hU⟩ := hρ.2.2.1.2.2
  obtain ⟨s,hs,hvs⟩ := (hU v).mp hv
  obtain ⟨j,hjs⟩ := (hR s).mp hs
  exact ⟨j,s,(hρ.2.1.1.1.2.2 j).mpr ⟨s,hjs⟩,hjs,hvs⟩


theorem cofinal_function {ω κ ρ : M.Domain} (hρ : M.IsCofinalOrdinalSequence I ρ ω κ) :
    M.IsSetFunctionFromTo I ρ ω κ := by
  refine ⟨hρ.2.1.1.1.2.1,hρ.2.1.1.1.2.2,?_⟩
  intro n hn
  obtain ⟨v,hv⟩ := (hρ.2.1.1.1.2.2 n).mp hn
  exact ⟨v,hρ.value_mem hn hv,hv⟩

theorem growth_exists (Z : M.Models ZF) {ω κ ρ x n : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hwκ : ω=κ ∨ M.mem ω κ)
    (hρ : M.IsCofinalOrdinalSequence I ρ ω κ)
    (hx : M.MemberSubset x κ) (hxe : M.Equinumerous I x κ) (hn : M.mem n ω) :
    ∃ m, Growth_d I ω ρ x n m := by
  have hrf := cofinal_function I hρ
  obtain ⟨r,hr,hnr⟩ := hrf.2.2 n hn
  obtain ⟨U,f,hU,hf,hinc⟩ := tail_enum I Z hw hκ hwκ hx hxe hr
  obtain ⟨v,hv,hrv⟩ := hf.1.1.2.2 r hr
  have hvκ := hx v ((hU v).mp hv).1
  obtain ⟨m,s,hm,hms,hvs⟩ := cofinal_read I hρ hvκ
  have hs := hrf.output_mem_of_pairMember hms
  have hr_s : M.mem r s := by
    rcases hκ.1.compare_eq_l Z.1 hr hvκ with eq|hrv'|hvr
    · exact eq.symm ▸ hvs
    · exact hκ.1.wellOrder.linear.trans r hr v hvκ s hs hrv' hvs
    · exact False.elim (((hU v).mp hv).2 hvr)
  have hnm : M.mem n m := by
    have o := hw.isOrdinal (ZF.modelsKP Z)
    rcases o.compare_eq_l Z.1 hn hm with eq|hnm|hmn
    · subst m
      have eq := hrf.1.2 n r s hnr hms
      exact False.elim (hκ.1.wellOrder.linear.irrefl r hr (eq.symm ▸ hr_s))
    · exact hnm
    · have hsr := hρ.2.1.2 m hm n hn hmn s r hms hnr
      exact False.elim (hκ.1.wellOrder.linear.irrefl r hr
        (hκ.1.wellOrder.linear.trans r hr s hs r hr hr_s hsr))
  obtain ⟨g,hg⟩ := ZF.exists_restriction Z I f r
  have hgr := hg.isSetFunctionFromTo hf.1.1 (hκ.1.transitive r hr)
  have hgx : M.IsSetFunctionFromTo I g r x := ⟨hgr.1,hgr.2.1,fun i hi => by
    obtain ⟨y,hy,hiy⟩ := hgr.2.2 i hi
    exact ⟨y,((hU y).mp hy).1,hiy⟩⟩
  exact ⟨m,hnm,hm,r,s,hnr,hms,g,hgx,fun i j a b hij hia hjb =>
    hinc i j a b hij ((hg.2 i a).mp hia).2 ((hg.2 j b).mp hjb).2,
    fun i y hiy => ⟨((hU y).mp (hgr.output_mem_of_pairMember hiy)).2,
      hκ.1.wellOrder.linear.trans y (hx y (hgx.output_mem_of_pairMember hiy)) v hvκ s hs
        (hinc i r y v (hgr.input_mem_of_pairMember hiy) ((hg.2 i y).mp hiy).2 hrv) hvs⟩⟩

set_predicate LeastGrowth_d / leastgrowth_m (ω ρ x n m) in M using I :=
  ⟪Growth_d(ω,ρ,x,n,m) ∧ ∀ j, Growth_d(ω,ρ,x,n,j) → j∉m⟫

theorem least_growth_exists (Z : M.Models ZF) {ω κ ρ x n : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hwκ : ω=κ ∨ M.mem ω κ)
    (hρ : M.IsCofinalOrdinalSequence I ρ ω κ)
    (hx : M.MemberSubset x κ) (hxe : M.Equinumerous I x κ) (hn : M.mem n ω) :
    ∃ m, LeastGrowth_d I ω ρ x n m ∧ ∀ j, LeastGrowth_d I ω ρ x n j → j=m := by
  obtain ⟨m,hm⟩ := growth_exists I Z hw hκ hwκ hρ hx hxe hn
  obtainₛ S,hS := ⟪j∈ω | Growth_d(ω,ρ,x,n,j)⟫ using I
  have o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨l,hl,hmin⟩ := o.least_eq_l Z.1 (fun j hj => ((hS j).mp hj).1)
    ⟨m,(hS m).mpr ⟨hm.2.1,hm⟩⟩
  obtain ⟨hlω,hlG⟩ := (hS l).mp hl
  have hleast j (hj : Growth_d I ω ρ x n j) : ¬ M.mem j l := by
    intro hjl
    rcases hmin j ((hS j).mpr ⟨hj.2.1,hj⟩) with e|hlj
    · exact o.wellOrder.linear.irrefl l hlω (e ▸ hjl)
    · exact o.wellOrder.linear.irrefl l hlω (o.wellOrder.linear.trans l hlω j hj.2.1 l hlω hlj hjl)
  refine ⟨l,⟨hlG,hleast⟩,?_⟩
  intro j hj
  rcases o.compare_eq_l Z.1 hj.1.2.1 hlω with e|h|h
  · exact e
  · exact False.elim (hleast j hj.1 h)
  · exact False.elim (hj.2 l hlG h)

set_predicate GrowthFn_d / growthfn_m (ω ρ x f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,ω,ω) ∧
    ∀ n∈ω, ∀ m, Formula.satisfies_orderedPairMem_iff(n,m,f) → LeastGrowth_d(ω,ρ,x,n,m)⟫

theorem growth_fn_exists (Z : M.Models ZF) {ω κ ρ x : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hwκ : ω=κ ∨ M.mem ω κ)
    (hρ : M.IsCofinalOrdinalSequence I ρ ω κ)
    (hx : M.MemberSubset x κ) (hxe : M.Equinumerous I x κ) :
    ∃ f, GrowthFn_d I ω ρ x f ∧ ∀ g, GrowthFn_d I ω ρ x g → g=f := by
  obtainₛ f,hf,hread := ⟪n∈ω ↦ m∈ω | LeastGrowth_d(ω,ρ,x,n,m)⟫ using I
  case total =>
    intro n hn
    obtain ⟨m,hm,_⟩ := least_growth_exists I Z hw hκ hwκ hρ hx hxe hn
    exact ⟨m,hm⟩
  case unique =>
    intro n hn m j hm hj
    obtain ⟨l,_,hu⟩ := least_growth_exists I Z hw hκ hwκ hρ hx hxe hn
    exact (hu m hm).trans (hu j hj).symm
  case bound => exact fun _ _ _ h => h.1.2.1
  have hfn : GrowthFn_d I ω ρ x f := ⟨hf,fun n _ m hnm => ((hread n m).mp hnm).2⟩
  refine ⟨f,hfn,?_⟩
  intro g hg
  have hgf : M.IsSetFunctionFromTo I g ω ω := hg.1
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hgf.1.1 hf.1.1
  intro n m
  constructor
  · intro h
    exact (hread n m).mpr ⟨hg.1.input_mem_of_pairMember h,hg.2 n (hg.1.input_mem_of_pairMember h) m h⟩
  · intro h
    have hn := hf.input_mem_of_pairMember h
    obtain ⟨j,hj,hnj⟩ := hg.1.2.2 n hn
    obtain ⟨l,_,hu⟩ := least_growth_exists I Z hw hκ hwκ hρ hx hxe hn
    have eq := (hu j (hg.2 n hn j hnj)).trans (hu m (hfn.2 n hn m h)).symm
    exact eq ▸ hnj


/-- A well-orderable subset of B is countable whenever Hartogs(ω)
does not inject into B. -/
theorem wellorderable_small (Z : M.Models ZF) {ω B X α lam : M.Domain}
    (hlam : M.IsHartogsNumber I lam ω) (hα : M.IsOrdinal α)
    (hX : M.MemberSubset X B) (hwX : M.CardinalLessOrEqual I X α)
    (hno : ¬ M.CardinalLessOrEqual I lam B) : M.CardinalLessOrEqual I X ω := by
  obtain ⟨f,hf⟩ := hwX
  obtain ⟨U,hU⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
  have hUα : M.MemberSubset U α := fun u hu => by
    obtain ⟨x,hxu⟩ := (hU u).mp hu
    exact hf.1.output_mem_of_pairMember hxu
  have hfb : M.IsSetBijectionFromTo I f X U := ⟨⟨⟨hf.1.1,hf.1.2.1,fun x hx => by
    obtain ⟨u,hu,hxu⟩ := hf.1.2.2 x hx
    exact ⟨u,(hU u).mpr ⟨x,hxu⟩,hxu⟩⟩,hf.2⟩,fun u hu => by
      obtain ⟨x,hxu⟩ := (hU u).mp hu
      exact ⟨x,hf.1.input_mem_of_pairMember hxu,hxu⟩⟩
  obtain ⟨θ,g,hθ,hg,_⟩ := ordinal_subset_enum I Z hα hUα
  obtain ⟨j,hj,_⟩ := ZF.exists_inverseBijectionWithPairs Z I hg
  obtain ⟨e,he⟩ := ZF.exists_compositionInjection Z I hfb.1 hj.1
  obtain ⟨f',hf',_⟩ := ZF.exists_inverseBijectionWithPairs Z I hfb
  obtain ⟨k,hk⟩ := ZF.exists_compositionInjection Z I hg.1 hf'.1
  have hθlam : M.mem θ lam := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hθ hlam.1 with eq|h|h
    · subst θ
      obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I hX
      exact False.elim (hno (ZF.exists_compositionInjection Z I hk hr))
    · exact h
    · obtain ⟨t,ht⟩ := ZF.exists_inclusionInjection Z I (hθ.transitive lam h)
      obtain ⟨u,hu⟩ := ZF.exists_compositionInjection Z I ht hk
      obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z I hX
      exact False.elim (hno (ZF.exists_compositionInjection Z I hu hr))
  obtain ⟨l,hl⟩ := (hlam.2 θ hθ).mp hθlam
  exact ZF.exists_compositionInjection Z I he hl

theorem growth_family (Z : M.Models ZF) {ω κ ρ R α B lam : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hwκ : ω=κ ∨ M.mem ω κ)
    (hρ : M.IsCofinalOrdinalSequence I ρ ω κ) (hB : Baire_d I ω B)
    (hlam : M.IsHartogsNumber I lam ω) (hno : ¬ M.CardinalLessOrEqual I lam B)
    (hα : M.IsOrdinal α) (hR : M.CardinalLessOrEqual I R α)
    (hsmall : ∀ x, M.mem x R → M.MemberSubset x κ ∧ M.Equinumerous I x κ) :
    ∃ F, M.MemberSubset F B ∧ M.CardinalLessOrEqual I F ω ∧
      ∀ x, M.mem x R → ∃ f, M.mem f F ∧ GrowthFn_d I ω ρ x f := by
  obtainₛ F,hF := ⟪f∈B | ∃ x∈R, GrowthFn_d(ω,ρ,x,f)⟫ using I
  obtainₛ g,hg,hread := ⟪x∈R ↦ f∈F | GrowthFn_d(ω,ρ,x,f)⟫ using I
  case total =>
    intro x hx
    obtain ⟨f,hf,_⟩ := growth_fn_exists I Z hw hκ hwκ hρ (hsmall x hx).1 (hsmall x hx).2
    exact ⟨f,hf⟩
  case unique =>
    intro x hx f g hf hg
    obtain ⟨j,_,hu⟩ := growth_fn_exists I Z hw hκ hwκ hρ (hsmall x hx).1 (hsmall x hx).2
    exact (hu f hf).trans (hu g hg).symm
  case bound =>
    intro x f hx hf
    exact (hF f).mpr ⟨(hB.2 f).mpr hf.1,x,hx,hf⟩
  have hFB : M.MemberSubset F B := fun f hf => ((hF f).mp hf).1
  have onto : M.IsSetSurjectiveOnto I g R F := by
    intro f hf
    obtain ⟨_,x,hx,hgf⟩ := (hF f).mp hf
    exact ⟨x,hx,(hread x f).mpr ⟨hx,hgf⟩⟩
  have hFα := ZF.ordinal_image_bound_l I Z hα hR hg onto
  exact ⟨F,hFB,wellorderable_small I Z hlam hα hFB hFα hno,
    fun x hx => by
      obtain ⟨f,hf,hxf⟩ := hg.2.2 x hx
      exact ⟨f,hf,((hread x f).mp hxf).2⟩⟩


set_predicate Bound_d / bound_m (ω F j a b) in M using I,hE :=
  ⟪a∈b ∧ b∈ω ∧ ∀ f∈F, ∀ i, Formula.satisfies_orderedPairMem_iff(f,i,j) →
    (i∈a ∨ Formula.satisfies_extensionalEq_iff_eq(i,a)) →
    ∀ m, Formula.satisfies_orderedPairMem_iff(a,m,f) → m∈b⟫

theorem bound_exists (Z : M.Models ZF) {ω B F j a : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hFB : M.MemberSubset F B)
    (hj : M.IsSetInjectionFromTo I j F ω) (ha : M.mem a ω) :
    ∃ b, Bound_d I ω F j a b := by
  classical
  obtain ⟨n,hn,hnw⟩ := hw.1.2 a ha
  have oa := hw.isOrdinal (ZF.modelsKP Z)
  obtainₛ H,hH,hread := ⟪i∈n ↦ v∈ω |
    (∃ f∈F, Formula.satisfies_orderedPairMem_iff(f,i,j) ∧ Formula.satisfies_orderedPairMem_iff(a,v,f)) ∨
    ((∀ f∈F, ¬ Formula.satisfies_orderedPairMem_iff(f,i,j)) ∧ v=a)⟫ using I
  case total =>
    intro i hi
    by_cases ex : ∃ f, M.mem f F ∧ M.PairMember I f i j
    · obtain ⟨f,hf,hfi⟩ := ex
      obtain ⟨v,hv,hav⟩ := ((hB.2 f).mp (hFB f hf)).2.2 a ha
      exact ⟨v,Or.inl ⟨f,hf,hfi,hav⟩⟩
    · exact ⟨a,Or.inr ⟨fun f hf hfi => ex ⟨f,hf,hfi⟩,rfl⟩⟩
  case unique =>
    rintro i _ v w (⟨f,hf,hfi,hav⟩|⟨hnv,ev⟩) (⟨g,hg,hgi,haw⟩|⟨hnw,ew⟩)
    · have eq := hj.2 f g i hfi hgi
      subst g
      exact ((hB.2 f).mp (hFB f hf)).1.2 a v w hav haw
    · exact False.elim (hnw f hf hfi)
    · exact False.elim (hnv g hg hgi)
    · exact ev.trans ew.symm
  case bound =>
    rintro _ v _ (⟨f,hf,_,hav⟩|⟨_,ev⟩)
    · exact ((hB.2 f).mp (hFB f hf)).output_mem_of_pairMember hav
    · exact ev.symm ▸ ha
  obtain ⟨D,hD⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
  have hDn : M.IsSetFunctionFromTo I H n D := ⟨hH.1,hH.2.1,fun i hi => by
    obtain ⟨v,hv,hiv⟩ := hH.2.2 i hi
    exact ⟨v,(hD v).mpr ⟨i,hiv⟩,hiv⟩⟩
  have Dfinite := ZF.finite_image_l I Z hw (show Finite_d I ω n from
    ⟨n,hnw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) hDn
    (fun v hv => by obtain ⟨i,hiv⟩ := (hD v).mp hv; exact ⟨i,hH.input_mem_of_pairMember hiv,hiv⟩)
  have Dsub : M.MemberSubset D ω := fun v hv => by
    obtain ⟨i,hiv⟩ := (hD v).mp hv
    exact hH.output_mem_of_pairMember hiv
  obtain ⟨t,ht,hDt⟩ := ZF.finite_nat_bound_l I Z hw Dfinite Dsub
  have upper (b : M.Domain) (hb : M.mem b ω) (hab : M.mem a b) (htb : t=b ∨ M.mem t b) :
      Bound_d I ω F j a b := by
    refine ⟨hab,hb,?_⟩
    intro f hf i hfi hi m ham
    have hin : M.mem i n := (hn i).mpr (hi.elim Or.inl (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)))
    have him := (hread i m).mpr ⟨hin,Or.inl ⟨f,hf,hfi,ham⟩⟩
    have hmt := hDt m ((hD m).mpr ⟨i,him⟩)
    rcases htb with eq|htb
    · exact eq ▸ hmt
    · exact (oa.mem hb).transitive t htb m hmt
  rcases oa.compare_eq_l Z.1 ha ht with eq|hat|hta
  · exact ⟨n,upper n hnw hn.predecessor_mem (Or.inr (eq ▸ hn.predecessor_mem))⟩
  · exact ⟨t,upper t ht hat (Or.inl rfl)⟩
  · exact ⟨n,upper n hnw hn.predecessor_mem (Or.inr ((hn t).mpr (Or.inl hta)))⟩

set_predicate LeastBound_d / leastbound_m (ω F j a b) in M using I :=
  ⟪Bound_d(ω,F,j,a,b) ∧ ∀ c, Bound_d(ω,F,j,a,c) → c∉b⟫

theorem least_bound_exists (Z : M.Models ZF) {ω B F j a : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hFB : M.MemberSubset F B)
    (hj : M.IsSetInjectionFromTo I j F ω) (ha : M.mem a ω) :
    ∃ b, LeastBound_d I ω F j a b ∧ ∀ c, LeastBound_d I ω F j a c → c=b := by
  obtain ⟨b,hb⟩ := bound_exists I Z hw hB hFB hj ha
  obtainₛ D,hD := ⟪c∈ω | Bound_d(ω,F,j,a,c)⟫ using I
  have o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨l,hl,hmin⟩ := o.least_eq_l Z.1 (fun i hi => ((hD i).mp hi).1)
    ⟨b,(hD b).mpr ⟨hb.2.1,hb⟩⟩
  obtain ⟨hlw,hlb⟩ := (hD l).mp hl
  have least c (hc : Bound_d I ω F j a c) : ¬ M.mem c l := by
    intro hcl
    rcases hmin c ((hD c).mpr ⟨hc.2.1,hc⟩) with eq|hlc
    · exact o.wellOrder.linear.irrefl l hlw (eq ▸ hcl)
    · exact o.wellOrder.linear.irrefl l hlw (o.wellOrder.linear.trans l hlw c hc.2.1 l hlw hlc hcl)
  refine ⟨l,⟨hlb,least⟩,?_⟩
  intro c hc
  rcases o.compare_eq_l Z.1 hc.1.2.1 hlw with eq|h|h
  · exact eq
  · exact False.elim (least c hc.1 h)
  · exact False.elim (hc.2 l hlb h)

theorem seq_increasing (Z : M.Models ZF) {ω g : M.Domain}
    (hw : M.IsOmega ω) (hg : M.IsSetFunctionFromTo I g ω ω)
    (hs : ∀ i j u v, M.SuccessorOf j i → M.PairMember I i u g → M.PairMember I j v g → M.mem u v) :
    Increasing_d I g := by
  obtainₛ D,hD := ⟪j∈ω | ∃ i∈j, ∃ u v, Formula.satisfies_orderedPairMem_iff(i,u,g) ∧
    Formula.satisfies_orderedPairMem_iff(j,v,g) ∧ u∉v⟫ using I
  have o := hw.isOrdinal (ZF.modelsKP Z)
  intro i j u v hij hiu hjv
  apply Classical.byContradiction
  intro hnot
  obtain ⟨k,hk,hmin⟩ := o.least_eq_l Z.1 (fun i hi => ((hD i).mp hi).1)
    ⟨j,(hD j).mpr ⟨hg.input_mem_of_pairMember hjv,i,hij,u,v,hiu,hjv,hnot⟩⟩
  obtain ⟨hkw,l,hlk,a,b,hla,hkb,hab⟩ := (hD k).mp hk
  obtain ⟨t,ht, hkt⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hkw ⟨l,hlk⟩
  obtain ⟨c,hc,htc⟩ := hg.2.2 t ht
  have hcb := hs t k c b hkt htc hkb
  rcases (hkt l).mp hlk with hlt|same
  · have hac : M.mem a c := by
      apply Classical.byContradiction
      intro hn
      have htD := (hD t).mpr ⟨ht,l,hlt,a,c,hla,htc,hn⟩
      rcases hmin t htD with eq|hkt'
      · exact o.wellOrder.linear.irrefl k hkw (eq ▸ hkt.predecessor_mem)
      · exact o.wellOrder.linear.irrefl k hkw (o.wellOrder.linear.trans k hkw t ht k hkw hkt' hkt.predecessor_mem)
    exact hab (o.wellOrder.linear.trans a (hg.output_mem_of_pairMember hla) c hc b
      (hg.output_mem_of_pairMember hkb) hac hcb)
  · have eq := Z.1.eq_of_same_members l t same
    subst l
    exact hab ((hg.1.2 t a c hla htc).symm ▸ hcb)

/-- The one internal omega-iteration makes the diagonal bound, with
a single function on omega and no countable sequence of arbitrary choices. -/
theorem diagonal_exists (Z : M.Models ZF) {ω B F j : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hFB : M.MemberSubset F B)
    (hj : M.IsSetInjectionFromTo I j F ω) :
    ∃ g, M.IsSetFunctionFromTo I g ω ω ∧ Increasing_d I g ∧
      ∀ n n' a b, M.SuccessorOf n' n → M.PairMember I n a g → M.PairMember I n' b g →
        Bound_d I ω F j a b := by
  obtainₛ H,hH,hread := ⟪a∈ω ↦ b∈ω | LeastBound_d(ω,F,j,a,b)⟫ using I
  case total =>
    intro a ha
    obtain ⟨b,hb,_⟩ := least_bound_exists I Z hw hB hFB hj ha
    exact ⟨b,hb⟩
  case unique =>
    intro a ha b c hb hc
    obtain ⟨d,_,hu⟩ := least_bound_exists I Z hw hB hFB hj ha
    exact (hu b hb).trans (hu c hc).symm
  case bound => exact fun _ _ _ h => h.1.2.1
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨g,hg,_,hr⟩ := ZFC.iterate_l I Z hw hH hz
  have bounds n n' a b (hs : M.SuccessorOf n' n) (hna : M.PairMember I n a g)
      (hnb : M.PairMember I n' b g) : Bound_d I ω F j a b :=
    ((hread a b).mp (hr n n' a b hs hna hnb)).2.1
  exact ⟨g,hg,seq_increasing I Z hw hg (fun i j a b hs hi hj => (bounds i j a b hs hi hj).1),bounds⟩


theorem nat_le_of_inc (Z : M.Models ZF) {ω g n a : M.Domain}
    (hw : M.IsOmega ω) (hg : M.IsSetFunctionFromTo I g ω ω) (hinc : Increasing_d I g)
    (hna : M.PairMember I n a g) : n=a ∨ M.mem n a := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  rcases o.compare_eq_l Z.1 (hg.input_mem_of_pairMember hna) (hg.output_mem_of_pairMember hna) with e|h|h
  · exact Or.inl e
  · exact Or.inr h
  · exact False.elim (ord_inc_value I Z o o hg hinc n a hna h)

theorem le_trans_ordinal (_Z : M.Models ZF) {κ a b c : M.Domain} (ho : M.IsOrdinal κ)
    (ha : M.mem a κ) (hb : M.mem b κ) (hc : M.mem c κ)
    (h : a=b ∨ M.mem a b) (h' : b=c ∨ M.mem b c) : a=c ∨ M.mem a c := by
  rcases h with e|h
  · subst b; exact h'
  rcases h' with e|h'
  · subst c; exact Or.inr h
  · exact Or.inr (ho.wellOrder.linear.trans a ha b hb c hc h h')

theorem parity_after (Z : M.Models ZF) {ω i l : M.Domain}
    (hw : M.IsOmega ω) (hi : M.mem i ω) (hl : M.mem l ω) (even : Bool) :
    ∃ n, M.mem n ω ∧ (i=n ∨ M.mem i n) ∧ (l=n ∨ M.mem l n) ∧
      Gm_turn_d I even ω n := by
  classical
  have o := hw.isOrdinal (ZF.modelsKP Z)
  have hmax : ∃ m, M.mem m ω ∧ (i=m ∨ M.mem i m) ∧ (l=m ∨ M.mem l m) := by
    rcases o.compare_eq_l Z.1 hi hl with eq|h|h
    · exact ⟨l,hl,Or.inl eq,Or.inl rfl⟩
    · exact ⟨l,hl,Or.inr h,Or.inl rfl⟩
    · exact ⟨i,hi,Or.inl rfl,Or.inr h⟩
  obtain ⟨m,hm,him,hlm⟩ := hmax
  by_cases h : Gm_turn_d I even ω m
  · exact ⟨m,hm,him,hlm,h⟩
  · obtain ⟨n,hn,hnw⟩ := hw.1.2 m hm
    have hmn := hn.predecessor_mem
    have hin := le_trans_ordinal Z o hi hm hnw him (Or.inr hmn)
    have hln := le_trans_ordinal Z o hl hm hnw hlm (Or.inr hmn)
    have hturn : Gm_turn_d I even ω n := by
      cases even
      · change ¬ Gm_even_d I ω m → False at h
        exact (gm_turn_successor_l I Z false hw hm hn).mpr (Classical.byContradiction h)
      · change ¬ Gm_even_d I ω m at h
        exact (gm_turn_successor_l I Z true hw hm hn).mpr h
    exact ⟨n,hnw,hin,hln,hturn⟩

set_predicate EvenCover_d / evencover_m (ω q y) in M using I :=
  ⟪∃ n∈ω, Gm_even_d(ω,n) ∧ ∃ n', Formula.satisfies_isSuccessor_iff(n',n) ∧
    ∃ r s, Formula.satisfies_orderedPairMem_iff(n,r,q) ∧
    Formula.satisfies_orderedPairMem_iff(n',s,q) ∧ y∉r ∧ y∈s⟫

theorem odd_not_cover (Z : M.Models ZF) {ω κ q n n' r s y : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hq : M.IsSetFunctionFromTo I q ω κ)
    (hinc : Increasing_d I q) (hodd : ¬ Gm_even_d I ω n) (hsucc : M.SuccessorOf n' n)
    (hr : M.PairMember I n r q) (hs : M.PairMember I n' s q)
    (hyr : ¬ M.mem y r) (hys : M.mem y s) : ¬ EvenCover_d I ω q y := by
  rintro ⟨m,hm,he,m',hms,u,v,hmu,hmv,hyu,hyv⟩
  have o := hw.isOrdinal (ZF.modelsKP Z)
  have hn := hq.input_mem_of_pairMember hr
  have hn'w := hq.input_mem_of_pairMember hs
  have hm'w := hq.input_mem_of_pairMember hmv
  rcases o.compare_eq_l Z.1 hm hn with eq|hmn|hnm
  · subst m; exact hodd he
  · rcases o.compare_eq_l Z.1 hm'w hn with eq|hm'n|hnm'
    · subst m'
      have e := hq.1.2 n v r hmv hr
      exact hyr (e ▸ hyv)
    · have hvr := hinc m' n v r hm'n hmv hr
      exact hyr ((hκ.mem (hq.output_mem_of_pairMember hr)).transitive v hvr y hyv)
    · rcases (hms n).mp hnm' with hnm|same
      · exact o.wellOrder.linear.irrefl m hm (o.wellOrder.linear.trans m hm n hn m hm hmn hnm)
      · exact o.wellOrder.linear.irrefl m hm ((Z.1.eq_of_same_members n m same) ▸ hmn)
  · rcases o.compare_eq_l Z.1 hn'w hm with eq|hn'm|hmn'
    · subst n'
      have e := hq.1.2 m s u hs hmu
      exact hyu (e ▸ hys)
    · have hsu := hinc n' m s u hn'm hs hmu
      exact hyu ((hκ.mem (hq.output_mem_of_pairMember hmu)).transitive s hsu y hys)
    · rcases (hsucc m).mp hmn' with hmn|same
      · exact o.wellOrder.linear.irrefl n hn (o.wellOrder.linear.trans n hn m hm n hn hnm hmn)
      · exact o.wellOrder.linear.irrefl n hn ((Z.1.eq_of_same_members m n same) ▸ hnm)

theorem inverse_increasing (Z : M.Models ZF) {κ X θ f c : M.Domain}
    (hκ : M.IsOrdinal κ) (hX : M.MemberSubset X κ) (hθ : M.IsOrdinal θ)
    (hf : M.IsSetBijectionFromTo I f θ X) (hinc : Increasing_d I f)
    (hc : M.IsSetBijectionFromTo I c X θ)
    (hr : ∀ u i, M.PairMember I u i c ↔ M.PairMember I i u f) :
    Increasing_d I c := by
  intro u v i j huv hui hvj
  rcases hθ.compare_eq_l Z.1 (hc.1.1.output_mem_of_pairMember hui)
      (hc.1.1.output_mem_of_pairMember hvj) with eq|hij|hji
  · subst j
    have e := hf.1.1.1.2 i u v ((hr u i).mp hui) ((hr v i).mp hvj)
    exact False.elim (hκ.wellOrder.linear.irrefl v (hX v (hc.1.1.input_mem_of_pairMember hvj)) (e ▸ huv))
  · exact hij
  · have hvu := hinc j i v u hji ((hr v j).mp hvj) ((hr u i).mp hui)
    have huκ := hX u (hc.1.1.input_mem_of_pairMember hui)
    have hvκ := hX v (hc.1.1.input_mem_of_pairMember hvj)
    exact False.elim (hκ.wellOrder.linear.irrefl u huκ (hκ.wellOrder.linear.trans u huκ v hvκ u huκ huv hvu))

theorem interval_emb_growth (Z : M.Models ZF) {ω κ ρ F j g x f i n n' a b r s : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hρ : M.IsCofinalOrdinalSequence I ρ ω κ)
    (hg : M.IsSetFunctionFromTo I g ω ω) (hinc : Increasing_d I g)
    (hF : M.mem f F) (hfi : M.PairMember I f i j) (hi : M.mem i ω)
    (hfn : GrowthFn_d I ω ρ x f) (hn : M.mem n ω) (hin : i=n ∨ M.mem i n)
    (hna : M.PairMember I n a g) (hnb : M.PairMember I n' b g)
    (hbound : Bound_d I ω F j a b) (har : M.PairMember I a r ρ)
    (hbs : M.PairMember I b s ρ) :
    ∃ d, M.IsSetFunctionFromTo I d r x ∧ Increasing_d I d ∧
      ∀ k y, M.PairMember I k y d → ¬ M.mem y r ∧ M.mem y s := by
  have o := hw.isOrdinal (ZF.modelsKP Z)
  have ha := hg.output_mem_of_pairMember hna
  have hia := le_trans_ordinal Z o hi hn ha hin (nat_le_of_inc I Z hw hg hinc hna)
  obtain ⟨m,hm,ham⟩ := hfn.1.2.2 a ha
  have hmb := hbound.2.2 f hF i hfi (hia.elim Or.inr Or.inl) m ham
  obtain ⟨_,_,r',s',har',hms,d,hd,hdi,hdb⟩ := (hfn.2 a ha m ham).1
  have hrf := cofinal_function I hρ
  have eq := hrf.1.2 a r r' har har'
  subst r'
  have hs's := hρ.2.1.2 m hm b (hg.output_mem_of_pairMember hnb) hmb s' s hms hbs
  exact ⟨d,hd,hdi,fun k y hky => ⟨(hdb k y hky).1,
    (hκ.mem (hrf.output_mem_of_pairMember hbs)).transitive s' hs's y (hdb k y hky).2⟩⟩

/-- Complete ZF combinatorial conclusion from the no-injection property
of reals. Both intersections have cardinality κ, even if smaller initial
ordinals are not cofinal in κ. -/
theorem splitter_of_no_injection (Z : M.Models ZF) {ω κ ρ R α B lam : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsCardinal I κ) (hρ : M.IsCofinalOrdinalSequence I ρ ω κ)
    (hB : Baire_d I ω B) (hlam : M.IsHartogsNumber I lam ω)
    (hno : ¬ M.CardinalLessOrEqual I lam B)
    (hα : M.IsOrdinal α) (hR : M.CardinalLessOrEqual I R α)
    (hsmall : ∀ x, M.mem x R → M.MemberSubset x κ ∧ M.Equinumerous I x κ) :
    ∃ Y, M.MemberSubset Y κ ∧ ∀ x, M.mem x R →
      ∃ U V, (∀ y, M.mem y U ↔ M.mem y x ∧ M.mem y Y) ∧
        (∀ y, M.mem y V ↔ M.mem y x ∧ ¬ M.mem y Y) ∧
        M.Equinumerous I U κ ∧ M.Equinumerous I V κ := by
  have sub := hw.subset_limitOrdinal (ZF.modelsKP Z) hρ.1
  have hwκ : ω=κ ∨ M.mem ω κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) hκ.1 with e|h|h
    · exact Or.inl e
    · exact Or.inr h
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) κ (sub κ h))
  obtain ⟨F,hFB,hFω,hgrow⟩ := growth_family I Z hw hκ hwκ hρ hB hlam hno hα hR hsmall
  obtain ⟨j,hj⟩ := hFω
  obtain ⟨g,hg,hgi,hbound⟩ := diagonal_exists I Z hw hB hFB hj
  have hrf := cofinal_function I hρ
  obtainₛ q,hq,hqr := ⟪ρ ∘ g⟫ via hg, hrf
  have hqi : Increasing_d I q := by
    intro n m r s hnm hnr hms
    obtain ⟨a,hna,har⟩ := ((hqr n r).mp hnr).2
    obtain ⟨b,hmb,hbs⟩ := ((hqr m s).mp hms).2
    exact hρ.2.1.2 a (hg.output_mem_of_pairMember hna) b (hg.output_mem_of_pairMember hmb)
      (hgi n m a b hnm hna hmb) r s har hbs
  obtainₛ Y,hY := ⟪y∈κ | EvenCover_d(ω,q,y)⟫ using I
  refine ⟨Y,fun y hy => ((hY y).mp hy).1,?_⟩
  intro x hx
  obtain ⟨hxκ,hxκe⟩ := hsmall x hx
  obtain ⟨f,hf,hfn⟩ := hgrow x hx
  obtain ⟨i,hi,hfi⟩ := hj.1.2.2 f hf
  obtainₛ U,hU := ⟪y∈x | y∈Y⟫
  obtainₛ V,hV := ⟪y∈x | y∉Y⟫
  have prove (W : M.Domain) (even : Bool)
      (hW : ∀ y, M.mem y W ↔ M.mem y x ∧ (if even then M.mem y Y else ¬ M.mem y Y)) :
      M.Equinumerous I W κ := by
    have hWκ : M.MemberSubset W κ := fun y hy => hxκ y ((hW y).mp hy).1
    obtain ⟨θ,e,hθ,he,hei⟩ := ordinal_subset_enum I Z hκ.1 hWκ
    have hθle := ord_inc_dom_le I Z hθ hκ.1 (ordinal_enum_fun_to_bound I hWκ he.1.1) hei
    have notlt : ¬ M.mem θ κ := by
      intro hθκ
      obtain ⟨l,t,hl,hlt,hθt⟩ := cofinal_read I hρ hθκ
      obtain ⟨n,hn,hin,hln,hturn⟩ := parity_after I Z hw hi hl even
      obtain ⟨n',hsucc,hn'⟩ := hw.1.2 n hn
      obtain ⟨a,ha,hna⟩ := hg.2.2 n hn
      obtain ⟨b,hb,hn'b⟩ := hg.2.2 n' hn'
      obtain ⟨r,hr,har⟩ := hrf.2.2 a ha
      obtain ⟨s,hs,hbs⟩ := hrf.2.2 b hb
      have hnr := (hqr n r).mpr ⟨hn,a,hna,har⟩
      have hn's := (hqr n' s).mpr ⟨hn',b,hn'b,hbs⟩
      have hla := le_trans_ordinal Z (hw.isOrdinal (ZF.modelsKP Z)) hl hn ha hln
        (nat_le_of_inc I Z hw hg hgi hna)
      have hθr : M.mem θ r := by
        rcases hla with eq|hla
        · subst a
          exact (hrf.1.2 l t r hlt har) ▸ hθt
        · exact (hκ.1.mem hr).transitive t (hρ.2.1.2 l hl a ha hla t r hlt har) θ hθt
      obtain ⟨d,hd,hdi,hdb⟩ := interval_emb_growth I Z hw hκ.1 hρ hg hgi hf hfi hi hfn hn hin
        hna hn'b (hbound n n' a b hsucc hna hn'b) har hbs
      have dW : M.IsSetFunctionFromTo I d r W := ⟨hd.1,hd.2.1,fun k hk => by
        obtain ⟨y,hy,hky⟩ := hd.2.2 k hk
        obtain ⟨hyr,hys⟩ := hdb k y hky
        have hWy : if even then M.mem y Y else ¬ M.mem y Y := by
          cases even
          · exact fun h => odd_not_cover I Z hw hκ.1 hq hqi hturn hsucc hnr hn's hyr hys
              ((hY y).mp h).2
          · exact (hY y).mpr ⟨hxκ y hy,n,hn,hturn,n',hsucc,r,s,hnr,hn's,hyr,hys⟩
        exact ⟨y,(hW y).mpr ⟨hy,hWy⟩,hky⟩⟩
      obtain ⟨c,hc,hcr⟩ := ZF.exists_inverseBijectionWithPairs Z I he
      have ci := inverse_increasing I Z hκ.1 hWκ hθ he hei hc (fun u i => hcr u i)
      obtainₛ z,hz,hzr := ⟪c ∘ d⟫ via dW, hc.1.1
      have zi : Increasing_d I z := by
        intro k l u v hkl hku hlv
        obtain ⟨p,hkp,hpu⟩ := ((hzr k u).mp hku).2
        obtain ⟨q,hlq,hqv⟩ := ((hzr l v).mp hlv).2
        exact ci p q u v (hdi k l p q hkl hkp hlq) hpu hqv
      rcases ord_inc_dom_le I Z (hκ.1.mem hr) hθ hz zi with eq|hrθ
      · exact hκ.1.wellOrder.linear.irrefl r hr (eq.symm ▸ hθr)
      · exact hκ.1.wellOrder.linear.irrefl r hr (hκ.1.wellOrder.linear.trans r hr θ hθκ r hr hrθ hθr)
    rcases hθle with eq|h
    · subst θ
      exact (show M.Equinumerous I κ W from ⟨e,he⟩).symm Z I
    · exact False.elim (notlt h)
  exact ⟨U,V,hU,hV,prove U true hU,prove V false hV⟩


/-! Genuine internal AD foundations used by the original Fact 1. -/

set_predicate TurnStep_d / turnstep_m (ω σ τ H v) in M using I :=
  ⟪∃ n∈ω, Formula.satisfies_isDomain_iff(n,H) ∧
    ((Gm_even_d(ω,n) ∧ Formula.satisfies_orderedPairMem_iff(H,v,σ)) ∨
      (¬ Gm_even_d(ω,n) ∧ Formula.satisfies_orderedPairMem_iff(H,v,τ)))⟫

theorem play_two_strategies (Z : M.Models ZF) {ω B T σ τ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hσ : M.IsSetFunctionFromTo I σ T ω) (hτ : M.IsSetFunctionFromTo I τ T ω) :
    ∃ x, M.mem x B ∧ Gm_follows_d I true ω σ x ∧ Gm_follows_d I false ω τ x := by
  let φ : BinarySchema 3 := {code := closedₛ (turnstep_m (𝒞:=𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push σ).push τ
  have sat H v : φ.denote ρ H v ↔ TurnStep_d I ω σ τ H v := readₛ turnstep_sat_l I Z.1 ..
  have total {H} (hH : M.IsSequenceInBelow I H ω ω) :
      ∃ v, M.mem v ω ∧ TurnStep_d I ω σ τ H v ∧
        ∀ w, TurnStep_d I ω σ τ H w → w=v := by
    classical
    obtain ⟨_,n,hn,_,hH⟩ := hH
    have hHT := (hT H).mpr ⟨n,hn,hH⟩
    by_cases he : Gm_even_d I ω n
    · obtain ⟨v,hv,hHv⟩ := hσ.2.2 H hHT
      refine ⟨v,hv,⟨n,hn,hH.2.1,Or.inl ⟨he,hHv⟩⟩,?_⟩
      rintro w ⟨m,hm,hdom,h⟩
      have eq := hdom.eq Z.1 hH.2.1
      subst m
      rcases h with ⟨_,hHw⟩|⟨hne,_⟩
      · exact hσ.1.2 H w v hHw hHv
      · exact False.elim (hne he)
    · obtain ⟨v,hv,hHv⟩ := hτ.2.2 H hHT
      refine ⟨v,hv,⟨n,hn,hH.2.1,Or.inr ⟨he,hHv⟩⟩,?_⟩
      rintro w ⟨m,hm,hdom,h⟩
      have eq := hdom.eq Z.1 hH.2.1
      subst m
      rcases h with ⟨he',_⟩|⟨_,hHw⟩
      · exact False.elim (he he')
      · exact hτ.1.2 H w v hHw hHv
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) ω ω := by
    intro H hH
    obtain ⟨v,_,hv,hu⟩ := total hH
    exact ⟨v,(sat H v).mpr hv,fun w hw => hu w ((sat H w).mp hw)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) ω ω := by
    intro H v hH hstep
    obtain ⟨u,hu,_,huniq⟩ := total hH
    exact (huniq v ((sat H v).mp hstep)).symm ▸ hu
  have o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨x,hx⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ o o (Or.inl rfl) op maps
  have hxf := hx.1.2
  have read (n v H : M.Domain) (hn : M.mem n ω) (hnv : M.PairMember I n v x)
      (hH : M.IsRestrictionOf I H x n) : TurnStep_d I ω σ τ H v := by
    obtain ⟨K,hK,hstep⟩ := hx.2 n hn v hnv
    have eq := hK.eq Z.1 hH
    exact eq ▸ (sat K v).mp hstep
  refine ⟨x,(hB.2 x).mpr hxf,?_,?_⟩
  · intro n hn he H hH v hnv
    obtain ⟨j,hj,hdom,h⟩ := read n v H hn hnv hH
    have eq := hdom.eq Z.1 (hH.isSetFunctionFromTo hxf (o.transitive n hn)).2.1
    subst j
    rcases h with ⟨_,hHv⟩|⟨hne,_⟩
    · exact hHv
    · exact False.elim (hne he)
  · intro n hn hne H hH v hnv
    obtain ⟨j,hj,hdom,h⟩ := read n v H hn hnv hH
    have eq := hdom.eq Z.1 (hH.isSetFunctionFromTo hxf (o.transitive n hn)).2.1
    subst j
    rcases h with ⟨he,_⟩|⟨_,hHv⟩
    · exact False.elim (hne he)
    · exact hHv

set_predicate DiffAt_d / diffat_m (x y i) in M using I,hE :=
  ⟪∃ u v, Formula.satisfies_orderedPairMem_iff(i,u,x) ∧ Formula.satisfies_orderedPairMem_iff(i,v,y) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(u,v)⟫

theorem plays_unique (Z : M.Models ZF) {ω B σ τ x y : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hx : M.mem x B) (hy : M.mem y B)
    (hσ : M.IsSetFunction I σ) (hτ : M.IsSetFunction I τ)
    (hxe : Gm_follows_d I true ω σ x) (hxo : Gm_follows_d I false ω τ x)
    (hye : Gm_follows_d I true ω σ y) (hyo : Gm_follows_d I false ω τ y) :
    x=y := by
  classical
  have hxf := (hB.2 x).mp hx
  have hyf := (hB.2 y).mp hy
  obtainₛ D,hD := ⟪i∈ω | DiffAt_d(x,y,i)⟫ using I
  have no : ∀ i, ¬ M.mem i D := by
    intro i hi
    have o := hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨n,hn,hmin⟩ := o.least_eq_l Z.1 (fun n hn => ((hD n).mp hn).1) ⟨i,hi⟩
    obtain ⟨hnw,u,v,hnu,hnv,hne⟩ := (hD n).mp hn
    have sub : M.MemberSubset n ω := o.transitive n hnw
    obtain ⟨U,hU⟩ := ZF.exists_restriction Z I x n
    obtain ⟨V,hV⟩ := ZF.exists_restriction Z I y n
    have hUf := hU.isSetFunctionFromTo hxf sub
    have hVf := hV.isSetFunctionFromTo hyf sub
    have eq : U=V := by
      apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hUf.1.1 hVf.1.1
      intro j a
      have agree j a b (hj : M.mem j n) (ha : M.PairMember I j a x) (hb : M.PairMember I j b y) : a=b := by
        apply Classical.byContradiction
        intro hne
        have hjw := sub j hj
        rcases hmin j ((hD j).mpr ⟨hjw,a,b,ha,hb,hne⟩) with e|h
        · exact o.wellOrder.linear.irrefl n hnw (e ▸ hj)
        · exact o.wellOrder.linear.irrefl n hnw (o.wellOrder.linear.trans n hnw j hjw n hnw h hj)
      refine ⟨?_,?_⟩
      · intro h
        obtain ⟨hj,hja⟩ := (hU.2 j a).mp h
        obtain ⟨b,hb,hjb⟩ := hyf.2.2 j (sub j hj)
        have e := agree j a b hj hja hjb
        subst b
        exact (hV.2 j a).mpr ⟨hj,hjb⟩
      · intro h
        obtain ⟨hj,hja⟩ := (hV.2 j a).mp h
        obtain ⟨b,hb,hjb⟩ := hxf.2.2 j (sub j hj)
        have e := agree j b a hj hjb hja
        subst b
        exact (hU.2 j a).mpr ⟨hj,hjb⟩
    subst V
    by_cases he : Gm_even_d I ω n
    · exact hne (hσ.2 U u v (hxe n hnw he U hU u hnu) (hye n hnw he U hV v hnv))
    · exact hne (hτ.2 U u v (hxo n hnw he U hU u hnu) (hyo n hnw he U hV v hnv))
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hxf.1.1 hyf.1.1
  intro i u
  constructor
  · intro hiu
    have hi := hxf.input_mem_of_pairMember hiu
    obtain ⟨v,hv,hiv⟩ := hyf.2.2 i hi
    have eq : u=v := Classical.byContradiction (fun hn => no i ((hD i).mpr ⟨hi,u,v,hiu,hiv,hn⟩))
    exact eq.symm ▸ hiv
  · intro hiu
    have hi := hyf.input_mem_of_pairMember hiu
    obtain ⟨v,hv,hiv⟩ := hxf.2.2 i hi
    have eq : v=u := Classical.byContradiction (fun hn => no i ((hD i).mpr ⟨hi,v,u,hiv,hiu,hn⟩))
    exact eq ▸ hiv


variable (p : Bool) in
set_predicate TurnAt_d / turnat_m (ω d i) in M using I :=
  ⟪∀ v, Formula.satisfies_orderedPairMem_iff(i,v,d) → gm_turn_sat_l[p] (ω,v)⟫

theorem parity_injection (Z : M.Models ZF) {ω : M.Domain}
    (hw : M.IsOmega ω) (even : Bool) :
    ∃ d, M.IsSetInjectionFromTo I d ω ω ∧
      ∀ i v, M.PairMember I i v d → Gm_turn_d I even ω v := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho,how⟩ := hw.1.2 z hzw
  let a := if even then z else o
  have ha : M.mem a ω := by cases even <;> assumption
  have heven : Gm_turn_d I even ω a := by
    have ez := gm_even_zero_l I Z hw hz
    cases even
    · exact (gm_turn_successor_l I Z false hw hzw ho).mpr ez
    · exact ez
  obtainₛ F,hF,hread := ⟪n∈ω ↦ m∈ω | ∃ k, Formula.satisfies_isSuccessor_iff(k,n) ∧
    Formula.satisfies_isSuccessor_iff(m,k)⟫ using I
  case total =>
    intro n hn
    obtain ⟨k,hk,hkw⟩ := hw.1.2 n hn
    obtain ⟨m,hm,hmw⟩ := hw.1.2 k hkw
    exact ⟨m,k,hk,hm⟩
  case unique =>
    rintro n _ m m' ⟨k,hk,hm⟩ ⟨l,hl,hm'⟩
    have e := hk.eq Z.1 hl
    subst l
    exact hm.eq Z.1 hm'
  case bound =>
    rintro n m hn ⟨k,hk,hm⟩
    obtain ⟨l,hl,hlw⟩ := hw.1.2 n hn
    have e := hk.eq Z.1 hl
    subst l
    obtain ⟨m',hm',hmw⟩ := hw.1.2 k hlw
    exact (hm.eq Z.1 hm').symm ▸ hmw
  obtain ⟨d,hd,hzero,hstep⟩ := ZFC.iterate_l I Z hw hF ha
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have hdi : Increasing_d I d := seq_increasing I Z hw hd (fun i j u v hji hiu hjv => by
    obtain ⟨k,hk,hv⟩ := ((hread u v).mp (hstep i j u v hji hiu hjv)).2
    exact (hv u).mpr (Or.inl hk.predecessor_mem))
  have hturn : ∀ i, M.mem i ω → TurnAt_d I even ω d i := by
    apply hw.induction
    · obtainₛ D,hD := ⟪i∈ω | TurnAt_d[even] (ω,d,i)⟫ using I
      exact ⟨D,hD⟩
    · intro n hn v hnv
      have e := Z.1.eq_of_same_members n z (fun x => iff_of_false (hn x) (hz x))
      subst n
      have e := hd.1.2 z v a hnv (hzero z hz)
      exact e.symm ▸ heven
    · intro i hi ih j hji v hjv
      obtain ⟨u,hu,hiu⟩ := hd.2.2 i hi
      obtain ⟨k,hk,hv⟩ := ((hread u v).mp (hstep i j u v hji hiu hjv)).2
      have hkw : M.mem k ω := by
        obtain ⟨l,hl,hlw⟩ := hw.1.2 u hu
        exact (hk.eq Z.1 hl).symm ▸ hlw
      have h := (gm_turn_successor_l I Z (!even) hw hu hk).mpr (by
        cases even <;> exact ih u hiu)
      exact (gm_turn_successor_l I Z even hw hkw hv).mpr h
  refine ⟨d,⟨hd,?_⟩,fun i v hiv => hturn i (hd.input_mem_of_pairMember hiv) v hiv⟩
  intro i j v hiv hjv
  rcases oω.compare_eq_l Z.1 (hd.input_mem_of_pairMember hiv) (hd.input_mem_of_pairMember hjv) with e|h|h
  · exact e
  · exact False.elim (oω.wellOrder.linear.irrefl v (hd.output_mem_of_pairMember hiv) (hdi i j v v h hiv hjv))
  · exact False.elim (oω.wellOrder.linear.irrefl v (hd.output_mem_of_pairMember hiv) (hdi j i v v h hjv hiv))

set_predicate ReadMove_d / readmove_m (d r z n v) in M using I,hE :=
  ⟪(∃ k, Formula.satisfies_orderedPairMem_iff(k,n,d) ∧ Formula.satisfies_orderedPairMem_iff(k,v,r)) ∨
    ((∀ k, ¬ Formula.satisfies_orderedPairMem_iff(k,n,d)) ∧ Formula.satisfies_extensionalEq_iff_eq(v,z))⟫

set_predicate ReadStrategy_d / readstrategy_m (ω T d r z τ) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(τ,T,ω) ∧
    ∀ H∈T, ∀ n, Formula.satisfies_isDomain_iff(n,H) → ∀ v,
      Formula.satisfies_orderedPairMem_iff(H,v,τ) → ReadMove_d(d,r,z,n,v)⟫

theorem read_strategy_exists (Z : M.Models ZF) {ω T d r z : M.Domain}
    (hz : M.mem z ω) (hT : Fseq_space_d I ω ω T)
    (hd : M.IsSetInjectionFromTo I d ω ω) (hr : M.IsSetFunctionFromTo I r ω ω) :
    ∃ τ, ReadStrategy_d I ω T d r z τ ∧ ∀ τ', ReadStrategy_d I ω T d r z τ' → τ'=τ := by
  classical
  have total n : ∃ v, M.mem v ω ∧ ReadMove_d I d r z n v := by
    by_cases h : ∃ k, M.PairMember I k n d
    · obtain ⟨k,hk⟩ := h
      obtain ⟨v,hv,hkv⟩ := hr.2.2 k (hd.1.input_mem_of_pairMember hk)
      exact ⟨v,hv,Or.inl ⟨k,hk,hkv⟩⟩
    · exact ⟨z,hz,Or.inr ⟨fun k hk => h ⟨k,hk⟩,rfl⟩⟩
  have unique n v w (hv : ReadMove_d I d r z n v) (hw : ReadMove_d I d r z n w) : v=w := by
    rcases hv with ⟨k,hk,hkv⟩|⟨hn,ev⟩
    · rcases hw with ⟨l,hl,hlw⟩|⟨hn,_⟩
      · have eq := hd.2 k l n hk hl
        subst l
        exact hr.1.2 k v w hkv hlw
      · exact False.elim (hn k hk)
    · rcases hw with ⟨l,hl,_⟩|⟨_,ew⟩
      · exact False.elim (hn l hl)
      · exact ev.trans ew.symm
  obtainₛ τ,hτ,hread := ⟪H∈T ↦ v∈ω | ∃ n, Formula.satisfies_isDomain_iff(n,H) ∧ ReadMove_d(d,r,z,n,v)⟫ using I
  case total =>
    intro H hH
    obtain ⟨n,hn,hHf⟩ := (hT H).mp hH
    obtain ⟨v,hv,h⟩ := total n
    exact ⟨v,n,hHf.2.1,h⟩
  case unique =>
    rintro H _ v w ⟨n,hn,hv⟩ ⟨m,hm,hw⟩
    have eq := hn.eq Z.1 hm
    subst m
    exact unique n v w hv hw
  case bound =>
    rintro H v hH ⟨n,hn,h⟩
    obtain ⟨w,hw,hw'⟩ := total n
    exact (unique n v w h hw').symm ▸ hw
  have hh : ReadStrategy_d I ω T d r z τ := ⟨hτ,fun H _ n hn v hHv => by
    obtain ⟨m,hm,h⟩ := ((hread H v).mp hHv).2
    exact (hm.eq Z.1 hn) ▸ h⟩
  refine ⟨τ,hh,?_⟩
  intro σ hσ
  have hs : M.IsSetFunctionFromTo I σ T ω := hσ.1
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hs.1.1 hτ.1.1
  intro H v
  constructor
  · intro hHv
    have hH := hs.input_mem_of_pairMember hHv
    obtain ⟨n,hn,hHf⟩ := (hT H).mp hH
    exact (hread H v).mpr ⟨hH,n,hHf.2.1,hσ.2 H hH n hHf.2.1 v hHv⟩
  · intro hHv
    have hH := hτ.input_mem_of_pairMember hHv
    obtain ⟨n,hn,hHf⟩ := (hT H).mp hH
    obtain ⟨w,hw,hHw⟩ := hs.2.2 H hH
    have eq := unique n w v (hσ.2 H hH n hHf.2.1 w hHw) (hh.2 H hH n hHf.2.1 v hHv)
    exact eq ▸ hHw

variable (p : Bool) in
set_predicate ReadPlay_d / readplay_m (ω T d r z σ x) in M using I :=
  ⟪∃ τ, ReadStrategy_d(ω,T,d,r,z,τ) ∧ Gm_follows_d[p] (ω,σ,x) ∧ Gm_follows_d[!p] (ω,τ,x)⟫

theorem compatible_injection (Z : M.Models ZF) {ω B T σ C : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hσ : M.IsSetFunctionFromTo I σ T ω) (p : Bool)
    (hC : ∀ x, M.mem x C ↔ M.mem x B ∧ Gm_follows_d I p ω σ x) :
    M.CardinalLessOrEqual I B C := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨d,hd,hdturn⟩ := parity_injection I Z hw (!p)
  have total r (hr : M.mem r B) : ∃ x, M.mem x C ∧ ReadPlay_d I p ω T d r z σ x := by
    obtain ⟨τ,hτ,_⟩ := read_strategy_exists I Z hzw hT hd ((hB.2 r).mp hr)
    cases p
    · obtain ⟨x,hx,he,ho⟩ := play_two_strategies I Z hw hB hT hτ.1 hσ
      exact ⟨x,(hC x).mpr ⟨hx,ho⟩,τ,hτ,ho,he⟩
    · obtain ⟨x,hx,he,ho⟩ := play_two_strategies I Z hw hB hT hσ hτ.1
      exact ⟨x,(hC x).mpr ⟨hx,he⟩,τ,hτ,he,ho⟩
  have unique r (hr : M.mem r B) x y (hx : M.mem x B) (hy : M.mem y B)
      (hpx : ReadPlay_d I p ω T d r z σ x) (hpy : ReadPlay_d I p ω T d r z σ y) : x=y := by
    obtain ⟨τ,hτ,hxs,hxt⟩ := hpx
    obtain ⟨τ',hτ',hys,hyt⟩ := hpy
    obtain ⟨e,_,hu⟩ := read_strategy_exists I Z hzw hT hd ((hB.2 r).mp hr)
    have eq := (hu τ' hτ').trans (hu τ hτ).symm
    subst τ'
    cases p
    · exact plays_unique I Z hw hB hx hy hτ.1.1 hσ.1 hxt hxs hyt hys
    · exact plays_unique I Z hw hB hx hy hσ.1 hτ.1.1 hxs hxt hys hyt
  obtainₛ g,hg,hread := ⟪r∈B ↦ x∈C | x∈B ∧ ReadPlay_d[p] (ω,T,d,r,z,σ,x)⟫ using I
  case total =>
    intro r hr
    obtain ⟨x,hx,hp⟩ := total r hr
    exact ⟨x,((hC x).mp hx).1,hp⟩
  case unique =>
    rintro r hr x y ⟨hx,hpx⟩ ⟨hy,hpy⟩
    exact unique r hr x y hx hy hpx hpy
  case bound =>
    rintro r x hr ⟨hx,τ,hτ,hfollow,_⟩
    exact (hC x).mpr ⟨hx,hfollow⟩
  refine ⟨g,⟨hg,?_⟩⟩
  intro r r' x hrx hr'x
  obtain ⟨hr,hx,τ,hτ,_,hxt⟩ := (hread r x).mp hrx
  obtain ⟨hr',_,τ',hτ',_,hxt'⟩ := (hread r' x).mp hr'x
  have hxf := (hB.2 x).mp hx
  have o := hw.isOrdinal (ZF.modelsKP Z)
  have rvalue (r τ : M.Domain) (hτ : ReadStrategy_d I ω T d r z τ)
      (hxt : Gm_follows_d I (!p) ω τ x) (k n v : M.Domain)
      (hkn : M.PairMember I k n d) (hnv : M.PairMember I n v x) :
      M.PairMember I k v r := by
    have hn := hxf.input_mem_of_pairMember hnv
    obtain ⟨H,hH⟩ := ZF.exists_restriction Z I x n
    have hHf := hH.isSetFunctionFromTo hxf (o.transitive n hn)
    have hHT := (hT H).mpr ⟨n,hn,hHf⟩
    have hHv := hxt n hn (hdturn k n hkn) H hH v hnv
    rcases hτ.2 H hHT n hHf.2.1 v hHv with ⟨l,hln,hlv⟩|⟨hnone,_⟩
    · exact (hd.2 l k n hln hkn) ▸ hlv
    · exact False.elim (hnone k hkn)
  have hrf := (hB.2 r).mp hr
  have hr'f := (hB.2 r').mp hr'
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hrf.1.1 hr'f.1.1
  intro k v
  refine ⟨?_,?_⟩
  · intro hkv
    obtain ⟨n,hn,hkn⟩ := hd.1.2.2 k (hrf.input_mem_of_pairMember hkv)
    obtain ⟨w,hw,hnw⟩ := hxf.2.2 n hn
    have eq := hrf.1.2 k w v (rvalue r τ hτ hxt k n w hkn hnw) hkv
    exact eq ▸ rvalue r' τ' hτ' hxt' k n w hkn hnw
  · intro hkv
    obtain ⟨n,hn,hkn⟩ := hd.1.2.2 k (hr'f.input_mem_of_pairMember hkv)
    obtain ⟨w,hw,hnw⟩ := hxf.2.2 n hn
    have eq := hr'f.1.2 k w v (rvalue r' τ' hτ' hxt' k n w hkn hnw) hkv
    exact eq ▸ rvalue r τ hτ hxt k n w hkn hnw


set_predicate ConstantReal_d / constantreal_m (ω a r) in M using I,hE :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(r,ω,ω) ∧
    ∀ i v, Formula.satisfies_orderedPairMem_iff(i,v,r) → Formula.satisfies_extensionalEq_iff_eq(v,a)⟫

theorem omega_in_baire (Z : M.Models ZF) {ω B : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) : M.CardinalLessOrEqual I ω B := by
  have exists_unique a (ha : M.mem a ω) : ∃ r, ConstantReal_d I ω a r ∧
      ∀ s, ConstantReal_d I ω a s → s=r := by
    obtainₛ r,hr,hrr := ⟪i∈ω ↦ v∈ω | v=a⟫ using I
    have read : ConstantReal_d I ω a r := ⟨hr,fun i v h => ((hrr i v).mp h).2⟩
    refine ⟨r,read,?_⟩
    intro s hs
    have hsf : M.IsSetFunctionFromTo I s ω ω := hs.1
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hsf.1.1 hr.1.1
    intro i v
    refine ⟨fun h => (hrr i v).mpr ⟨hsf.input_mem_of_pairMember h,hs.2 i v h⟩,?_⟩
    intro h
    obtain ⟨w,hw,hiw⟩ := hsf.2.2 i (hr.input_mem_of_pairMember h)
    exact (hs.2 i w hiw).trans (read.2 i v h).symm ▸ hiw
  obtainₛ F,hF,hread := ⟪a∈ω ↦ r∈B | ConstantReal_d(ω,a,r)⟫ using I
  case unique =>
    intro a ha r s hr hs
    obtain ⟨t,_,hu⟩ := exists_unique a ha
    exact (hu r hr).trans (hu s hs).symm
  case bound => exact fun _ r _ hr => (hB.2 r).mpr hr.1
  refine ⟨F,⟨hF,?_⟩⟩
  intro a b r har hbr
  have hra := ((hread a r).mp har).2
  have hrb := ((hread b r).mp hbr).2
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨v,hv,hzv⟩ := hra.1.2.2 z hz
  exact (hra.2 z v hzv).symm.trans (hrb.2 z v hzv)

theorem ordinal_representative (Z : M.Models ZF) {B α : M.Domain}
    (hα : M.IsOrdinal α) (hB : M.CardinalLessOrEqual I B α) :
    ∃ κ b, M.IsCardinal I κ ∧ M.IsSetBijectionFromTo I b κ B := by
  obtain ⟨f,hf⟩ := hB
  obtain ⟨U,hU⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
  have hUα : M.MemberSubset U α := fun u hu => by
    obtain ⟨x,hxu⟩ := (hU u).mp hu
    exact hf.1.output_mem_of_pairMember hxu
  have hfb : M.IsSetBijectionFromTo I f B U := ⟨⟨⟨hf.1.1,hf.1.2.1,fun x hx => by
    obtain ⟨u,hu,hxu⟩ := hf.1.2.2 x hx
    exact ⟨u,(hU u).mpr ⟨x,hxu⟩,hxu⟩⟩,hf.2⟩,fun u hu => by
      obtain ⟨x,hxu⟩ := (hU u).mp hu
      exact ⟨x,hf.1.input_mem_of_pairMember hxu,hxu⟩⟩
  obtain ⟨θ,g,hθ,hg,_⟩ := ordinal_subset_enum I Z hα hUα
  obtain ⟨f',hf',_⟩ := ZF.exists_inverseBijectionWithPairs Z I hfb
  obtain ⟨k,hk⟩ := ZF.exists_compositionBijection Z I hg hf'
  obtain ⟨κ,hκ,_⟩ := ZF.ordinalCardinal_existsUnique Z I hθ
  obtain ⟨q,hq⟩ := hκ.2
  obtain ⟨b,hb⟩ := ZF.exists_compositionBijection Z I hq hk
  exact ⟨κ,b,hκ.1,hb⟩

set_predicate Decode_d / decode_m (ω T E r σ) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(σ,T,ω) ∧
    ∀ H∈T, ∀ v, (Nv_d(E,r,H,v) ↔ Formula.satisfies_orderedPairMem_iff(H,v,σ))⟫

theorem decode_exists (Z : M.Models ZF) {ω T E r : M.Domain}
    (hE : M.IsSetFunctionFromTo I E T ω) (hr : M.IsSetFunctionFromTo I r ω ω) :
    ∃ σ, Decode_d I ω T E r σ ∧ ∀ τ, Decode_d I ω T E r τ → τ=σ := by
  obtain ⟨σ,hσ,hread⟩ := ZF.exists_compositionFunction Z I hE hr
  have hσd : Decode_d I ω T E r σ := ⟨hσ,fun H hH v =>
    ⟨fun h => (hread H v).mpr ⟨hH,h⟩,fun h => ((hread H v).mp h).2⟩⟩
  refine ⟨σ,hσd,?_⟩
  intro τ hτ
  have hf : M.IsSetFunctionFromTo I τ T ω := hτ.1
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hf.1.1 hσ.1.1
  intro H v
  constructor
  · intro h
    have hh := hf.input_mem_of_pairMember h
    exact (hσd.2 H hh v).mp ((hτ.2 H hh v).mpr h)
  · intro h
    have hh := hσ.input_mem_of_pairMember h
    exact (hτ.2 H hh v).mp ((hσd.2 H hh v).mpr h)

/-- A cardinal enumerating Baire also enumerates its two disjoint
copies, represented here by a product with two chosen finite tags. -/
theorem doubled_baire_enum (Z : M.Models ZF) {ω B κ b z o : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hκ : M.IsCardinal I κ)
    (hb : M.IsSetBijectionFromTo I b κ B)
    (hz : M.mem z ω) (ho : M.mem o ω) :
    ∃ D P e, (∀ a, M.mem a D ↔ a=z ∨ a=o) ∧ M.IsCartesianProduct I P B D ∧
      M.IsSetBijectionFromTo I e κ P := by
  obtain ⟨g,hg⟩ := omega_in_baire I Z hw hB
  obtain ⟨b',hb',_⟩ := ZF.exists_inverseBijectionWithPairs Z I hb
  have hωκ := ZF.exists_compositionInjection Z I hg hb'.1
  obtainₛ D,hD := ⟪{z,o}⟫
  obtainₛ P,hP := ⟪B × D⟫ using I
  obtain ⟨h,hh⟩ := ZF.exists_inclusionInjection Z I (fun a ha => ((hD a).mp ha).elim
    (fun eq => eq.symm ▸ hz) (fun eq => eq.symm ▸ ho))
  obtain ⟨j,hj⟩ := hωκ
  have hDκ := ZF.exists_compositionInjection Z I hh hj
  have hPκ := ZF.infinite_product_l I Z hw ⟨hκ,⟨j,hj⟩⟩ ⟨b',hb'.1⟩ hDκ hP
  obtainₛ F,hF,hread := ⟪i∈κ ↦ p∈P | ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,b) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,r,z)⟫ using I
  case total =>
    intro i hi
    obtain ⟨r,hr,hir⟩ := hb.1.1.2.2 i hi
    obtain ⟨p,hp⟩ := I.total r z
    exact ⟨p,r,hir,hp⟩
  case unique =>
    rintro i _ p q ⟨r,hir,hp⟩ ⟨s,his,hq⟩
    have eq := hb.1.1.1.2 i r s hir his
    subst s
    exact I.unique hp hq
  case bound =>
    rintro i p _ ⟨r,hir,hp⟩
    exact (hP p).mpr ⟨r,hb.1.1.output_mem_of_pairMember hir,z,(hD z).mpr (Or.inl rfl),hp⟩
  have hinj : M.IsSetInjectionFromTo I F κ P := ⟨hF,fun i j p hip hjp => by
    obtain ⟨_,r,hir,hp⟩ := (hread i p).mp hip
    obtain ⟨_,s,hjs,hq⟩ := (hread j p).mp hjp
    have eq := (I.injective hp hq).1
    subst s
    exact hb.1.2 i j r hir hjs⟩
  obtain ⟨e,he⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z I ⟨F,hinj⟩ hPκ
  exact ⟨D,P,e,hD,hP,he⟩

set_predicate FreshCandidate_d / freshcandidate_m (ω B T E e z H x) in M using I,hE :=
  ⟪x∈B ∧ (∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,x,H)) ∧
    ∃ i, Formula.satisfies_isDomain_iff(i,H) ∧ ∃ c r a,
      Formula.satisfies_orderedPairMem_iff(i,c,e) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(c,r,a) ∧
      ∃ σ, Decode_d(ω,T,E,r,σ) ∧
        ((Formula.satisfies_extensionalEq_iff_eq(a,z) ∧ Gm_follows_d[true] (ω,σ,x)) ∨
          (¬ Formula.satisfies_extensionalEq_iff_eq(a,z) ∧ Gm_follows_d[false] (ω,σ,x)))⟫

set_predicate LeastCandidate_d / leastcandidate_m (ω B T E e z b H x) in M using I :=
  ⟪FreshCandidate_d(ω,B,T,E,e,z,H,x) ∧ ∃ t, Formula.satisfies_orderedPairMem_iff(t,x,b) ∧
    ∀ k∈t, ∀ y, Formula.satisfies_orderedPairMem_iff(k,y,b) → ¬ FreshCandidate_d(ω,B,T,E,e,z,H,y)⟫

theorem fresh_candidate_exists (Z : M.Models ZF) {ω B T E e z b κ D P H : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hE : M.IsSetFunctionFromTo I E T ω) (hκ : M.IsCardinal I κ)
    (hb : M.IsSetBijectionFromTo I b κ B)
    (hP : M.IsCartesianProduct I P B D) (he : M.IsSetBijectionFromTo I e κ P)
    (hH : M.IsSequenceInBelow I H κ B) :
    ∃ x, FreshCandidate_d I ω B T E e z H x := by
  classical
  obtain ⟨_,i,hi,_,hH⟩ := hH
  obtain ⟨c,hc,hic⟩ := he.1.1.2.2 i hi
  obtain ⟨r,hr,a,ha,hcode⟩ := (hP c).mp hc
  obtain ⟨σ,hσ,_⟩ := decode_exists I Z hE ((hB.2 r).mp hr)
  let p := decide (a=z)
  have compat : ∃ C, (∀ x, M.mem x C ↔ M.mem x B ∧ Gm_follows_d I p ω σ x) := by
    obtainₛ C,hC := ⟪x∈B | Gm_follows_d[p] (ω,σ,x)⟫ using I
    exact ⟨C,hC⟩
  obtain ⟨C,hC⟩ := compat
  have can := compatible_injection I Z hw hB hT hσ.1 p hC
  have fresh : ∃ x, M.mem x C ∧ ∀ j, ¬ M.PairMember I j x H := by
    apply Classical.byContradiction
    intro no
    obtain ⟨A,hA⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
    have hCA : M.MemberSubset C A := fun x hx => by
      apply Classical.byContradiction
      intro hn
      exact no ⟨x,hx,fun j hj => hn ((hA x).mpr ⟨j,hj⟩)⟩
    have hHA : M.IsSetFunctionFromTo I H i A := ⟨hH.1,hH.2.1,fun j hj => by
      obtain ⟨v,hv,hjv⟩ := hH.2.2 j hj
      exact ⟨v,(hA v).mpr ⟨j,hjv⟩,hjv⟩⟩
    have hAi := ZF.ordinal_image_bound_l I Z (hκ.1.mem hi)
      (ZF.exists_inclusionInjection Z I (fun _ h => h)) hHA
      (fun v hv => by obtain ⟨j,hjv⟩ := (hA v).mp hv; exact ⟨j,hH.input_mem_of_pairMember hjv,hjv⟩)
    obtain ⟨g,hg⟩ := can
    obtain ⟨u,hu⟩ := ZF.exists_inclusionInjection Z I hCA
    obtain ⟨v,hv⟩ := hAi
    obtain ⟨k,hk⟩ := ZF.exists_compositionInjection Z I hb.1 hg
    obtain ⟨l,hl⟩ := ZF.exists_compositionInjection Z I hk hu
    have κi := ZF.exists_compositionInjection Z I hl hv
    exact hκ.2 i hi (ZF.equinumerous_of_cardinalLessOrEqual Z I
      (ZF.exists_inclusionInjection Z I (hκ.1.transitive i hi)) κi)
  obtain ⟨x,hx,hfresh⟩ := fresh
  obtain ⟨hxB,hxf⟩ := (hC x).mp hx
  refine ⟨x,hxB,hfresh,i,hH.2.1,c,r,a,hic,hcode,σ,hσ,?_⟩
  by_cases eq : a=z
  · exact Or.inl ⟨eq,by simpa [p,eq] using hxf⟩
  · exact Or.inr ⟨eq,by simpa [p,eq] using hxf⟩

theorem least_candidate_exists (Z : M.Models ZF) {ω B T E e z b κ D P H : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hE : M.IsSetFunctionFromTo I E T ω) (hκ : M.IsCardinal I κ)
    (hb : M.IsSetBijectionFromTo I b κ B)
    (hP : M.IsCartesianProduct I P B D) (he : M.IsSetBijectionFromTo I e κ P)
    (hH : M.IsSequenceInBelow I H κ B) :
    ∃ x, M.mem x B ∧ LeastCandidate_d I ω B T E e z b H x ∧
      ∀ y, LeastCandidate_d I ω B T E e z b H y → y=x := by
  obtain ⟨x,hx⟩ := fresh_candidate_exists I Z hw hB hT hE hκ hb hP he hH
  obtain ⟨t,ht,htx⟩ := hb.2 x hx.1
  obtainₛ A,hA := ⟪t∈κ | ∃ x, Formula.satisfies_orderedPairMem_iff(t,x,b) ∧
    FreshCandidate_d(ω,B,T,E,e,z,H,x)⟫ using I
  obtain ⟨i,hi,hmin⟩ := hκ.1.least_eq_l Z.1 (fun j hj => ((hA j).mp hj).1)
    ⟨t,(hA t).mpr ⟨ht,x,htx,hx⟩⟩
  obtain ⟨hiκ,y,hiy,hy⟩ := (hA i).mp hi
  have hleast k (hki : M.mem k i) u (hku : M.PairMember I k u b) :
      ¬ FreshCandidate_d I ω B T E e z H u := by
    intro hu
    have hk := hb.1.1.input_mem_of_pairMember hku
    rcases hmin k ((hA k).mpr ⟨hk,u,hku,hu⟩) with eq|hik
    · exact hκ.1.wellOrder.linear.irrefl i hiκ (eq ▸ hki)
    · exact hκ.1.wellOrder.linear.irrefl i hiκ (hκ.1.wellOrder.linear.trans i hiκ k hk i hiκ hik hki)
  refine ⟨y,hy.1,⟨hy,i,hiy,hleast⟩,?_⟩
  rintro u ⟨hu,k,hku,hkuMin⟩
  rcases hκ.1.compare_eq_l Z.1 (hb.1.1.input_mem_of_pairMember hku) hiκ with eq|h|h
  · subst k
    exact hb.1.1.1.2 i u y hku hiy
  · exact False.elim (hleast k h u hku hu)
  · exact False.elim (hkuMin i h y hiy hy)


theorem diagonal_game_run (Z : M.Models ZF) {ω B T E e z b κ D P : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hE : M.IsSetFunctionFromTo I E T ω) (hκ : M.IsCardinal I κ)
    (hb : M.IsSetBijectionFromTo I b κ B)
    (hP : M.IsCartesianProduct I P B D) (he : M.IsSetBijectionFromTo I e κ P) :
    ∃ H, M.IsSetFunctionFromTo I H κ B ∧
      ∀ i x, M.PairMember I i x H →
        (∀ j, M.mem j i → ¬ M.PairMember I j x H) ∧
        ∃ c r a σ, M.PairMember I i c e ∧ I.Codes c r a ∧
          Decode_d I ω T E r σ ∧
            ((a=z ∧ Gm_follows_d I true ω σ x) ∨ (a≠z ∧ Gm_follows_d I false ω σ x)) := by
  let φ : BinarySchema 7 := {code := closedₛ (leastcandidate_m (𝒞:=𝒞)
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push B).push T).push E).push e).push z).push b
  have sat H x : φ.denote ρ H x ↔ LeastCandidate_d I ω B T E e z b H x := readₛ leastcandidate_sat_l I Z.1 ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) κ B := by
    intro H hH
    obtain ⟨x,hx,hs,hu⟩ := least_candidate_exists I Z hw hB hT hE hκ hb hP he hH
    exact ⟨x,(sat H x).mpr hs,fun y hy => hu y ((sat H y).mp hy)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) κ B := by
    intro H x hH hs
    obtain ⟨y,hy,_,hu⟩ := least_candidate_exists I Z hw hB hT hE hκ hb hP he hH
    exact (hu x ((sat H x).mp hs)).symm ▸ hy
  obtain ⟨H,hH⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ hκ.1 hκ.1 (Or.inl rfl) op maps
  have hHf := hH.1.2
  refine ⟨H,hHf,?_⟩
  intro i x hix
  have hi := hHf.input_mem_of_pairMember hix
  obtain ⟨F,hFR,hstep⟩ := hH.2 i hi x hix
  obtain ⟨_,hfresh,j,hdom,c,r,a,hjc,hcode,σ,hσ,hfollow⟩ := ((sat F x).mp hstep).1
  have eq := hdom.eq Z.1 (hFR.isSetFunctionFromTo hHf (hκ.1.transitive i hi)).2.1
  subst j
  exact ⟨fun j hj hjx => hfresh j ((hFR.2 j x).mpr ⟨hj,hjx⟩),c,r,a,σ,hjc,hcode,hσ,hfollow⟩

set_predicate DiagonalPayoff_d / diagonalpayoff_m (H e z x) in M using I,hE :=
  ⟪∃ i c r a, Formula.satisfies_orderedPairMem_iff(i,x,H) ∧
    Formula.satisfies_orderedPairMem_iff(i,c,e) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(c,r,a) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(a,z)⟫

/-- Under AD the model's Baire space cannot be well ordered, by a
genuine internal ordinal enumeration of strategies and fresh plays. -/
theorem ad_no_wellorder_baire (Z : M.Models ZF) {ω B T α : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (had : AD_d I) (hα : M.IsOrdinal α) :
    ¬ M.CardinalLessOrEqual I B α := by
  intro h
  obtain ⟨κ,b,hκ,hb⟩ := ordinal_representative I Z hα h
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho,how⟩ := hw.1.2 z hzw
  have hne : o≠z := fun eq => hz z (eq ▸ ho.predecessor_mem)
  obtain ⟨D,P,e,hD,hP,he⟩ := doubled_baire_enum I Z hw hB hκ hb hzw how
  obtain ⟨E,hE⟩ := gs_number_exists_l I Z hw hT
  obtain ⟨H,hH,hrun⟩ := diagonal_game_run I Z hw hB hT hE.function.1 hκ hb hP he
  have hinj i j x (hix : M.PairMember I i x H) (hjx : M.PairMember I j x H) : i=j := by
    rcases hκ.1.compare_eq_l Z.1 (hH.input_mem_of_pairMember hix) (hH.input_mem_of_pairMember hjx) with eq|h|h
    · exact eq
    · exact False.elim ((hrun j x hjx).1 i h hix)
    · exact False.elim ((hrun i x hix).1 j h hjx)
  obtainₛ A,hA := ⟪x∈B | DiagonalPayoff_d(H,e,z,x)⟫ using I
  obtain (hwin|hwin) := (ad_iff_l I Z.1 hB hT).mp had A (fun x hx => ((hA x).mp hx).1)
  · obtain ⟨σ,hσ,hwin⟩ := hwin
    obtain ⟨r,hr,hrd⟩ := gs_encode_l I Z hB hE.function hσ
    have hrd' : Decode_d I ω T E r σ := ⟨hrd.1,fun H hH v => hrd.2 H v hH⟩
    obtain ⟨c,hc⟩ := I.total r z
    obtain ⟨i,hi,hic⟩ := he.2 c ((hP c).mpr ⟨r,hr,z,(hD z).mpr (Or.inl rfl),hc⟩)
    obtain ⟨x,hx,hix⟩ := hH.2.2 i hi
    obtain ⟨c',r',a',σ',hic',hc',hσ',hfollow⟩ := (hrun i x hix).2
    have eq := he.1.1.1.2 i c c' hic hic'
    subst c'
    obtain ⟨er,ea⟩ := I.injective hc hc'
    subst r'; subst a'
    obtain ⟨t,_,hu⟩ := decode_exists I Z hE.function.1 ((hB.2 r).mp hr)
    have eq := (hu σ' hσ').trans (hu σ hrd').symm
    subst σ'
    have follows : Gm_follows_d I true ω σ x := hfollow.elim And.right (fun h => False.elim (h.1 rfl))
    obtain ⟨_,j,d,s,a,hjx,hjd,hd,haz⟩ := (hA x).mp (hwin x hx follows)
    have eq := hinj i j x hix hjx
    subst j
    have eq := he.1.1.1.2 i c d hic hjd
    subst d
    exact haz (I.injective hd hc).2
  · obtain ⟨σ,hσ,hwin⟩ := hwin
    obtain ⟨r,hr,hrd⟩ := gs_encode_l I Z hB hE.function hσ
    have hrd' : Decode_d I ω T E r σ := ⟨hrd.1,fun H hH v => hrd.2 H v hH⟩
    obtain ⟨c,hc⟩ := I.total r o
    obtain ⟨i,hi,hic⟩ := he.2 c ((hP c).mpr ⟨r,hr,o,(hD o).mpr (Or.inr rfl),hc⟩)
    obtain ⟨x,hx,hix⟩ := hH.2.2 i hi
    obtain ⟨c',r',a',σ',hic',hc',hσ',hfollow⟩ := (hrun i x hix).2
    have eq := he.1.1.1.2 i c c' hic hic'
    subst c'
    obtain ⟨er,ea⟩ := I.injective hc hc'
    subst r'; subst a'
    obtain ⟨t,_,hu⟩ := decode_exists I Z hE.function.1 ((hB.2 r).mp hr)
    have eq := (hu σ' hσ').trans (hu σ hrd').symm
    subst σ'
    have follows : Gm_follows_d I false ω σ x := hfollow.elim (fun h => False.elim (hne h.1)) And.right
    exact hwin x hx follows ((hA x).mpr ⟨hx,i,c,r,o,hix,hic,hc,hne⟩)


set_predicate BitsCode_d / bitscode_m (ω D J r z o y) in M using I,hE :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(y,ω,D) ∧ ∀ i v,
    Formula.satisfies_orderedPairMem_iff(i,v,y) →
    ((∃ p∈r, Formula.satisfies_orderedPairMem_iff(p,i,J) ∧ Formula.satisfies_extensionalEq_iff_eq(v,o)) ∨
      ((∀ p∈r, ¬ Formula.satisfies_orderedPairMem_iff(p,i,J)) ∧ Formula.satisfies_extensionalEq_iff_eq(v,z)))⟫

/-- Graph characteristic functions inject actual Baire reals into
actual binary reals. This uses a fixed well-orderable product injection. -/
theorem baire_to_binary (Z : M.Models ZF) {ω B D C z o : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hC : M.IsFunctionSpace I C ω D)
    (hD : ∀ a, M.mem a D ↔ a=z ∨ a=o) (hne : z≠o) :
    M.CardinalLessOrEqual I B C := by
  classical
  obtainₛ P,hP := ⟪ω × ω⟫ using I
  have hwle := ZF.exists_inclusionInjection Z I (fun (_ : M.Domain) (h : M.mem _ ω) => h)
  obtain ⟨J,hJ⟩ := ZF.infinite_product_l I Z hw ⟨ZF.omega_cardinal_l I Z hw,hwle⟩ hwle hwle hP
  have exist r : ∃ y, BitsCode_d I ω D J r z o y ∧ ∀ y', BitsCode_d I ω D J r z o y' → y'=y := by
    obtainₛ y,hy,hread := ⟪i∈ω ↦ v∈D |
      (∃ p∈r, Formula.satisfies_orderedPairMem_iff(p,i,J) ∧ v=o) ∨
      ((∀ p∈r, ¬ Formula.satisfies_orderedPairMem_iff(p,i,J)) ∧ v=z)⟫ using I
    case total =>
      intro i hi
      by_cases h : ∃ p, M.mem p r ∧ M.PairMember I p i J
      · obtain ⟨p,hp,hpi⟩ := h
        exact ⟨o,Or.inl ⟨p,hp,hpi,rfl⟩⟩
      · exact ⟨z,Or.inr ⟨fun p hp hpi => h ⟨p,hp,hpi⟩,rfl⟩⟩
    case unique =>
      rintro i _ u v (⟨p,hp,hpi,e⟩|⟨h,e⟩) (⟨q,hq,hqi,e'⟩|⟨h',e'⟩)
      · exact e.trans e'.symm
      · exact False.elim (h' p hp hpi)
      · exact False.elim (h q hq hqi)
      · exact e.trans e'.symm
    case bound =>
      rintro _ v _ (⟨_,_,_,eq⟩|⟨_,eq⟩)
      · exact (hD v).mpr (Or.inr eq)
      · exact (hD v).mpr (Or.inl eq)
    have hyc : BitsCode_d I ω D J r z o y := ⟨hy,fun i v hiv => ((hread i v).mp hiv).2⟩
    refine ⟨y,hyc,?_⟩
    intro y' hy'
    have hf : M.IsSetFunctionFromTo I y' ω D := hy'.1
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hf.1.1 hy.1.1
    intro i v
    refine ⟨fun hiv => (hread i v).mpr ⟨hf.input_mem_of_pairMember hiv,hy'.2 i v hiv⟩,?_⟩
    intro hiv
    obtain ⟨w,hw,hiw⟩ := hf.2.2 i (hy.input_mem_of_pairMember hiv)
    have e : w=v := hy.1.2 i w v ((hread i w).mpr ⟨hf.input_mem_of_pairMember hiw,hy'.2 i w hiw⟩) hiv
    exact e ▸ hiw
  obtainₛ F,hF,hread := ⟪r∈B ↦ y∈C | BitsCode_d(ω,D,J,r,z,o,y)⟫ using I
  case unique =>
    intro r _ y y' hy hy'
    obtain ⟨a,_,hu⟩ := exist r
    exact (hu y hy).trans (hu y' hy').symm
  case bound => exact fun _ y _ hy => (hC y).mpr hy.1
  refine ⟨F,⟨hF,?_⟩⟩
  intro r r' y hry hr'y
  obtain ⟨hr,hy⟩ := (hread r y).mp hry
  obtain ⟨hr',hy'⟩ := (hread r' y).mp hr'y
  have hsub r r' (hr : M.mem r B) (hy : BitsCode_d I ω D J r z o y)
      (hy' : BitsCode_d I ω D J r' z o y) : M.MemberSubset r r' := by
    intro p hp
    have hf := (hB.2 r).mp hr
    obtain ⟨i,v,hpcode⟩ := hf.1.1 p hp
    have hiv : M.PairMember I i v r := ⟨p,hpcode,hp⟩
    have hpP := (hP p).mpr ⟨i,hf.input_mem_of_pairMember hiv,v,hf.output_mem_of_pairMember hiv,hpcode⟩
    obtain ⟨j,hj,hpj⟩ := hJ.1.2.2 p hpP
    obtain ⟨u,hu,hju⟩ := hy.1.2.2 j hj
    have eq : u=o := (hy.2 j u hju).elim (fun ⟨_,_,_,eq⟩ => eq) (fun ⟨h,_⟩ => False.elim (h p hp hpj))
    rcases hy'.2 j u hju with ⟨q,hq,hqj,_⟩|⟨_,eq'⟩
    · exact (hJ.2 q p j hqj hpj) ▸ hq
    · exact False.elim (hne (eq'.symm.trans eq))
  exact Z.1.eq_of_same_members r r' (fun p => ⟨hsub r r' hr hy hy' p,hsub r' r hr' hy' hy p⟩)

set_predicate Bit_d / bit_m (z o a b) in M using I,hE :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(a,z) ∧ Formula.satisfies_extensionalEq_iff_eq(b,z)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(a,z) ∧ Formula.satisfies_extensionalEq_iff_eq(b,o))⟫

theorem bit_exists (z o a : M.Domain) : ∃ b, Bit_d z o a b := by
  classical
  by_cases h : a=z
  · exact ⟨z,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨o,Or.inr ⟨h,rfl⟩⟩

theorem bit_unique {z o a b b' : M.Domain} (h : Bit_d z o a b) (h' : Bit_d z o a b') : b=b' := by
  rcases h with ⟨h,hb⟩|⟨h,hb⟩ <;> rcases h' with ⟨h',hb'⟩|⟨h',hb'⟩
  · exact hb.trans hb'.symm
  · exact False.elim (h' h)
  · exact False.elim (h h')
  · exact hb.trans hb'.symm

theorem bit_self {z o a : M.Domain} (hne : z≠o) (ha : a=z ∨ a=o) : Bit_d z o a a := by
  rcases ha with e|e
  · exact Or.inl ⟨e,e⟩
  · exact Or.inr ⟨fun h => hne (h.symm.trans e),e⟩

set_predicate StemAt_d / stemat_m (J x n s k) in M using I :=
  ⟪∃ c, Formula.satisfies_orderedPairMem_iff(n,c,x) ∧
    Formula.satisfies_orderedPairMem_iff(s,c,J) ∧ Formula.satisfies_isDomain_iff(k,s)⟫

set_predicate PrevOK_d / prevok_m (J z o H n s) in M using I :=
  ⟪Formula.satisfies_isEmpty_iff(n) ∨ ∃ j i t l a b,
    Formula.satisfies_isSuccessor_iff(n,j) ∧ Formula.satisfies_isSuccessor_iff(j,i) ∧
    StemAt_d(J,H,i,t,l) ∧ Formula.satisfies_orderedPairMem_iff(j,a,H) ∧
    Bit_d(z,o,a,b) ∧ t⊆s ∧ Formula.satisfies_orderedPairMem_iff(l,b,s)⟫

set_predicate GoodAt_d / goodat_m (ω J z o H y n) in M using I :=
  ⟪(Gm_even_d(ω,n) ∧ ∃ s k, StemAt_d(J,H,n,s,k) ∧ PrevOK_d(J,z,o,H,n,s) ∧ s⊆y) ∨
    (¬ Gm_even_d(ω,n) ∧ ∃ i, Formula.satisfies_isSuccessor_iff(n,i) ∧
      ∃ s k a b, StemAt_d(J,H,i,s,k) ∧ Formula.satisfies_orderedPairMem_iff(n,a,H) ∧
        Bit_d(z,o,a,b) ∧ Formula.satisfies_orderedPairMem_iff(k,b,y))⟫

set_predicate GoodPrefix_d / goodprefix_m (ω J z o H y n) in M using I :=
  ⟪∀ i∈n, GoodAt_d(ω,J,z,o,H,y,i)⟫

set_predicate TestMove_d / testmove_m (ω J z o τ H y n c) in M using I :=
  ⟪∃ s k, Formula.satisfies_orderedPairMem_iff(s,c,J) ∧ Formula.satisfies_isDomain_iff(k,s) ∧
    PrevOK_d(J,z,o,H,n,s) ∧ s⊆y ∧
    ∃ L, fseq_end_sat_l(ω,L,H,c) ∧ ∃ a b,
      Formula.satisfies_orderedPairMem_iff(L,a,τ) ∧ Bit_d(z,o,a,b) ∧ Formula.satisfies_orderedPairMem_iff(k,b,y)⟫

set_predicate Blocked_d / blocked_m (ω J z o τ H y) in M using I :=
  ⟪∃ n∈ω, Formula.satisfies_isDomain_iff(n,H) ∧ Gm_even_d(ω,n) ∧
    GoodPrefix_d(ω,J,z,o,H,y,n) ∧ Gm_follows_d[false] (ω,τ,H) ∧
    ∀ c∈ω, ¬ TestMove_d(ω,J,z,o,τ,H,y,n,c)⟫

theorem restriction_good_at {ω J z o x H y k n : M.Domain}
    (oω : M.IsOrdinal ω) (hk : M.mem k ω) (hn : M.mem n k)
    (hH : M.IsRestrictionOf I H x k) :
    GoodAt_d I ω J z o H y n ↔ GoodAt_d I ω J z o x y n := by
  have pair i a (hi : M.mem i k) : M.PairMember I i a H ↔ M.PairMember I i a x :=
    (hH.2 i a).trans ⟨And.right,fun h => ⟨hi,h⟩⟩
  have lower {i j} (hj : M.mem j k) (hi : M.mem i j) : M.mem i k :=
    (oω.mem hk).transitive j hj i hi
  have stem i s l (hi : M.mem i k) : StemAt_d I J H i s l ↔ StemAt_d I J x i s l := by
    exact ⟨fun ⟨c,hc,hs,hl⟩ => ⟨c,(pair i c hi).mp hc,hs,hl⟩,
      fun ⟨c,hc,hs,hl⟩ => ⟨c,(pair i c hi).mpr hc,hs,hl⟩⟩
  have prev s : PrevOK_d I J z o H n s ↔ PrevOK_d I J z o x n s := by
    constructor
    · rintro (h|⟨j,i,t,l,a,b,hj,hi,ht,ha,hb,hsub,hs⟩)
      · exact Or.inl h
      · have hjk := lower hn hj.predecessor_mem
        exact Or.inr ⟨j,i,t,l,a,b,hj,hi,(stem i t l (lower hjk hi.predecessor_mem)).mp ht,
          (pair j a hjk).mp ha,hb,hsub,hs⟩
    · rintro (h|⟨j,i,t,l,a,b,hj,hi,ht,ha,hb,hsub,hs⟩)
      · exact Or.inl h
      · have hjk := lower hn hj.predecessor_mem
        exact Or.inr ⟨j,i,t,l,a,b,hj,hi,(stem i t l (lower hjk hi.predecessor_mem)).mpr ht,
          (pair j a hjk).mpr ha,hb,hsub,hs⟩
  constructor
  · rintro (⟨he,s,l,hs,hprev,hsub⟩|⟨he,i,hi,s,l,a,b,hs,ha,hb,hy⟩)
    · exact Or.inl ⟨he,s,l,(stem n s l hn).mp hs,(prev s).mp hprev,hsub⟩
    · exact Or.inr ⟨he,i,hi,s,l,a,b,(stem i s l (lower hn hi.predecessor_mem)).mp hs,(pair n a hn).mp ha,hb,hy⟩
  · rintro (⟨he,s,l,hs,hprev,hsub⟩|⟨he,i,hi,s,l,a,b,hs,ha,hb,hy⟩)
    · exact Or.inl ⟨he,s,l,(stem n s l hn).mpr hs,(prev s).mpr hprev,hsub⟩
    · exact Or.inr ⟨he,i,hi,s,l,a,b,(stem i s l (lower hn hi.predecessor_mem)).mpr hs,(pair n a hn).mpr ha,hb,hy⟩


theorem first_difference (Z : M.Models ZF) {ω D y y' : M.Domain}
    (hw : M.IsOmega ω) (hy : M.IsSetFunctionFromTo I y ω D) (hy' : M.IsSetFunctionFromTo I y' ω D)
    (hne : y≠y') :
    ∃ k u v, M.mem k ω ∧ M.PairMember I k u y ∧ M.PairMember I k v y' ∧ u≠v ∧
      ∀ j, M.mem j k → ∀ a b, M.PairMember I j a y → M.PairMember I j b y' → a=b := by
  classical
  obtainₛ S,hS := ⟪i∈ω | DiffAt_d(y,y',i)⟫ using I
  have ex : ∃ i, M.mem i S := by
    apply Classical.byContradiction
    intro no
    apply hne
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hy.1.1 hy'.1.1
    intro i a
    refine ⟨?_,?_⟩
    · intro hia
      have hi := hy.input_mem_of_pairMember hia
      obtain ⟨b,hb,hib⟩ := hy'.2.2 i hi
      have eq : a=b := Classical.byContradiction (fun h => no ⟨i,(hS i).mpr ⟨hi,a,b,hia,hib,h⟩⟩)
      exact eq.symm ▸ hib
    · intro hia
      have hi := hy'.input_mem_of_pairMember hia
      obtain ⟨b,hb,hib⟩ := hy.2.2 i hi
      have eq : b=a := Classical.byContradiction (fun h => no ⟨i,(hS i).mpr ⟨hi,b,a,hib,hia,h⟩⟩)
      exact eq ▸ hib
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨k,hk,hmin⟩ := oω.least_eq_l Z.1 (fun i hi => ((hS i).mp hi).1) ex
  obtain ⟨hkw,u,v,hku,hkv,huv⟩ := (hS k).mp hk
  refine ⟨k,u,v,hkw,hku,hkv,huv,?_⟩
  intro j hj a b hja hjb
  apply Classical.byContradiction
  intro h
  have hjw := oω.transitive k hkw j hj
  rcases hmin j ((hS j).mpr ⟨hjw,a,b,hja,hjb,h⟩) with eq|hkj
  · exact oω.wellOrder.linear.irrefl k hkw (eq ▸ hj)
  · exact oω.wellOrder.linear.irrefl k hkw (oω.wellOrder.linear.trans k hkw j hjw k hkw hkj hj)

theorem stem_unique (Z : M.Models ZF) {J T ω x n s k t l : M.Domain}
    (hJ : M.IsSetInjectionFromTo I J T ω) (hx : M.IsSetFunction I x)
    (hs : StemAt_d I J x n s k) (ht : StemAt_d I J x n t l) :
    s=t ∧ k=l := by
  obtain ⟨c,hnc,hsc,hsk⟩ := hs
  obtain ⟨d,hnd,htd,htl⟩ := ht
  have eq := hx.2 n c d hnc hnd
  subst d
  have eq := hJ.2 s t c hsc htd
  subst t
  exact ⟨rfl,hsk.eq Z.1 htl⟩

theorem stem_function (Z : M.Models ZF) {ω D S J x n s k : M.Domain}
    (hS : Fseq_space_d I ω D S) (hJ : M.IsSetFunctionFromTo I J S ω)
    (hs : StemAt_d I J x n s k) : M.mem k ω ∧ M.IsSetFunctionFromTo I s k D := by
  obtain ⟨c,hnc,hsc,hsk⟩ := hs
  obtain ⟨l,hl,hsf⟩ := (hS s).mp (hJ.input_mem_of_pairMember hsc)
  have eq := hsk.eq Z.1 hsf.2.1
  subst l
  exact ⟨hl,hsf⟩

theorem pair_transfer {x y i v : M.Domain} (h : M.MemberSubset x y)
    (hv : M.PairMember I i v x) : M.PairMember I i v y := by
  obtain ⟨q,hq,hx⟩ := hv
  exact ⟨q,hq,h q hx⟩

theorem two_predecessors (Z : M.Models ZF) {ω n : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (he : Gm_even_d I ω n) :
    (∀ x, ¬ M.mem x n) ∨ ∃ j i, M.mem j ω ∧ M.mem i ω ∧ M.SuccessorOf n j ∧ M.SuccessorOf j i ∧
      ¬ Gm_even_d I ω j ∧ Gm_even_d I ω i := by
  classical
  by_cases hz : ∀ x, ¬ M.mem x n
  · exact Or.inl hz
  · have hnne : ∃ x, M.mem x n := Classical.byContradiction (fun hn => hz (fun x hx => hn ⟨x,hx⟩))
    obtain ⟨j,hj,hnj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn hnne
    have hjo := (gm_even_successor_l I Z hw hj hnj).mp he
    have hjne : ∃ x, M.mem x j := Classical.byContradiction (fun hn => hjo
      (gm_even_zero_l I Z hw (fun x hx => hn ⟨x,hx⟩)))
    obtain ⟨i,hi,hji⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hj hjne
    have hie : Gm_even_d I ω i := Classical.byContradiction (fun hi' => hjo
      ((gm_even_successor_l I Z hw hi hji).mpr hi'))
    exact Or.inr ⟨j,i,hj,hi,hnj,hji,hjo,hie⟩

/-- If two different binary reals are blocked at the same history, offer
their common prefix at the first disagreement. Whatever bit the second
player chooses extends one of the two. -/
theorem blocked_unique (Z : M.Models ZF) {ω B T D C S J z o τ H y y' : M.Domain}
    (hw : M.IsOmega ω) (_hB : Baire_d I ω B)
    (hT : Fseq_space_d I ω ω T) (hS : Fseq_space_d I ω D S)
    (hC : M.IsFunctionSpace I C ω D) (hD : ∀ a, M.mem a D ↔ a=z ∨ a=o)
    (hJ : M.IsSetInjectionFromTo I J S ω) (hτ : M.IsSetFunctionFromTo I τ T ω)
    (hHT : M.mem H T) (hy : M.mem y C) (hy' : M.mem y' C)
    (h : Blocked_d I ω J z o τ H y) (h' : Blocked_d I ω J z o τ H y') : y=y' := by
  classical
  apply Classical.byContradiction
  intro hne
  have hyf := (hC y).mp hy
  have hy'f := (hC y').mp hy'
  obtain ⟨k,u,v,hk,hku,hkv,huv,hagree⟩ := first_difference I Z hw hyf hy'f hne
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨s,hs⟩ := ZF.exists_restriction Z I y k
  have hsf := hs.isSetFunctionFromTo hyf (oω.transitive k hk)
  have hsuby : M.MemberSubset s y := by
    intro p hp
    obtain ⟨i,a,hpcode⟩ := hsf.1.1 p hp
    obtain ⟨q,hq,hqy⟩ := ((hs.2 i a).mp ⟨p,hpcode,hp⟩).2
    exact (I.unique hq hpcode) ▸ hqy
  have hsuby' : M.MemberSubset s y' := by
    intro p hp
    obtain ⟨i,a,hpcode⟩ := hsf.1.1 p hp
    obtain ⟨hi,hia⟩ := (hs.2 i a).mp ⟨p,hpcode,hp⟩
    obtain ⟨b,hb,hib⟩ := hy'f.2.2 i (oω.transitive k hk i hi)
    have eq := hagree i hi a b hia hib
    subst b
    obtain ⟨q,hq,hqy⟩ := hib
    exact (I.unique hq hpcode) ▸ hqy
  obtain ⟨c,hc,hsc⟩ := hJ.1.2.2 s ((hS s).mpr ⟨k,hk,hsf⟩)
  obtain ⟨n,hn,hd,he,hgood,hfollow,hblock⟩ := h
  obtain ⟨n',hn',hd',he',hgood',hfollow',hblock'⟩ := h'
  have eq := hd.eq Z.1 hd'
  subst n'
  obtain ⟨m,hm,hHf⟩ := (hT H).mp hHT
  have eq := hHf.2.1.eq Z.1 hd
  subst m
  have prev : PrevOK_d I J z o H n s := by
    rcases two_predecessors I Z hw hn he with hz|⟨j,i,hj,hi,hnj,hji,hjo,hie⟩
    · exact Or.inl hz
    · have hjn := hnj.predecessor_mem
      have hin := (oω.mem hn).transitive j hjn i hji.predecessor_mem
      have hjg := hgood j hjn
      have hjg' := hgood' j hjn
      obtain ⟨i',hsucc,t,l,a,b,ht,hja,hbit,hlb⟩ := hjg.elim (fun hh => False.elim (hjo hh.1)) And.right
      obtain ⟨i'',hsucc',t',l',a',b',ht',hja',hbit',hlb'⟩ := hjg'.elim (fun hh => False.elim (hjo hh.1)) And.right
      have eq := hji.predecessor_eq Z.1 (oω.mem hi) hsucc
      subst i'
      have eq := hji.predecessor_eq Z.1 (oω.mem hi) hsucc'
      subst i''
      obtain ⟨et,el⟩ := stem_unique I Z hJ hHf.1 ht ht'
      subst t'; subst l'
      have ea := hHf.1.2 j a a' hja hja'
      subst a'
      have eb := bit_unique hbit hbit'
      subst b'
      have hig := hgood i hin
      have hig' := hgood' i hin
      obtain ⟨s₁,k₁,hs₁,hprev₁,hty⟩ := hig.elim And.right (fun hh => False.elim (hh.1 hie))
      obtain ⟨s₂,k₂,hs₂,hprev₂,hty'⟩ := hig'.elim And.right (fun hh => False.elim (hh.1 hie))
      obtain ⟨es,ek⟩ := stem_unique I Z hJ hHf.1 hs₁ ht
      subst s₁; subst k₁
      obtain ⟨es,ek⟩ := stem_unique I Z hJ hHf.1 hs₂ ht
      subst s₂; subst k₂
      obtain ⟨hl,htf⟩ := stem_function I Z hS hJ.1 ht
      have hlk : M.mem l k := by
        rcases oω.compare_eq_l Z.1 hl hk with eq|h|h
        · subst l
          exact False.elim (huv ((hyf.1.2 k u b hku hlb).trans (hy'f.1.2 k b v hlb' hkv)))
        · exact h
        · obtain ⟨a₀,ha₀,hka⟩ := htf.2.2 k h
          have h1 := pair_transfer I hty hka
          have h2 := pair_transfer I hty' hka
          exact False.elim (huv ((hyf.1.2 k u a₀ hku h1).trans (hy'f.1.2 k a₀ v h2 hkv)))
      have hts : M.MemberSubset t s := by
        intro p hp
        obtain ⟨m,a₀,hpcode⟩ := htf.1.1 p hp
        have hma : M.PairMember I m a₀ t := ⟨p,hpcode,hp⟩
        have hmk := (oω.mem hk).transitive l hlk m (htf.input_mem_of_pairMember hma)
        obtain ⟨q,hq,hqs⟩ := (hs.2 m a₀).mpr ⟨hmk,pair_transfer I hty hma⟩
        exact (I.unique hq hpcode) ▸ hqs
      exact Or.inr ⟨j,i,t,l,a,b,hnj,hji,ht,hja,hbit,hts,(hs.2 l b).mpr ⟨hlk,hlb⟩⟩
  obtain ⟨m,L,hm,hLf,happend⟩ := ZF.fseq_end_exists_l I Z hw hn hHf hc
  obtain ⟨a,ha,hLa⟩ := hτ.2.2 L ((hT L).mpr ⟨m,hm,hLf⟩)
  obtain ⟨b,hbit⟩ := bit_exists z o a
  have hbD : M.mem b D := (hD b).mpr (hbit.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
  have huD := hyf.output_mem_of_pairMember hku
  have hvD := hy'f.output_mem_of_pairMember hkv
  have choose : b=u ∨ b=v := by
    rcases (hD u).mp huD with eu|eu <;> rcases (hD v).mp hvD with ev|ev
    · exact False.elim (huv (eu.trans ev.symm))
    · exact ((hD b).mp hbD).elim (fun h => Or.inl (h.trans eu.symm)) (fun h => Or.inr (h.trans ev.symm))
    · exact ((hD b).mp hbD).elim (fun h => Or.inr (h.trans ev.symm)) (fun h => Or.inl (h.trans eu.symm))
    · exact False.elim (huv (eu.trans ev.symm))
  rcases choose with eq|eq
  · exact hblock c hc ⟨s,k,hsc,hsf.2.1,prev,hsuby,L,happend,a,b,hLa,hbit,eq.symm ▸ hku⟩
  · exact hblock' c hc ⟨s,k,hsc,hsf.2.1,prev,hsuby',L,happend,a,b,hLa,hbit,eq.symm ▸ hkv⟩


set_predicate Select_d / select_m (ω J z o τ H y c) in M using I,hE :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n,H) ∧
    ((c∈ω ∧ TestMove_d(ω,J,z,o,τ,H,y,n,c) ∧
      ∀ k∈c, ¬ TestMove_d(ω,J,z,o,τ,H,y,n,k)) ∨
      ((∀ k∈ω, ¬ TestMove_d(ω,J,z,o,τ,H,y,n,k)) ∧ Formula.satisfies_extensionalEq_iff_eq(c,z)))⟫

theorem select_strategy (Z : M.Models ZF) {ω T J z o τ y : M.Domain}
    (hw : M.IsOmega ω) (hz : M.mem z ω) (hT : Fseq_space_d I ω ω T) :
    ∃ σ, M.IsSetFunctionFromTo I σ T ω ∧
      ∀ H c, M.PairMember I H c σ → Select_d I ω J z o τ H y c := by
  classical
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have localMove H n (hn : M.IsDomainOf I n H) : ∃ c, M.mem c ω ∧ Select_d I ω J z o τ H y c := by
    obtainₛ S,hS := ⟪c∈ω | TestMove_d(ω,J,z,o,τ,H,y,n,c)⟫ using I
    by_cases ex : ∃ c, M.mem c S
    · obtain ⟨c,hc,hmin⟩ := oω.least_eq_l Z.1 (fun c hc => ((hS c).mp hc).1) ex
      obtain ⟨hcw,hcT⟩ := (hS c).mp hc
      refine ⟨c,hcw,n,hn,Or.inl ⟨hcw,hcT,?_⟩⟩
      intro k hkc hkT
      have hkw := oω.transitive c hcw k hkc
      rcases hmin k ((hS k).mpr ⟨hkw,hkT⟩) with e|hck
      · exact oω.wellOrder.linear.irrefl c hcw (e ▸ hkc)
      · exact oω.wellOrder.linear.irrefl c hcw (oω.wellOrder.linear.trans c hcw k hkw c hcw hck hkc)
    · exact ⟨z,hz,n,hn,Or.inr ⟨fun k hk hkT => ex ⟨k,(hS k).mpr ⟨hk,hkT⟩⟩,rfl⟩⟩
  have unique H c c' (hc : Select_d I ω J z o τ H y c) (hc' : Select_d I ω J z o τ H y c') : c=c' := by
    obtain ⟨n,hn,h⟩ := hc
    obtain ⟨m,hm,h'⟩ := hc'
    have eq := hn.eq Z.1 hm
    subst m
    rcases h with ⟨hc,hcT,hcMin⟩|⟨hno,eq⟩ <;> rcases h' with ⟨hc',hc'T,hc'Min⟩|⟨hno',eq'⟩
    · rcases oω.compare_eq_l Z.1 hc hc' with e|h|h
      · exact e
      · exact False.elim (hc'Min c h hcT)
      · exact False.elim (hcMin c' h hc'T)
    · exact False.elim (hno' c hc hcT)
    · exact False.elim (hno c' hc' hc'T)
    · exact eq.trans eq'.symm
  obtainₛ σ,hσ,hread := ⟪H∈T ↦ c∈ω | Select_d(ω,J,z,o,τ,H,y,c)⟫ using I
  case total =>
    intro H hH
    obtain ⟨n,hn,hHf⟩ := (hT H).mp hH
    obtain ⟨c,hc,hs⟩ := localMove H n hHf.2.1
    exact ⟨c,hs⟩
  case bound =>
    rintro H c _ ⟨n,hn,⟨hc,_,_⟩|⟨_,eq⟩⟩
    · exact hc
    · exact eq.symm ▸ hz
  exact ⟨σ,hσ,fun H c h => ((hread H c).mp h).2⟩

theorem follows_restrict (Z : M.Models ZF) {ω x H n σ : M.Domain}
    (hw : M.IsOmega ω) (hxf : M.IsSetFunctionFromTo I x ω ω)
    (hn : M.mem n ω) (hH : M.IsRestrictionOf I H x n) (p : Bool)
    (hf : Gm_follows_d I p ω σ x) :
    Gm_follows_d I p ω σ H := by
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have hHf := hH.isSetFunctionFromTo hxf (oω.transitive n hn)
  intro i hi ht U hU a hia
  obtain ⟨hin,hix⟩ := (hH.2 i a).mp hia
  have hUx : M.IsRestrictionOf I U x i := ⟨hU.1,fun j v => (hU.2 j v).trans
    ⟨fun ⟨hj,hjv⟩ => ⟨hj,((hH.2 j v).mp hjv).2⟩,
      fun ⟨hj,hjv⟩ => ⟨hj,(hH.2 j v).mpr ⟨(oω.mem hn).transitive i hin j hj,hjv⟩⟩⟩⟩
  exact hf i hi ht U hUx a hix

theorem prev_extend (_Z : M.Models ZF) {ω n J z o H x s : M.Domain}
    (_hw : M.IsOmega ω) (_hn : M.mem n ω) (hH : M.IsRestrictionOf I H x n)
    (hp : PrevOK_d I J z o H n s) : PrevOK_d I J z o x n s := by
  rcases hp with hz|⟨j,i,t,l,a,b,hj,hi,ht,ha,hb,hts,hs⟩
  · exact Or.inl hz
  · obtain ⟨c,hic,htc,htl⟩ := ht
    exact Or.inr ⟨j,i,t,l,a,b,hj,hi,⟨c,((hH.2 i c).mp hic).2,htc,htl⟩,
      ((hH.2 j a).mp ha).2,hb,hts,hs⟩

theorem restriction_append (Z : M.Models ZF) {ω x i n H K L c : M.Domain}
    (hw : M.IsOmega ω) (hxf : M.IsSetFunctionFromTo I x ω ω)
    (hi : M.mem i ω) (hn : M.mem n ω) (hs : M.SuccessorOf n i)
    (hH : M.IsRestrictionOf I H x n) (hK : M.IsRestrictionOf I K x i)
    (hic : M.PairMember I i c x) (hL : Fseq_end_d I ω L K c) : H=L := by
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have hHf := hH.isSetFunctionFromTo hxf (oω.transitive n hn)
  have hKf := hK.isSetFunctionFromTo hxf (oω.transitive i hi)
  have hKH : M.IsRestrictionOf I K H i := ⟨hK.1,fun j v => (hK.2 j v).trans
    ⟨fun ⟨hj,hjv⟩ => ⟨hj,(hH.2 j v).mpr ⟨(hs j).mpr (Or.inl hj),hjv⟩⟩,
      fun ⟨hj,hjv⟩ => ⟨hj,((hH.2 j v).mp hjv).2⟩⟩⟩
  have happ : Fseq_end_d I ω H K c := ⟨n,i,⟨⟨hn,⟨oω.mem hn,hHf.1,hHf.2.1⟩⟩,
    hi,hs,⟨hi,⟨oω.mem hi,hKf.1,hKf.2.1⟩⟩,hKH,(hH.2 i c).mpr ⟨hs.predecessor_mem,hic⟩⟩⟩
  exact fseq_end_rebuild_l I Z.1 happ hL

set_predicate PerfectPayoff_d / perfectpayoff_m (ω J z o A x) in M using I :=
  ⟪∃ y∈A, GoodPrefix_d(ω,J,z,o,x,y,ω)⟫

theorem second_winner_blocks (Z : M.Models ZF) {ω B T J z o A W τ y : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hz : M.mem z ω) (hτ : M.IsSetFunctionFromTo I τ T ω)
    (hwin : ∀ x, M.mem x B → Gm_follows_d I false ω τ x → ¬ M.mem x W)
    (hW : ∀ x, M.mem x W ↔ M.mem x B ∧ PerfectPayoff_d I ω J z o A x)
    (hy : M.mem y A) :
    ∃ H, M.mem H T ∧ Blocked_d I ω J z o τ H y := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨σ,hσ,hread⟩ := select_strategy I Z hw hz hT (J:=J) (o:=o) (τ:=τ) (y:=y)
  obtain ⟨x,hx,hxe,hxo⟩ := play_two_strategies I Z hw hB hT hσ hτ
  have hxf := (hB.2 x).mp hx
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have hall : GoodPrefix_d I ω J z o x y ω := by
    obtainₛ S,hS := ⟪n∈ω | ¬ GoodAt_d(ω,J,z,o,x,y,n)⟫ using I
    intro n hn
    apply Classical.byContradiction
    intro hnBad
    obtain ⟨m,hm,hmin⟩ := oω.least_eq_l Z.1 (fun i hi => ((hS i).mp hi).1)
      ⟨n,(hS n).mpr ⟨hn,hnBad⟩⟩
    obtain ⟨hmw,hmBad⟩ := (hS m).mp hm
    have earlier i (hi : M.mem i m) : GoodAt_d I ω J z o x y i := by
      apply Classical.byContradiction
      intro hiBad
      have hiw := oω.transitive m hmw i hi
      rcases hmin i ((hS i).mpr ⟨hiw,hiBad⟩) with eq|hmi
      · exact oω.wellOrder.linear.irrefl m hmw (eq ▸ hi)
      · exact oω.wellOrder.linear.irrefl m hmw (oω.wellOrder.linear.trans m hmw i hiw m hmw hmi hi)
    have gettest i (hi : M.mem i ω) (hie : Gm_even_d I ω i)
        (hprior : ∀ j, M.mem j i → GoodAt_d I ω J z o x y j)
        {K c} (hK : M.IsRestrictionOf I K x i) (hic : M.PairMember I i c x) :
        TestMove_d I ω J z o τ K y i c := by
      have hKf := hK.isSetFunctionFromTo hxf (oω.transitive i hi)
      have hKT := (hT K).mpr ⟨i,hi,hKf⟩
      have hgood : GoodPrefix_d I ω J z o K y i := fun j hj =>
        (restriction_good_at I oω hi hj hK).mpr (hprior j hj)
      have hfollow := follows_restrict I Z hw hxf hi hK false hxo
      have ex : ∃ v, M.mem v ω ∧ TestMove_d I ω J z o τ K y i v := by
        apply Classical.byContradiction
        intro nex
        exact no ⟨K,hKT,i,hi,hKf.2.1,hie,hgood,hfollow,
          fun v hv ht => nex ⟨v,hv,ht⟩⟩
      have hKc := hxe i hi hie K hK c hic
      obtain ⟨j,hj,h⟩ := hread K c hKc
      have eq := hj.eq Z.1 hKf.2.1
      subst j
      rcases h with ⟨_,ht,_⟩|⟨hnone,_⟩
      · exact ht
      · obtain ⟨v,hv,ht⟩ := ex
        exact False.elim (hnone v hv ht)
    by_cases hme : Gm_even_d I ω m
    · obtain ⟨K,hK⟩ := ZF.exists_restriction Z I x m
      obtain ⟨c,hc,hmc⟩ := hxf.2.2 m hmw
      obtain ⟨s,k,hsc,hsk,hprev,hsub,_⟩ := gettest m hmw hme earlier hK hmc
      exact hmBad (Or.inl ⟨hme,s,k,⟨c,hmc,hsc,hsk⟩,prev_extend I Z hw hmw hK hprev,hsub⟩)
    · have hnne : ∃ i, M.mem i m := Classical.byContradiction (fun hn => hme
        (gm_even_zero_l I Z hw (fun i hi => hn ⟨i,hi⟩)))
      obtain ⟨i,hi,hmi⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hmw hnne
      have hie : Gm_even_d I ω i := Classical.byContradiction
        (fun h => hme ((gm_even_successor_l I Z hw hi hmi).mpr h))
      obtain ⟨K,hK⟩ := ZF.exists_restriction Z I x i
      obtain ⟨H,hH⟩ := ZF.exists_restriction Z I x m
      obtain ⟨c,hc,hic⟩ := hxf.2.2 i hi
      obtain ⟨v,hv,hmv⟩ := hxf.2.2 m hmw
      obtain ⟨s,k,hsc,hsk,hprev,hsub,L,hL,a,b,hLa,hbit,hkb⟩ :=
        gettest i hi hie (fun j hj => earlier j ((oω.mem hmw).transitive i hmi.predecessor_mem j hj)) hK hic
      have eq := restriction_append I Z hw hxf hi hmw hmi hH hK hic hL
      subst L
      have eq := hτ.1.2 H a v hLa (hxo m hmw hme H hH v hmv)
      subst a
      exact hmBad (Or.inr ⟨hme,i,hmi,s,k,v,b,⟨c,hic,hsc,hsk⟩,hmv,hbit,hkb⟩)
  exact hwin x hx hxo ((hW x).mpr ⟨hx,y,hy,hall⟩)


theorem restriction_eq_of_agreement (Z : M.Models ZF) {ω D x x' n H H' : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hx : M.IsSetFunctionFromTo I x ω D) (hx' : M.IsSetFunctionFromTo I x' ω D)
    (hH : M.IsRestrictionOf I H x n) (hH' : M.IsRestrictionOf I H' x' n)
    (hag : ∀ i, M.mem i n → ∀ a b, M.PairMember I i a x → M.PairMember I i b x' → a=b) :
    H=H' := by
  have sub := (hw.isOrdinal (ZF.modelsKP Z)).transitive n hn
  have hHf := hH.isSetFunctionFromTo hx sub
  have hH'f := hH'.isSetFunctionFromTo hx' sub
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hHf.1.1 hH'f.1.1
  intro i v
  constructor
  · intro hiv
    obtain ⟨hi,hiv⟩ := (hH.2 i v).mp hiv
    obtain ⟨w,hw,hiw⟩ := hx'.2.2 i (sub i hi)
    have eq := hag i hi v w hiv hiw
    subst w
    exact (hH'.2 i v).mpr ⟨hi,hiw⟩
  · intro hiv
    obtain ⟨hi,hiv⟩ := (hH'.2 i v).mp hiv
    obtain ⟨w,hw,hiw⟩ := hx.2.2 i (sub i hi)
    have eq := hag i hi w v hiw hiv
    subst w
    exact (hH.2 i v).mpr ⟨hi,hiw⟩

theorem read_play_value (Z : M.Models ZF) {ω B T D d r z x τ n a : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hx : M.mem x B) (hr : M.IsSetFunctionFromTo I r ω D) (hz : M.mem z D)
    (hτ : ReadStrategy_d I ω T d r z τ) (hxo : Gm_follows_d I false ω τ x)
    (hodd : ¬ Gm_even_d I ω n) (hna : M.PairMember I n a x) :
    M.mem a D := by
  have hxf := (hB.2 x).mp hx
  have hn := hxf.input_mem_of_pairMember hna
  obtain ⟨H,hH⟩ := ZF.exists_restriction Z I x n
  have hHf := hH.isSetFunctionFromTo hxf ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn)
  have hHT := (hT H).mpr ⟨n,hn,hHf⟩
  rcases hτ.2 H hHT n hHf.2.1 a (hxo n hn hodd H hH a hna) with ⟨k,hkn,hka⟩|⟨_,eq⟩
  · exact hr.output_mem_of_pairMember hka
  · exact eq.symm ▸ hz

theorem read_play_same_input (Z : M.Models ZF) {ω B T D d r r' z x τ τ' : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hx : M.mem x B) (hr : M.IsSetFunctionFromTo I r ω D) (hr' : M.IsSetFunctionFromTo I r' ω D)
    (hd : M.IsSetInjectionFromTo I d ω ω) (hodd : ∀ k n, M.PairMember I k n d → ¬ Gm_even_d I ω n)
    (hτ : ReadStrategy_d I ω T d r z τ) (hτ' : ReadStrategy_d I ω T d r' z τ')
    (hxo : Gm_follows_d I false ω τ x) (hxo' : Gm_follows_d I false ω τ' x) : r=r' := by
  have hxf := (hB.2 x).mp hx
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have read r τ (hτ : ReadStrategy_d I ω T d r z τ)
      (hxo : Gm_follows_d I false ω τ x) k n a (hkn : M.PairMember I k n d) (hna : M.PairMember I n a x) :
      M.PairMember I k a r := by
    have hn := hxf.input_mem_of_pairMember hna
    obtain ⟨H,hH⟩ := ZF.exists_restriction Z I x n
    have hHf := hH.isSetFunctionFromTo hxf (oω.transitive n hn)
    rcases hτ.2 H ((hT H).mpr ⟨n,hn,hHf⟩) n hHf.2.1 a (hxo n hn (hodd k n hkn) H hH a hna) with
      ⟨l,hln,hla⟩|⟨hnone,_⟩
    · exact (hd.2 l k n hln hkn) ▸ hla
    · exact False.elim (hnone k hkn)
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 hr.1.1 hr'.1.1
  intro k v
  constructor
  · intro hkv
    obtain ⟨n,hn,hkn⟩ := hd.1.2.2 k (hr.input_mem_of_pairMember hkv)
    obtain ⟨a,ha,hna⟩ := hxf.2.2 n hn
    have eq := hr.1.2 k a v (read r τ hτ hxo k n a hkn hna) hkv
    exact eq ▸ read r' τ' hτ' hxo' k n a hkn hna
  · intro hkv
    obtain ⟨n,hn,hkn⟩ := hd.1.2.2 k (hr'.input_mem_of_pairMember hkv)
    obtain ⟨a,ha,hna⟩ := hxf.2.2 n hn
    have eq := hr'.1.2 k a v (read r' τ' hτ' hxo' k n a hkn hna) hkv
    exact eq ▸ read r τ hτ hxo k n a hkn hna

set_predicate Result_d / result_m (ω B T d z o σ J r y) in M using I :=
  ⟪∃ x∈B, ReadPlay_d[true] (ω,T,d,r,z,σ,x) ∧ GoodPrefix_d(ω,J,z,o,x,y,ω)⟫

theorem results_separate (Z : M.Models ZF) {ω B T D d z o σ J S r r' y : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hJ : M.IsSetInjectionFromTo I J S ω)
    (hd : M.IsSetInjectionFromTo I d ω ω) (hodd : ∀ k n, M.PairMember I k n d → ¬ Gm_even_d I ω n)
    (hD : ∀ a, M.mem a D ↔ a=z ∨ a=o) (hne : z≠o)
    (hσ : M.IsSetFunction I σ) (hr : M.IsSetFunctionFromTo I r ω D) (hr' : M.IsSetFunctionFromTo I r' ω D)
    (hy : M.IsSetFunction I y)
    (h : Result_d I ω B T d z o σ J r y) (h' : Result_d I ω B T d z o σ J r' y) :
    r=r' := by
  classical
  obtain ⟨x,hx,⟨τ,hτ,hxe,hxo⟩,hxg⟩ := h
  obtain ⟨x',hx',⟨τ',hτ',hx'e,hx'o⟩,hx'g⟩ := h'
  have eq : x=x' := by
    apply Classical.byContradiction
    intro hneX
    have hxf := (hB.2 x).mp hx
    have hx'f := (hB.2 x').mp hx'
    obtain ⟨n,u,v,hn,hnu,hnv,huv,hag⟩ := first_difference I Z hw hxf hx'f hneX
    have oω := hw.isOrdinal (ZF.modelsKP Z)
    by_cases he : Gm_even_d I ω n
    · obtain ⟨H,hH⟩ := ZF.exists_restriction Z I x n
      obtain ⟨H',hH'⟩ := ZF.exists_restriction Z I x' n
      have eq := restriction_eq_of_agreement I Z hw hn hxf hx'f hH hH' hag
      subst H'
      exact huv (hσ.2 H u v (hxe n hn he H hH u hnu) (hx'e n hn he H hH' v hnv))
    · obtain ⟨i,hi,s,k,a,b,hs,hna,hbit,hkb⟩ := (hxg n hn).elim (fun h => False.elim (he h.1)) And.right
      obtain ⟨j,hj,t,l,a',b',ht,hna',hbit',hlb⟩ := (hx'g n hn).elim (fun h => False.elim (he h.1)) And.right
      have eq := hi.predecessor_eq Z.1 (oω.mem (oω.transitive n hn i hi.predecessor_mem)) hj
      subst j
      obtain ⟨c,hic,hsc,hsk⟩ := hs
      obtain ⟨c',hic',htc',htl⟩ := ht
      have eq := hag i hi.predecessor_mem c c' hic hic'
      subst c'
      have eq := hJ.2 s t c hsc htc'
      subst t
      have eq := hsk.eq Z.1 htl
      subst l
      have ea := hxf.1.2 n a u hna hnu
      have ea' := hx'f.1.2 n a' v hna' hnv
      subst a; subst a'
      have huD := read_play_value I Z hw hB hT hx hr ((hD z).mpr (Or.inl rfl)) hτ hxo he hnu
      have hvD := read_play_value I Z hw hB hT hx' hr' ((hD z).mpr (Or.inl rfl)) hτ' hx'o he hnv
      have eb := bit_unique hbit (bit_self hne ((hD u).mp huD))
      have eb' := bit_unique hbit' (bit_self hne ((hD v).mp hvD))
      subst b; subst b'
      exact huv (hy.2 k u v hkb hlb)
  subst x'
  exact read_play_same_input I Z hw hB hT hx hr hr' hd hodd hτ hτ' hxo hx'o

set_predicate LeastResult_d / leastresult_m (ω B T d z o σ J A e r y) in M using I :=
  ⟪y∈A ∧ Result_d(ω,B,T,d,z,o,σ,J,r,y) ∧ ∃ i, Formula.satisfies_orderedPairMem_iff(y,i,e) ∧
    ∀ j∈i, ∀ w, Formula.satisfies_orderedPairMem_iff(w,j,e) → ¬ Result_d(ω,B,T,d,z,o,σ,J,r,w)⟫

theorem first_winner_injection (Z : M.Models ZF) {ω B T C D z o J S A α e W σ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hC : M.IsFunctionSpace I C ω D) (hD : ∀ a, M.mem a D ↔ a=z ∨ a=o)
    (hz : M.mem z ω) (ho : M.mem o ω) (hne : z≠o)
    (hJ : M.IsSetInjectionFromTo I J S ω)
    (hA : M.MemberSubset A C) (hα : M.IsOrdinal α) (he : M.IsSetInjectionFromTo I e A α)
    (hσ : M.IsSetFunctionFromTo I σ T ω)
    (hW : ∀ x, M.mem x W ↔ M.mem x B ∧ PerfectPayoff_d I ω J z o A x)
    (hwin : ∀ x, M.mem x B → Gm_follows_d I true ω σ x → M.mem x W) :
    M.CardinalLessOrEqual I C A := by
  obtain ⟨d,hd,hdt⟩ := parity_injection I Z hw false
  have odd k n (hkn : M.PairMember I k n d) : ¬ Gm_even_d I ω n := hdt k n hkn
  have total r (hr : M.mem r C) : ∃ y, M.mem y A ∧ Result_d I ω B T d z o σ J r y := by
    have hf := (hC r).mp hr
    have hfω : M.IsSetFunctionFromTo I r ω ω := ⟨hf.1,hf.2.1,fun i hi => by
      obtain ⟨v,hv,hiv⟩ := hf.2.2 i hi
      exact ⟨v,((hD v).mp hv).elim (fun e => e.symm ▸ hz) (fun e => e.symm ▸ ho),hiv⟩⟩
    obtain ⟨τ,hτ,_⟩ := read_strategy_exists I Z hz hT hd hfω
    obtain ⟨x,hx,hxe,hxo⟩ := play_two_strategies I Z hw hB hT hσ hτ.1
    obtain ⟨_,y,hy,hg⟩ := (hW x).mp (hwin x hx hxe)
    exact ⟨y,hy,x,hx,⟨τ,hτ,hxe,hxo⟩,hg⟩
  have least r (hr : M.mem r C) : ∃ y, LeastResult_d I ω B T d z o σ J A e r y ∧
      ∀ y', LeastResult_d I ω B T d z o σ J A e r y' → y'=y := by
    obtain ⟨y,hy,hry⟩ := total r hr
    obtain ⟨i,hi,hyi⟩ := he.1.2.2 y hy
    obtainₛ U,hU := ⟪j∈α | ∃ v, Formula.satisfies_orderedPairMem_iff(v,j,e) ∧ Result_d(ω,B,T,d,z,o,σ,J,r,v)⟫ using I
    obtain ⟨k,hk,hmin⟩ := hα.least_eq_l Z.1 (fun j hj => ((hU j).mp hj).1)
      ⟨i,(hU i).mpr ⟨hi,y,hyi,hry⟩⟩
    obtain ⟨hkα,w,hwk,hrw⟩ := (hU k).mp hk
    have hm j (hjk : M.mem j k) v (hvj : M.PairMember I v j e) :
        ¬ Result_d I ω B T d z o σ J r v := by
      intro hv
      have hjα := he.1.output_mem_of_pairMember hvj
      rcases hmin j ((hU j).mpr ⟨hjα,v,hvj,hv⟩) with eq|hkj
      · exact hα.wellOrder.linear.irrefl k hkα (eq ▸ hjk)
      · exact hα.wellOrder.linear.irrefl k hkα (hα.wellOrder.linear.trans k hkα j hjα k hkα hkj hjk)
    refine ⟨w,⟨he.1.input_mem_of_pairMember hwk,hrw,k,hwk,hm⟩,?_⟩
    rintro v ⟨hv,hrv,j,hvj,h⟩
    rcases hα.compare_eq_l Z.1 (he.1.output_mem_of_pairMember hvj) hkα with eq|hj|hj
    · subst j; exact he.2 v w k hvj hwk
    · exact False.elim (hm j hj v hvj hrv)
    · exact False.elim (h k hj w hwk hrw)
  obtainₛ f,hf,hread := ⟪r∈C ↦ y∈A | LeastResult_d(ω,B,T,d,z,o,σ,J,A,e,r,y)⟫ using I
  case unique =>
    intro r hr y y' hy hy'
    obtain ⟨w,_,hu⟩ := least r hr
    exact (hu y hy).trans (hu y' hy').symm
  case bound => exact fun _ _ _ h => h.1
  refine ⟨f,⟨hf,?_⟩⟩
  intro r r' y hry hr'y
  obtain ⟨hr,hy,hres,_⟩ := (hread r y).mp hry
  obtain ⟨hr',_,hres',_⟩ := (hread r' y).mp hr'y
  exact results_separate I Z hw hB hT hJ hd odd hD hne hσ.1 ((hC r).mp hr) ((hC r').mp hr')
    ((hC y).mp (hA y hy)).1 hres hres'


set_predicate LeastBlocking_d / leastblocking_m (ω T E J z o τ y i) in M using I :=
  ⟪i∈ω ∧ ∃ H∈T, Formula.satisfies_orderedPairMem_iff(H,i,E) ∧ Blocked_d(ω,J,z,o,τ,H,y) ∧
    ∀ j∈i, ∀ K∈T, Formula.satisfies_orderedPairMem_iff(K,j,E) → ¬ Blocked_d(ω,J,z,o,τ,K,y)⟫

theorem second_winner_injection (Z : M.Models ZF) {ω B T D C S J z o A W τ : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B) (hT : Fseq_space_d I ω ω T)
    (hS : Fseq_space_d I ω D S) (hC : M.IsFunctionSpace I C ω D)
    (hD : ∀ a, M.mem a D ↔ a=z ∨ a=o)
    (hJ : M.IsSetInjectionFromTo I J S ω) (hA : M.MemberSubset A C)
    (hz : M.mem z ω) (hτ : M.IsSetFunctionFromTo I τ T ω)
    (hW : ∀ x, M.mem x W ↔ M.mem x B ∧ PerfectPayoff_d I ω J z o A x)
    (hwin : ∀ x, M.mem x B → Gm_follows_d I false ω τ x → ¬ M.mem x W) :
    M.CardinalLessOrEqual I A ω := by
  obtain ⟨E,hE⟩ := gs_number_exists_l I Z hw hT
  have oω := hw.isOrdinal (ZF.modelsKP Z)
  have least y (hy : M.mem y A) : ∃ i, LeastBlocking_d I ω T E J z o τ y i ∧
      ∀ j, LeastBlocking_d I ω T E J z o τ y j → j=i := by
    obtain ⟨H,hH,hblock⟩ := second_winner_blocks I Z hw hB hT hz hτ hwin hW hy
    obtain ⟨i,hi,hHi⟩ := hE.function.1.2.2 H hH
    obtainₛ U,hU := ⟪j∈ω | ∃ K∈T, Formula.satisfies_orderedPairMem_iff(K,j,E) ∧
      Blocked_d(ω,J,z,o,τ,K,y)⟫ using I
    obtain ⟨k,hk,hmin⟩ := oω.least_eq_l Z.1 (fun j hj => ((hU j).mp hj).1)
      ⟨i,(hU i).mpr ⟨hi,H,hH,hHi,hblock⟩⟩
    obtain ⟨hkw,K,hK,hKk,hb⟩ := (hU k).mp hk
    have hm j (hjk : M.mem j k) V (hV : M.mem V T) (hVj : M.PairMember I V j E) :
        ¬ Blocked_d I ω J z o τ V y := by
      intro hVb
      have hjw := hE.function.1.output_mem_of_pairMember hVj
      rcases hmin j ((hU j).mpr ⟨hjw,V,hV,hVj,hVb⟩) with eq|hkj
      · exact oω.wellOrder.linear.irrefl k hkw (eq ▸ hjk)
      · exact oω.wellOrder.linear.irrefl k hkw (oω.wellOrder.linear.trans k hkw j hjw k hkw hkj hjk)
    refine ⟨k,⟨hkw,K,hK,hKk,hb,hm⟩,?_⟩
    rintro j ⟨hjw,V,hV,hVj,hVb,h⟩
    rcases oω.compare_eq_l Z.1 hjw hkw with eq|hjk|hkj
    · exact eq
    · exact False.elim (hm j hjk V hV hVj hVb)
    · exact False.elim (h k hkj K hK hKk hb)
  obtainₛ f,hf,hread := ⟪y∈A ↦ i∈ω | LeastBlocking_d(ω,T,E,J,z,o,τ,y,i)⟫ using I
  case unique =>
    intro y hy i j hi hj
    obtain ⟨k,_,hu⟩ := least y hy
    exact (hu i hi).trans (hu j hj).symm
  case bound => exact fun _ _ _ h => h.1
  refine ⟨f,⟨hf,?_⟩⟩
  intro y y' i hyi hy'i
  obtain ⟨hy,_,H,hH,hHi,hb,_⟩ := (hread y i).mp hyi
  obtain ⟨hy',_,K,hK,hKi,hb',_⟩ := (hread y' i).mp hy'i
  have eq := hE.function.2 H K i hHi hKi
  subst K
  exact blocked_unique I Z hw hB hT hS hC hD hJ hτ hH (hA y hy) (hA y' hy') hb hb'

/-- Full native ZF formalization of the determinacy fact used by Bahrke–Trang:
AD rules out an injection of Hartogs(ω) into Baire space. -/
theorem AD_no_uncountable_wellorderable_reals (Z : M.Models ZF) {ω B T lam : M.Domain}
    (hw : M.IsOmega ω) (hB : Baire_d I ω B)
    (hT : Fseq_space_d I ω ω T) (hlam : M.IsHartogsNumber I lam ω) (had : AD_d I) :
    ¬ M.CardinalLessOrEqual I lam B := by
  intro h
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨o,ho,how⟩ := hw.1.2 z hzw
  have hne : z≠o := fun eq => hz z (eq.symm ▸ ho.predecessor_mem)
  obtainₛ D,hD := ⟪{z,o}⟫
  obtain ⟨C,hC⟩ := ZF.exists_functionSpace Z I ω D
  obtain ⟨j,hj⟩ := baire_to_binary I Z hw hB hC hD hne
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := ZF.exists_compositionInjection Z I hf hj
  obtain ⟨A,hA⟩ := ZF.exists_range_of_setFunction Z I hg.1.1 hg.1.2.1
  have hAC : M.MemberSubset A C := fun y hy => by
    obtain ⟨i,hiy⟩ := (hA y).mp hy
    exact hg.1.output_mem_of_pairMember hiy
  have hgb : M.IsSetBijectionFromTo I g lam A := ⟨⟨⟨hg.1.1,hg.1.2.1,fun i hi => by
    obtain ⟨v,hv,hiv⟩ := hg.1.2.2 i hi
    exact ⟨v,(hA v).mpr ⟨i,hiv⟩,hiv⟩⟩,hg.2⟩,fun v hv => by
      obtain ⟨i,hiv⟩ := (hA v).mp hv
      exact ⟨i,hg.1.input_mem_of_pairMember hiv,hiv⟩⟩
  obtain ⟨e,he,_⟩ := ZF.exists_inverseBijectionWithPairs Z I hgb
  obtain ⟨S,hS⟩ := ZF.fseq_space_exists_l I Z hw D
  have hDω := ZF.exists_inclusionInjection Z I (fun a ha => ((hD a).mp ha).elim
    (fun e => e.symm ▸ hzw) (fun e => e.symm ▸ how))
  have hwcard := ZF.omega_cardinal_l I Z hw
  obtain ⟨J,hJ⟩ := ZF.fseq_bound_l I Z hw
    (show M.IsInfiniteCardinal I ω ω from ⟨hwcard,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) hDω hS
  obtainₛ W,hW := ⟪x∈B | PerfectPayoff_d(ω,J,z,o,A,x)⟫ using I
  rcases (ad_iff_l I Z.1 hB hT).mp had W (fun x hx => ((hW x).mp hx).1) with ⟨σ,hσ,hwin⟩|⟨τ,hτ,hwin⟩
  · obtain ⟨k,hk⟩ := first_winner_injection I Z hw hB hT hC hD hzw how hne hJ hAC hlam.1 he.1 hσ hW hwin
    obtain ⟨l,hl⟩ := ZF.exists_compositionInjection Z I hj hk
    have hBl := ZF.exists_compositionInjection Z I hl he.1
    exact ad_no_wellorder_baire I Z hw hB hT had hlam.1 hBl
  · obtain ⟨k,hk⟩ := second_winner_injection I Z hw hB hT hS hC hD hJ hAC hzw hτ hW hwin
    have hlamω := ZF.exists_compositionInjection Z I hgb.1 hk
    exact KP.mem_irrefl_d (ZF.modelsKP Z) lam ((hlam.2 lam hlam.1).mpr hlamω)

theorem BahrkeTrang_Q1 (Z : M.Models ZF) {ω κ R α : M.Domain}
    (hw : M.IsOmega ω) (had : AD_d I) (hκ : M.IsCardinal I κ)
    (hcf : M.IsCofinality I ω κ) (hα : M.IsOrdinal α) (hR : M.CardinalLessOrEqual I R α)
    (hsmall : ∀ x, M.mem x R → M.MemberSubset x κ ∧ M.Equinumerous I x κ) :
    ∃ Y, M.MemberSubset Y κ ∧ ∀ x, M.mem x R →
      ∃ U V, (∀ y, M.mem y U ↔ M.mem y x ∧ M.mem y Y) ∧
        (∀ y, M.mem y V ↔ M.mem y x ∧ ¬ M.mem y Y) ∧
        M.Equinumerous I U κ ∧ M.Equinumerous I V κ := by
  obtain ⟨ρ,hρ⟩ := hcf.2.1
  obtain ⟨B,hB⟩ := baire_exists_l I Z hw
  obtain ⟨T,hT⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtain ⟨lam,hlam⟩ := ZF.exists_hartogsNumber Z I ω
  have hno := AD_no_uncountable_wellorderable_reals I Z hw hB hT hlam had
  exact splitter_of_no_injection I Z hw hκ hρ hB hlam hno hα hR hsmall

theorem no_wellorderable_reaping (Z : M.Models ZF) {ω κ R α : M.Domain}
    (hw : M.IsOmega ω) (had : AD_d I) (hκ : M.IsCardinal I κ)
    (hcf : M.IsCofinality I ω κ) (hα : M.IsOrdinal α) (hR : M.CardinalLessOrEqual I R α)
    (hsmall : ∀ x, M.mem x R → M.MemberSubset x κ ∧ M.Equinumerous I x κ) :
    ¬ (∀ Y, M.MemberSubset Y κ → ∃ x, M.mem x R ∧
      ∃ U V, (∀ y, M.mem y U ↔ M.mem y x ∧ M.mem y Y) ∧
        (∀ y, M.mem y V ↔ M.mem y x ∧ ¬ M.mem y Y) ∧
        (M.CardinalLess I U κ ∨ M.CardinalLess I V κ)) := by
  intro hr
  obtain ⟨Y,hY,hSplit⟩ := BahrkeTrang_Q1 I Z hw had hκ hcf hα hR hsmall
  obtain ⟨x,hx,U,V,hU,hV,hsmallSide⟩ := hr Y hY
  obtain ⟨U',V',hU',hV',hu,hv⟩ := hSplit x hx
  have eu := Z.1.eq_of_same_members U U' (fun y => (hU y).trans (hU' y).symm)
  have ev := Z.1.eq_of_same_members V V' (fun y => (hV y).trans (hV' y).symm)
  subst U'; subst V'
  exact hsmallSide.elim (fun h => h.2 hu) (fun h => h.2 hv)

theorem models_zf_of_zfad (h : M.Models ZFAD) : M.Models ZF :=
  ⟨h.1,fun s hs => h.2 s (.zf hs)⟩

/-- The exact conclusion directly from the native first-order theory
ZF+AD, with the canonical interpreted ordered-pair convention. -/
theorem ZFAD_no_wellorderable_reaping (h : M.Models ZFAD) :
    let Z := models_zf_of_zfad h
    let J := InnerModel.kp_pair_l (ZF.modelsKP Z)
    ∀ ω κ R α, M.IsOmega ω → M.IsCardinal J κ →
      M.IsCofinality J ω κ → M.IsOrdinal α → M.CardinalLessOrEqual J R α →
      (∀ x, M.mem x R → M.MemberSubset x κ ∧ M.Equinumerous J x κ) →
      ¬ (∀ Y, M.MemberSubset Y κ → ∃ x, M.mem x R ∧
        ∃ U V, (∀ y, M.mem y U ↔ M.mem y x ∧ M.mem y Y) ∧
          (∀ y, M.mem y V ↔ M.mem y x ∧ ¬ M.mem y Y) ∧
          (M.CardinalLess J U κ ∨ M.CardinalLess J V κ)) := by
  let Z := models_zf_of_zfad h
  let J := InnerModel.kp_pair_l (ZF.modelsKP Z)
  have had : AD_d J := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (h.2 _ ZFAD.Axiom.ad)
  exact fun ω κ R α hw hκ hcf hα hR hsmall =>
    no_wellorderable_reaping J Z hw had hκ hcf hα hR hsmall

#print axioms BahrkeTrang.splitter_of_no_injection
#print axioms BahrkeTrang.AD_no_uncountable_wellorderable_reals
#print axioms BahrkeTrang.BahrkeTrang_Q1
#print axioms BahrkeTrang.no_wellorderable_reaping
#print axioms BahrkeTrang.ZFAD_no_wellorderable_reaping
end BahrkeTrang
