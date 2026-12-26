import Goldberg.Q52Uniformization
import Goldberg.Q52MeasureExistence

/-! The exact obstruction to obtaining cofinality-existential Łoś from
the HWO ultrapower. A family of individual ordinal-coded witnesses need
not have a wellorderable collecting set. If U concentrates on a fixed
short cofinality, such a collecting set is impossible. The results below
are statements in the original ZF model, not about arbitrary external
representatives in an ultrapower. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section LosChoice
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52CofIndex / q52CofIndex_m[𝒞] (e γ a i) in M using I :=
  ⟪∃ f, rd_entry0_sat_l(i,f,e) ∧ cofSeq(f,γ,a)⟫
set_predicate Q52LeastCofIndex / q52LeastCofIndex_m[𝒞] (e γ a i) in M using I :=
  ⟪Q52CofIndex(e,γ,a,i) ∧ ∀ j ∈ i, ¬ Q52CofIndex(e,γ,a,j)⟫
end LosChoice

private theorem pool_target_unique {f γ a a' : M.Domain}
    (cf : M.IsCofinalOrdinalSequence J f γ a)
    (cf' : M.IsCofinalOrdinalSequence J f γ a') :
    a = a' := by
  obtain ⟨R,rg,un⟩ := cf.isLimit.2.2
  obtain ⟨T,tg,un'⟩ := cf'.isLimit.2.2
  obtain rfl := z.1.eq_of_same_members R T (fun x => (rg x).trans (tg x).symm)
  exact z.1.eq_of_same_members a a' (fun x => (un x).trans (un' x).symm)

/-- From a wellorderable collecting set of cofinal sequences construct a
new actual collecting pool with exactly one witness per target. The
uniformizing index is an internal least-ordinal graph. -/
theorem wellordered_pool_singleton_fibers {γ S P τ e : M.Domain}
    (ord : M.IsOrdinal τ) (eb : M.IsSetBijectionFromTo J e τ P)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) :
    ∃ Q, (∀ a, M.mem a S → ∃ f, M.mem f Q ∧ M.IsCofinalOrdinalSequence J f γ a) ∧
      (∀ a f g, M.mem f Q → M.mem g Q → M.IsCofinalOrdinalSequence J f γ a →
        M.IsCofinalOrdinalSequence J g γ a → f = g) := by
  have least (a : M.Domain) (as_ : M.mem a S) : ∃ i, M.mem i τ ∧ Q52LeastCofIndex J e γ a i := by
    obtain ⟨f,fp,cf⟩ := hit a as_
    obtain ⟨i,iτ,if_⟩ := eb.2 f fp
    obtainₛ A,hA := ⟪i ∈ τ | Q52CofIndex(e,γ,a,i)⟫ using J
    obtain ⟨k,ka,least⟩ := ord.least_eq_l z.1 (fun i ia => ((hA i).mp ia).1)
      ⟨i,(hA i).mpr ⟨iτ,f,if_,cf⟩⟩
    have kτ := ((hA k).mp ka).1
    exact ⟨k,kτ,((hA k).mp ka).2,fun j jk r => by
      rcases least j ((hA j).mpr ⟨ord.transitive k kτ j jk,r⟩) with eq | kj
      · exact KP.mem_irrefl_d (ZF.modelsKP z) k (eq ▸ jk)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) k ((ord.mem kτ).transitive j jk _ kj)⟩
  obtainₛ h,hf,hr := ⟪a ∈ S ↦ i ∈ τ | Q52LeastCofIndex(e,γ,a,i)⟫ using J
  case unique =>
    intro a _ i j li lj
    obtain ⟨f,if_,_⟩ := li.1
    obtain ⟨g,jg,_⟩ := lj.1
    rcases ord.compare_eq_l z.1 (eb.1.1.input_mem_of_pairMember if_) (eb.1.1.input_mem_of_pairMember jg) with eq | lt | gt
    · exact eq
    · exact (lj.2 i lt li.1).elim
    · exact (li.2 j gt lj.1).elim
  case bound =>
    intro a i _ li
    obtain ⟨f,if_,_⟩ := li.1
    exact eb.1.1.input_mem_of_pairMember if_
  obtainₛ Q,hQ := ⟪f ∈ P | ∃ a ∈ S, ∃ i, rd_entry0_sat_l(a,i,h) ∧ rd_entry0_sat_l(i,f,e)⟫
  refine ⟨Q,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,ai⟩ := hf.2.2 a ha
    obtain ⟨f,if_,cf⟩ := ((hr a i).mp ai).2.1
    exact ⟨f,(hQ f).mpr ⟨eb.1.1.output_mem_of_pairMember if_,a,ha,i,ai,if_⟩,cf⟩
  · intro a f g fq gq cf cg
    obtain ⟨_,a',_,i,a'i,if_⟩ := (hQ f).mp fq
    obtain ⟨_,a'',_,j,a''j,jg⟩ := (hQ g).mp gq
    obtain ⟨f',if',cf'⟩ := ((hr a' i).mp a'i).2.1
    obtain ⟨g',jg',cg'⟩ := ((hr a'' j).mp a''j).2.1
    obtain rfl := eb.1.1.1.2 i f f' if_ if'
    obtain rfl := eb.1.1.1.2 j g g' jg jg'
    obtain rfl := pool_target_unique z cf cf'
    obtain rfl := pool_target_unique z cg cg'
    obtain rfl := hf.1.2 a i j a'i a''j
    exact eb.1.1.1.2 i f g if_ jg

/-- A collecting set of *all* the required local cofinality witnesses on
any measure-one subset cannot be wellordered. Thus the fact that every
individual witness is hereditarily wellorderable does not permit moving
the existential assertion into one HWO collection. -/
theorem no_wellordered_cofinal_collection {δ U S P γ τ e : M.Domain}
    (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (SU : M.mem S U) (short : M.mem γ δ) (smaller : ∀ a, M.mem a S → M.mem γ a)
    (ord : M.IsOrdinal τ) (eb : M.IsSetBijectionFromTo J e τ P)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) : False := by
  obtain ⟨Q,hitQ,one⟩ := wellordered_pool_singleton_fibers z ord eb hit
  obtain ⟨X,XU,xs,onto⟩ := pool_local_onto z reg normal ultra uniform SU short smaller hitQ
  obtain ⟨a,ax⟩ := ultra.2.1 X XU
  obtain ⟨L,loc,g,gg,go⟩ := onto a ax
  obtain ⟨f,_,cf⟩ := hitQ a (xs a ax)
  obtain ⟨b,ba⟩ := cf.isLimitOrdinal.2.1
  obtain ⟨c,ca,bc⟩ := cf.isLimitOrdinal.2.2 b ba
  obtain ⟨v,vL,vb⟩ := go b ba
  obtain ⟨w,wL,wc⟩ := go c ca
  obtain ⟨vq,cv⟩ := (loc v).mp vL
  obtain ⟨wq,cw⟩ := (loc w).mp wL
  obtain rfl := one a v w vq wq cv cw
  exact KP.mem_irrefl_d (ZF.modelsKP z) c (gg.1.2 v b c vb wc ▸ bc)

section PoolRegular
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52PoolSingular / q52PoolSingular_m[𝒞] (P a γ) in M using I :=
  ⟪γ ∈ a ∧ ∃ f ∈ P, cofSeq(f,γ,a)⟫
end PoolRegular

/-- Normality already sees regularity relative to EVERY fixed internally
wellorderable family of ordinal cofinal sequences. No cofinality correctness
of an inner model is used. Applied to all ordinal graphs below delta in a
single ZFC inner model, it explains why the bad case must consist of
ordinals regular in that inner model but singular in the universe.
The cofinality test here can vary with the ordinal; no common length
assumption on the wellorderable family is required. -/
theorem normal_ultra_sees_wellordered_pool_regular {δ U P τ e : M.Domain}
    (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (ord : M.IsOrdinal τ) (eb : M.IsSetBijectionFromTo J e τ P) :
    ∃ R, M.mem R U ∧
      ∀ a, M.mem a R ↔ M.mem a δ ∧ ¬ ∃ γ, Q52PoolSingular J P a γ := by
  obtainₛ R,hR := ⟪a ∈ δ | ¬ ∃ γ, Q52PoolSingular(P,a,γ)⟫ using J
  refine ⟨R,?_,hR⟩
  obtainₛ Pow,pow := ⟪𝒫(δ)⟫
  obtainₛ H,hH := ⟪a ∈ δ | a ∉ R⟫
  rcases maximal_decides_d (ZF.modelsKP z) pow ultra (fun a ar => ((hR a).mp ar).1) hH with RU | HU
  · exact RU
  let φ : BinarySchema 1 := ⟨closedₛ q52PoolSingular_m kpair_convention_l (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => P⟩ : Env M 0).push P
  have sat a γ : φ.denote ρ a γ ↔ Q52PoolSingular J P a γ :=
    readₛ q52PoolSingular_sat_l J z.1 ..
  obtain ⟨f,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ (X := H) reg.1.1 (fun a ha => by
    have ex : ∃ γ, Q52PoolSingular J P a γ :=
      Classical.byContradiction (fun hn => ((hH a).mp ha).2 ((hR a).mpr ⟨((hH a).mp ha).1,hn⟩))
    obtain ⟨γ,h⟩ := ex
    exact ⟨γ,reg.1.1.transitive a ((hH a).mp ha).1 γ h.1,(sat a γ).mpr h⟩)
  obtain ⟨γ,S,γδ,SU,sr⟩ := normal H f HU (fn0_function_l (ZF.modelsKP z) ff)
    (fun a γ _ aγ => ((sat a γ).mp (fr a γ aγ).2.2).1)
  have hs a (sa : M.mem a S) := (sat a γ).mp (fr a γ (sr a sa).2).2.2
  exact (no_wellordered_cofinal_collection z reg normal ultra uniform SU γδ
    (fun a sa => (hs a sa).1) ord eb (fun a sa => (hs a sa).2)).elim

section FamilyRegular
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate Q52GoodRow / q52GoodRow_m[𝒞] (δ p i A) in M using I :=
  ⟪∃ P, rd_entry0_sat_l(i,P,p) ∧ ∀ a,
    a ∈ A ↔ a ∈ δ ∧ ¬ ∃ γ, Q52PoolSingular(P,a,γ)⟫
end FamilyRegular
set_predicate Q52PullSubset / q52PullSubset_m (I g B C) in M :=
  ⟪∀ i, i ∈ C ↔ i ∈ I ∧ ∃ A, rd_entry0_sat_l(i,A,g) ∧ A ∈ B⟫

private theorem small_range_powerset {I g A P Q δ : M.Domain}
    (hI : M.IsPowerSetOf P I) (hA : M.IsPowerSetOf Q A)
    (small : ¬ M.CardinalLessOrEqual J δ P)
    (ran : M.IsRangeOf J A g)
    (gg : M.IsSetFunctionFromTo J g I A) : ¬ M.CardinalLessOrEqual J δ Q := by
  intro large
  obtainₛ f,ff,fr := ⟪B ∈ Q ↦ C ∈ P | Q52PullSubset(I,g,B,C)⟫
  · intro B _
    obtainₛ C,hC := ⟪i ∈ I | ∃ A, rd_entry0_sat_l(i,A,g) ∧ A ∈ B⟫
    exact ⟨C,hC⟩
  · intro B _ C D hC hD
    exact z.1.eq_of_same_members C D (fun i => (hC i).trans (hD i).symm)
  · intro B C _ hC
    exact (hI C).mpr fun i ic => ((hC i).mp ic).1
  have inj : M.IsSetInjectionFromTo J f Q P := by
    refine ⟨ff,?_⟩
    intro B D C BC DC
    have hB := ((fr B C).mp BC).2
    have hD := ((fr D C).mp DC).2
    apply z.1.eq_of_same_members
    intro a
    constructor
    · intro ab
      have aA := (hA B).mp (ff.input_mem_of_pairMember BC) a ab
      obtain ⟨i,ia⟩ := (ran a).mp aA
      obtain ⟨_,b,ib,bd⟩ := (hD i).mp ((hB i).mpr ⟨gg.input_mem_of_pairMember ia,a,ia,ab⟩)
      exact (gg.1.2 i a b ia ib).symm ▸ bd
    · intro ad
      have aA := (hA D).mp (ff.input_mem_of_pairMember DC) a ad
      obtain ⟨i,ia⟩ := (ran a).mp aA
      obtain ⟨_,b,ib,bb⟩ := (hB i).mp ((hD i).mpr ⟨gg.input_mem_of_pairMember ia,a,ia,ad⟩)
      exact (gg.1.2 i a b ia ib).symm ▸ bb
  obtain ⟨d,dd⟩ := large
  exact small (ZF.exists_compositionInjection z J dd inj)

/-- One ordinary normal measure sees simultaneous relative regularity for
every member of a whole internally indexed family of wellorderable pools.
The index I itself need NOT be wellorderable. No uniform enumeration of the
individual pools is an input. This is relevant to the family of L[A] models
with A ranging over ordinal codes in any fixed bounded rank. -/
theorem normal_ultra_sees_small_family_regular {δ U I P p P₀ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (normal : OrdNormal z δ U)
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (big : M.IsPowerSetOf P I) (small : ¬ M.CardinalLessOrEqual J δ P)
    (family : M.IsSetFunctionFromTo J p I P₀)
    (wo : ∀ i B, M.mem i I → M.PairMember J i B p →
      ∃ τ e, M.IsOrdinal τ ∧ M.IsSetBijectionFromTo J e τ B) :
    ∃ X, M.mem X U ∧ ∀ a, M.mem a X → ∀ i B, M.mem i I →
      M.PairMember J i B p → ¬ ∃ γ, Q52PoolSingular J B a γ := by
  obtainₛ (point) g,gg,gr := ⟪i ∈ I ↦ A ∈ U | Q52GoodRow(δ,p,i,A)⟫ using J
  case value =>
    intro i hi
    obtain ⟨B,_,ib⟩ := family.2.2 i hi
    obtain ⟨τ,e,ord,eb⟩ := wo i B hi ib
    obtain ⟨A,AU,ar⟩ := normal_ultra_sees_wellordered_pool_regular z reg normal ultra uniform ord eb
    refine ⟨A,AU,⟨B,ib,ar⟩,?_⟩
    intro A' h
    obtain ⟨B',ib',ar'⟩ := h
    obtain rfl := family.1.2 i B B' ib ib'
    exact z.1.eq_of_same_members A A' (fun a => (ar a).trans (ar' a).symm)
  obtainₛ S,hs := ⟪ranₛ(g)⟫ via gg
  obtainₛ Pow,pow := ⟪𝒫(S)⟫
  have hS : M.MemberSubset S U := fun B bs => by
    obtain ⟨i,ib⟩ := (hs B).mp bs
    exact gg.output_mem_of_pairMember ib
  have gs : M.IsSetFunctionFromTo J g I S := by
    refine ⟨gg.1,gg.2.1,?_⟩
    intro i hi
    obtain ⟨B,_,ib⟩ := gg.2.2 i hi
    exact ⟨B,(hs B).mpr ⟨i,ib⟩,ib⟩
  have complete := normal_ultra_complete z reg ultra normal
    (normal_uniform_ultra_contains_clubs z reg ultra normal uniform)
  obtain ⟨X,XU,sub⟩ := ordinal_filter_small_family_intersection z reg.1.1 reg.1.1 ultra.1 complete hS pow
    (small_range_powerset z big pow small hs gs)
  refine ⟨X,XU,?_⟩
  intro a ax i B hi ib
  obtain ⟨A,_,iA⟩ := gg.2.2 i hi
  obtain ⟨B',ib',ar'⟩ := ((gr i A).mp iA).2
  obtain rfl := family.1.2 i B B' ib ib'
  exact ((ar' a).mp (sub A ((hs A).mpr ⟨i,iA⟩) a ax)).2

end Goldberg.Internal

#print axioms Goldberg.Internal.wellordered_pool_singleton_fibers
#print axioms Goldberg.Internal.no_wellordered_cofinal_collection

#print axioms Goldberg.Internal.normal_ultra_sees_wellordered_pool_regular

#print axioms Goldberg.Internal.normal_ultra_sees_small_family_regular

