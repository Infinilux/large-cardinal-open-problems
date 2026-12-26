import Goldberg.MahloNormalMeasure
import Goldberg.ScottFromBerkeley

/-! An obstruction to short *local* witness pools in the normal-measure
route to Goldberg Question 5.2. Everything, including the pool, is in
the original ZF model. No uniform choice of witnesses is assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section PoolDefinitions
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate PoolValue / poolValue_m[𝒞] (P γ a i v) in M using I :=
  ⟪∃ f ∈ P, cofSeq(f,γ,a) ∧ rd_entry0_sat_l(i,v,f)⟫
set_predicate PoolVisible / poolVisible_m[𝒞] (U S P γ i v) in M using I :=
  ⟪∃ A ∈ U, ∀ a ∈ A, a ∈ S ∧ PoolValue(P,γ,a,i,v)⟫
set_predicate PoolAboveIndex / poolAboveIndex_m[𝒞] (P γ b a i) in M using I :=
  ⟪i ∈ γ ∧ ∃ v ∈ a, b ∈ v ∧ PoolValue(P,γ,a,i,v)⟫
set_predicate PoolAboveValue / poolAboveValue_m[𝒞] (P γ b i a v) in M using I :=
  ⟪v ∈ a ∧ b ∈ v ∧ PoolValue(P,γ,a,i,v)⟫
set_predicate PoolColBound / poolColBound_m[𝒞] (U S P γ δ i b) in M using I :=
  ⟪∀ v ∈ δ, PoolVisible(U,S,P,γ,i,v) → b ∉ v⟫
set_predicate PoolBadAt / poolBadAt_m[𝒞] (P γ B i a v) in M using I :=
  ⟪v ∈ a ∧ v ∈ B ∧ ¬PoolValue(P,γ,a,i,v)⟫
end PoolDefinitions

private theorem press_pool_rule {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    {δ U S : M.Domain} (ord : M.IsOrdinal δ) (normal : OrdNormal z δ U)
    (SU : M.mem S U) (total : ∀ a, M.mem a S → ∃ b, M.mem b δ ∧ φ.denote ρ a b)
    (small : ∀ a b, M.mem a S → M.mem b δ → φ.denote ρ a b → M.mem b a) :
    ∃ b A, M.mem b δ ∧ M.mem A U ∧ ∀ a, M.mem a A → M.mem a S ∧ φ.denote ρ a b := by
  obtain ⟨f,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ ord total
  obtain ⟨b,A,bδ,AU,read⟩ := normal S f SU (fn0_function_l (ZF.modelsKP z) ff)
    (fun a b ha ab => small a b ha (fr a b ab).2.1 (fr a b ab).2.2)
  exact ⟨b,A,bδ,AU,fun a ha => ⟨(read a ha).1,(fr a b (read a ha).2).2.2⟩⟩

private theorem pool_column_above {δ U S P γ : M.Domain}
    (ord : M.IsOrdinal δ) (normal : OrdNormal z δ U)
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (SU : M.mem S U) (short : M.mem γ δ) (smaller : ∀ a, M.mem a S → M.mem γ a)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a)
    {b : M.Domain} (bδ : M.mem b δ) :
    ∃ i v, M.mem i γ ∧ M.mem v δ ∧ M.mem b v ∧ PoolVisible J U S P γ i v := by
  obtainₛ T,hT := ⟪a ∈ δ | b ∈ a⟫
  obtain ⟨A,AU,as_,at_⟩ := ultra.1.2.2.2 S T SU (tail_large_of_uniform z ultra uniform bδ hT)
  let φ : BinarySchema 3 := ⟨closedₛ poolAboveIndex_m kpair_convention_l (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := (((⟨Fin.elim0, fun _ => P⟩ : Env M 0).push P).push γ).push b
  have sat a i : φ.denote ρ a i ↔ PoolAboveIndex J P γ b a i := readₛ poolAboveIndex_sat_l J z.1 ..
  obtain ⟨i,X,_,XU,ix⟩ := press_pool_rule z φ ρ ord normal AU (fun a ha => by
    obtain ⟨f,hf,cf⟩ := hit a (as_ a ha)
    obtain ⟨R,rg,un⟩ := cf.isLimit.2.2
    obtain ⟨v,vr,bv⟩ := (un b).mp (((hT a).mp (at_ a ha)).2)
    obtain ⟨i,iv⟩ := (rg v).mp vr
    have hi := (cf.isIncreasing.1.1.2.2 i).mpr ⟨v,iv⟩
    exact ⟨i,ord.transitive γ short i hi,(sat a i).mpr ⟨hi,v,cf.value_mem hi iv,bv,f,hf,cf,iv⟩⟩)
    (fun a i ha _ h => (ord.mem (ultra.1.1 S SU a (as_ a ha))).transitive γ
      (smaller a (as_ a ha)) i ((sat a i).mp h).1)
  obtain ⟨a₀,a₀X⟩ := ultra.2.1 X XU
  have hi := ((sat a₀ i).mp (ix a₀ a₀X).2).1
  let ψ : BinarySchema 4 := ⟨closedₛ poolAboveValue_m kpair_convention_l (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let σ : Env M 4 := ρ.push i
  have sat' a v : ψ.denote σ a v ↔ PoolAboveValue J P γ b i a v := readₛ poolAboveValue_sat_l J z.1 ..
  obtain ⟨v,Y,vδ,YU,vy⟩ := press_pool_rule z ψ σ ord normal XU (fun a ha => by
    obtain ⟨_,v,va,bv,pv⟩ := (sat a i).mp (ix a ha).2
    exact ⟨v,ord.transitive a (ultra.1.1 X XU a ha) v va,(sat' a v).mpr ⟨va,bv,pv⟩⟩)
    (fun a v _ _ h => ((sat' a v).mp h).1)
  obtain ⟨a₁,a₁Y⟩ := ultra.2.1 Y YU
  exact ⟨i,v,hi,vδ,((sat' a₁ v).mp (vy a₁ a₁Y).2).2.1,Y,YU,fun a ha =>
    ⟨as_ a (ix a (vy a ha).1).1,((sat' a v).mp (vy a ha).2).2.2⟩⟩

/-- One fixed coordinate of the hitting pool takes unboundedly many distinct
values each on a measure-one set. Unlike a uniformization this never chooses
a sequence per singular point. -/
theorem pool_unbounded_visible_column {δ U S P γ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (normal : OrdNormal z δ U)
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (SU : M.mem S U) (short : M.mem γ δ) (smaller : ∀ a, M.mem a S → M.mem γ a)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) :
    ∃ i, M.mem i γ ∧ ∀ b, M.mem b δ → ∃ v, M.mem v δ ∧ M.mem b v ∧
      PoolVisible J U S P γ i v := by
  classical
  apply Classical.byContradiction  
  intro fail
  let φ : BinarySchema 5 := ⟨closedₛ poolColBound_m kpair_convention_l (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 5 := (((((⟨Fin.elim0, fun _ => U⟩ : Env M 0).push U).push S).push P).push γ).push δ
  have sat i b : φ.denote ρ i b ↔ PoolColBound J U S P γ δ i b := readₛ poolColBound_sat_l J z.1 ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ (X := γ) reg.1.1 (fun i hi => by
    apply Classical.byContradiction    
    intro hn
    apply fail
    refine ⟨i,hi,fun b hb => ?_⟩
    apply Classical.byContradiction    
    intro hv
    apply hn
    exact ⟨b,hb,(sat i b).mpr (fun v vδ pv bv => hv ⟨v,vδ,bv,pv⟩)⟩)
  have fn := fn0_function_l (ZF.modelsKP z) ff
  obtain ⟨b,bδ,below⟩ := ZF.ord_range_bound_l J z reg short (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  obtain ⟨i,v,hi,vδ,bv,pv⟩ := pool_column_above z reg.1.1 normal ultra uniform SU short smaller hit bδ
  obtain ⟨w,_,iw⟩ := fn.2.2 i hi
  exact (sat i w).mp (fr i w iw).2.2 v vδ pv ((reg.1.1.mem vδ).transitive b bv w (below.output_mem_of_pairMember iw))

private theorem pool_diagonal_capture {δ U S P γ B i : M.Domain}
    (ord : M.IsOrdinal δ) (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (SU : M.mem S U) (visible : ∀ v, M.mem v B → PoolVisible J U S P γ i v) :
    ∃ X, M.mem X U ∧ M.MemberSubset X S ∧
      ∀ a v, M.mem a X → M.mem v a → M.mem v B → PoolValue J P γ a i v := by
  classical
  obtainₛ G,hG := ⟪a ∈ S | ∀ v ∈ a, v ∈ B → PoolValue(P,γ,a,i,v)⟫ using J
  obtainₛ Pow,pow := ⟪𝒫(δ)⟫
  obtainₛ H,hH := ⟪a ∈ δ | a ∉ G⟫
  rcases maximal_decides_d (ZF.modelsKP z) pow ultra
    (fun a h => ultra.1.1 S SU a ((hG a).mp h).1) hH with GU | HU
  · exact ⟨G,GU,fun a h => ((hG a).mp h).1,fun a v h => ((hG a).mp h).2 v⟩
  obtain ⟨A,AU,as_,ah⟩ := ultra.1.2.2.2 S H SU HU
  let φ : BinarySchema 4 := ⟨closedₛ poolBadAt_m kpair_convention_l (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ((((⟨Fin.elim0, fun _ => P⟩ : Env M 0).push P).push γ).push B).push i
  have sat a v : φ.denote ρ a v ↔ PoolBadAt J P γ B i a v := readₛ poolBadAt_sat_l J z.1 ..
  obtain ⟨v,Y,_,YU,vy⟩ := press_pool_rule z φ ρ ord normal AU (fun a ha => by
    apply Classical.byContradiction
    intro hn
    exact ((hH a).mp (ah a ha)).2 ((hG a).mpr ⟨as_ a ha,fun v va vB => by
      apply Classical.byContradiction
      intro miss
      exact hn ⟨v,ord.transitive a (ultra.1.1 A AU a ha) v va,(sat a v).mpr ⟨va,vB,miss⟩⟩⟩))
    (fun a v _ _ h => ((sat a v).mp h).1)
  obtain ⟨a₀,aY⟩ := ultra.2.1 Y YU
  obtain ⟨K,KU,kr⟩ := visible v ((sat a₀ v).mp (vy a₀ aY).2).2.1
  obtain ⟨L,LU,ly,lk⟩ := ultra.1.2.2.2 Y K YU KU
  obtain ⟨a,al⟩ := ultra.2.1 L LU
  exact (((sat a v).mp (vy a (ly a al)).2).2.2 (kr a (lk a al)).2).elim

private theorem ordinal_enum_of_unbounded {δ B : M.Domain}
    (reg : M.IsRegularCardinal J δ) (sub : M.MemberSubset B δ)
    (unbd : ∀ b, M.mem b δ → ∃ v, M.mem v B ∧ M.mem b v) :
    ∃ e, M.IsSetBijectionFromTo J e δ B := by
  obtain ⟨τ,r,rk⟩ := or_subset_rank_l J z reg.1.1 sub
  obtain ⟨e,eb,_⟩ := ZF.exists_inverseBijectionWithPairs z J rk.2.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rk.1 reg.1.1 with eq | lt | gt
  · exact ⟨e,eq ▸ eb⟩
  · have fe := eb.1.1.mono_target_l J sub
    obtain ⟨b,bδ,bd⟩ := ZF.ord_range_bound_l J z reg lt (ZF.exists_inclusionInjection z J (fun _ h => h)) fe
    obtain ⟨v,vB,bv⟩ := unbd b bδ
    obtain ⟨k,_,kv⟩ := eb.2 v vB
    exact (KP.mem_irrefl_d (ZF.modelsKP z) b ((reg.1.1.mem bδ).transitive v (bd.output_mem_of_pairMember kv) b bv)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) δ ((or_subset_rank_below_l J z reg.1.1 sub rk).2 δ gt)).elim

set_predicate Q52FailClosed / q52FailClosed_m (e a b) in M :=
  ⟪b ∈ a ∧ ∃ v, rd_entry0_sat_l(b,v,e) ∧ v ∉ a⟫

private theorem pool_enum_closed {δ U e : M.Domain}
    (ord : M.IsOrdinal δ) (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (fe : M.IsSetFunctionFromTo J e δ δ) :
    ∃ K, M.mem K U ∧ ∀ a b v, M.mem a K → M.mem b a → M.PairMember J b v e → M.mem v a := by
  classical
  obtainₛ G,hG := ⟪a ∈ δ | ∀ b ∈ a, ∀ v, rd_entry0_sat_l(b,v,e) → v ∈ a⟫
  obtainₛ Pow,pow := ⟪𝒫(δ)⟫
  obtainₛ H,hH := ⟪a ∈ δ | a ∉ G⟫
  rcases maximal_decides_d (ZF.modelsKP z) pow ultra (fun a h => ((hG a).mp h).1) hH with GU | HU
  · exact ⟨G,GU,fun a b v ag ba bv => ((hG a).mp ag).2 b ba v bv⟩
  let φ : BinarySchema 1 := ⟨closedₛ q52FailClosed_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => e⟩ : Env M 0).push e
  have sat a b : φ.denote ρ a b ↔ Q52FailClosed e a b := readₛ q52FailClosed_sat_l z.1 ..
  obtain ⟨b,A,bδ,AU,ar⟩ := press_pool_rule z φ ρ ord normal HU (fun a ha => by
    apply Classical.byContradiction
    intro hn
    exact ((hH a).mp ha).2 ((hG a).mpr ⟨((hH a).mp ha).1,fun b ba v bv => by
      apply Classical.byContradiction
      intro miss
      exact hn ⟨b,ord.transitive a ((hH a).mp ha).1 b ba,(sat a b).mpr ⟨ba,v,bv,miss⟩⟩⟩))
    (fun a b _ _ h => ((sat a b).mp h).1)
  obtain ⟨v,vδ,bv⟩ := fe.2.2 b bδ
  obtain ⟨a,aa,va⟩ := uniform A v AU vδ
  obtain ⟨_,w,bw,wa⟩ := (sat a b).mp (ar a aa).2
  exact (wa ((fe.1.2 b v w bv bw) ▸ va)).elim

/-- There is a SINGLE coordinate i and an actual internal injection (the
enumeration e of B) working simultaneously for measure-one many a. Every one
of the distinct e(b), b<a, occurs as f(i) on some local witness in the pool.
This is a lower bound on the local sections, not a proof that they are small
or that a regular ordinal belongs to S. -/
theorem pool_uniform_large_coordinate {δ U S P γ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (normal : OrdNormal z δ U)
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (SU : M.mem S U) (short : M.mem γ δ) (smaller : ∀ a, M.mem a S → M.mem γ a)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) :
    ∃ i B e X, M.mem i γ ∧ M.MemberSubset B δ ∧ M.IsSetBijectionFromTo J e δ B ∧
      M.mem X U ∧ M.MemberSubset X S ∧ ∀ a b, M.mem a X → M.mem b a →
      ∃ v, M.PairMember J b v e ∧ M.mem v a ∧ PoolValue J P γ a i v := by
  obtain ⟨i,iγ,unbd⟩ := pool_unbounded_visible_column z reg normal ultra uniform SU short smaller hit
  obtainₛ B,hB := ⟪v ∈ δ | PoolVisible(U,S,P,γ,i,v)⟫ using J
  have sub : M.MemberSubset B δ := fun v h => ((hB v).mp h).1
  obtain ⟨e,eb⟩ := ordinal_enum_of_unbounded z reg sub (fun b hb => by
    obtain ⟨v,vδ,bv,pv⟩ := unbd b hb
    exact ⟨v,(hB v).mpr ⟨vδ,pv⟩,bv⟩)
  obtain ⟨A,AU,as_,ar⟩ := pool_diagonal_capture z reg.1.1 normal ultra SU
    (fun v h => ((hB v).mp h).2)
  obtain ⟨K,KU,kr⟩ := pool_enum_closed z reg.1.1 normal ultra uniform (eb.1.1.mono_target_l J sub)
  obtain ⟨X,XU,xa,xk⟩ := ultra.1.2.2.2 A K AU KU
  refine ⟨i,B,e,X,iγ,sub,eb,XU,fun a h => as_ a (xa a h),?_⟩
  intro a b ax ba
  obtain ⟨v,vB,bv⟩ := eb.1.1.2.2 b (reg.1.1.transitive a (ultra.1.1 X XU a ax) b ba)
  have va := kr a b v (xk a ax) ba bv
  exact ⟨v,bv,va,ar a v (xa a ax) va vB⟩

set_predicate PoolIndexRead / poolIndexRead_m (e i f b) in M :=
  ⟪∃ v, rd_entry0_sat_l(i,v,f) ∧ rd_entry0_sat_l(b,v,e)⟫

/-- The lower bound is a genuine internal surjection of the *local* pool,
not just a cardinality statement made outside the model of ZF. -/
theorem pool_local_onto {δ U S P γ : M.Domain}
    (reg : M.IsRegularCardinal J δ) (normal : OrdNormal z δ U)
    (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (SU : M.mem S U) (short : M.mem γ δ) (smaller : ∀ a, M.mem a S → M.mem γ a)
    (hit : ∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) :
    ∃ X, M.mem X U ∧ M.MemberSubset X S ∧ ∀ a, M.mem a X → ∃ L,
      (∀ f, M.mem f L ↔ M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) ∧ ModelOnto z L a := by
  classical
  obtain ⟨i,B,e,X,_,_,eb,XU,xs,rich⟩ := pool_uniform_large_coordinate z reg normal ultra uniform SU short smaller hit
  refine ⟨X,XU,xs,?_⟩
  intro a ax
  obtainₛ L,hL := ⟪f ∈ P | cofSeq(f,γ,a)⟫ using J
  have one (f b c : M.Domain) (hf : M.mem f L) (rb : PoolIndexRead e i f b)
      (rc : PoolIndexRead e i f c) : b = c := by
    obtain ⟨v,iv,bv⟩ := rb
    obtain ⟨w,iw,cw⟩ := rc
    have cf := ((hL f).mp hf).2
    obtain rfl := cf.isIncreasing.1.1.2.1.2 i v w iv iw
    exact eb.1.2 b c v bv cw
  obtainₛ G,gg,gr := ⟪f ∈ L ↦ b ∈ a | (b ∈ a ∧ PoolIndexRead(e,i,f,b)) ∨
    (b = γ ∧ ¬∃ c ∈ a, PoolIndexRead(e,i,f,c))⟫
  · intro f _
    by_cases ex : ∃ b, M.mem b a ∧ PoolIndexRead e i f b
    · obtain ⟨b,hb,ok⟩ := ex
      exact ⟨b,.inl ⟨hb,ok⟩⟩
    · exact ⟨γ,.inr ⟨rfl,ex⟩⟩
  · intro f hf b c hb hc
    rcases hb with ⟨ba,rb⟩ | ⟨rfl,no⟩ <;> rcases hc with ⟨ca,rc⟩ | ⟨rfl,no'⟩
    · exact one f b c hf rb rc
    · exact (no' ⟨b,ba,rb⟩).elim
    · exact (no ⟨c,ca,rc⟩).elim
    · rfl
  · intro f b _ hb
    rcases hb with ⟨ba,_⟩ | ⟨rfl,_⟩
    · exact ba
    · exact smaller a (xs a ax)
  refine ⟨L,hL,G,gg,?_⟩
  intro b ba
  obtain ⟨v,bv,_,f,fp,cf,iv⟩ := rich a b ax ba
  have fL := (hL f).mpr ⟨fp,cf⟩
  exact ⟨f,fL,(gr f b).mpr ⟨fL,.inl ⟨ba,v,iv,bv⟩⟩⟩

/-- Choice-free concentration criterion. A small local pool is required
only somewhere in every measure-one subset of the homogeneous singular
set, and no choice function or common ordinal bound for the rows is an
input. Rank Berkeley alone has NOT been shown to yield this hypothesis. -/
theorem regulars_large_of_thin_local_pools {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (normal : OrdNormal z δ U) (ultra : Maximal_d (ℳ := M) δ U)
    (uniform : ∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a)
    (thin : ∀ γ S, M.mem γ δ → M.mem S U →
      (∀ a, M.mem a S → M.mem γ a ∧ M.IsCofinality J γ a) →
      ∃ P, (∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) ∧
        ∀ X, M.mem X U → M.MemberSubset X S → ∃ a L, M.mem a X ∧
          (∀ f, M.mem f L ↔ M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) ∧ ¬ModelOnto z L a) :
    ∃ R, M.mem R U ∧ ∀ a, M.mem a R ↔ M.mem a δ ∧ M.IsRegularCardinal J a := by
  obtainₛ R,hR := ⟪a ∈ δ | Formula.satisfies_isRegularCardinal_iff(a)⟫ using J
  refine ⟨R,?_,hR⟩
  obtainₛ Pow,pow := ⟪𝒫(δ)⟫
  obtainₛ H,hH := ⟪a ∈ δ | a ∉ R⟫
  rcases maximal_decides_d (ZF.modelsKP z) pow ultra (fun a h => ((hR a).mp h).1) hH with RU | HU
  · exact RU
  obtain ⟨T,tc,_⟩ := oc_tail_club_l (ZF.modelsKP z) reg.isLimitOrdinal wδ
  obtain ⟨L,lc,_,lim⟩ := club_accumulation z hw wδ reg tc
  have inU := normal_uniform_ultra_contains_clubs z reg ultra normal uniform
  obtain ⟨A,AU,ah,al⟩ := ultra.1.2.2.2 H L HU (inU L lc)
  have small {a c : M.Domain} (ha : M.mem a A) (hc : M.IsCofinality J c a) : M.mem c a := by
    obtain ⟨f,ff⟩ := (lim a (al a ha)).hasCofinalOrdinalSequence_self z J
    rcases hc.minimal ⟨f,ff⟩ with eq | less
    · subst c
      exact (((hH a).mp (ah a ha)).2 ((hR a).mpr ⟨ultra.1.1 A AU a ha,hc⟩)).elim
    · exact less
  obtainₛ F,ff,fr := ⟪a ∈ A ↦ c ∈ δ | isCof(c,a)⟫ using J
  · intro a ha
    exact ZF.cofinality_exists_l J z (lim a (al a ha))
  · intro _ _ c d hc hd
    exact hc.eq hd
  · intro a c ha hc
    exact reg.1.1.transitive a (ultra.1.1 A AU a ha) c (small ha hc)
  obtain ⟨γ,S,γδ,SU,read⟩ := normal A F AU ff (fun a c ha ac => small ha ((fr a c).mp ac).2)
  have sc a (ha : M.mem a S) : M.mem γ a ∧ M.IsCofinality J γ a := by
    have c := ((fr a γ).mp (read a ha).2).2
    exact ⟨small (read a ha).1 c,c⟩
  obtain ⟨P,hit,thinP⟩ := thin γ S γδ SU sc
  obtain ⟨X,XU,xs,thick⟩ := pool_local_onto z reg normal ultra uniform SU γδ (fun a ha => (sc a ha).1) hit
  obtain ⟨a,L',ax,local',no⟩ := thinP X XU xs
  obtain ⟨K,kr,yes⟩ := thick a ax
  obtain rfl := z.1.eq_of_same_members K L' (fun f => (kr f).trans (local' f).symm)
  exact (no yes).elim


/-- Q5.1's uniform Scott bound rules out eventual rank-Berkeley fullness
of the local pool on a positive set. The threshold doesn't depend on the
pool, its witness length, the measured set, or the high ordinal delta.
This is an obstruction, not a construction of a closed pool. -/
theorem uniform_pool_fullness_obstruction {ω lam : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam) :
    ∃ κ, M.IsOrdinal κ ∧
      ∀ δ U S P γ, M.mem κ δ → M.IsRegularCardinal J δ → OrdNormal z δ U →
        Maximal_d (ℳ := M) δ U →
        (∀ X b, M.mem X U → M.mem b δ → ∃ a, M.mem a X ∧ M.mem b a) →
        M.mem S U → M.mem γ δ → (∀ a, M.mem a S → M.mem γ a) →
        (∀ a, M.mem a S → ∃ f, M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) →
        ∃ X, M.mem X U ∧ M.MemberSubset X S ∧ ∀ a, M.mem a X → ∀ L,
          (∀ f, M.mem f L ↔ M.mem f P ∧ M.IsCofinalOrdinalSequence J f γ a) →
            ¬ TailClosedRankBerkeley J ω lam L := by
  obtain ⟨ρ,W,rank,budget⟩ := uniform_small_parameters z hw ol ωl
  obtainₛ T,hT := ⟪𝒫(W)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J T
  refine ⟨κ,hκ.1,?_⟩
  intro δ U S P γ κδ reg normal ultra uniform SU γδ smaller hit
  obtain ⟨A,AU,as_,onto⟩ := pool_local_onto z reg normal ultra uniform SU γδ smaller hit
  obtainₛ K,hK := ⟪a ∈ δ | κ ∈ a⟫
  obtain ⟨X,XU,xa,xk⟩ := ultra.1.2.2.2 A K AU (tail_large_of_uniform z ultra uniform κδ hK)
  refine ⟨X,XU,fun a h => as_ a (xa a h),?_⟩
  intro a ax L readL closed
  obtain ⟨L',read',onto'⟩ := onto a (xa a ax)
  obtain rfl := z.1.eq_of_same_members L L' (fun f => (readL f).trans (read' f).symm)
  obtain ⟨Y,yW,g,gb⟩ := budget L closed
  obtain ⟨f,ff,fo⟩ := onto'
  have κa := ((hK a).mp (xk a ax)).2
  obtain ⟨l,lL,kl⟩ := fo κ κa
  obtain ⟨y,hy,yl⟩ := gb.2 l lL
  obtain ⟨inj,ij⟩ := ZF.exists_inclusionInjection z J (v_transitive_l J rank Y yW)
  have ontoY : ModelOnto z W Y := surjection_of_injection J z Classical.em ij ⟨y,hy⟩
  have ontoL : ModelOnto z W L := modelOnto_comp z ontoY ⟨g,gb.1.1,gb.2⟩
  exact no_onto_above_hartogs z hT hκ (reg.1.1.mem (ultra.1.1 X XU a ax)) κa
    (modelOnto_comp z ontoL ⟨f,ff,fo⟩)

end Goldberg.Internal

#print axioms Goldberg.Internal.pool_unbounded_visible_column
#print axioms Goldberg.Internal.pool_uniform_large_coordinate

#print axioms Goldberg.Internal.pool_local_onto

#print axioms Goldberg.Internal.regulars_large_of_thin_local_pools

#print axioms Goldberg.Internal.uniform_pool_fullness_obstruction

