import Goldberg.JointGamma
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! The internal ZF set-indexed diagonal intersection for joint
extendibility. Its closure points may have any prescribed regular
cofinality; only least ordinals are selected. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate GammaRow / gammaRow_m[𝒞] (ω S γ θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ ∀ T ∈ S, JointGamma(ω,T,γ,θ)⟫

set_predicate GammaBox / gammaBox_m[𝒞] (ω S x θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ x ∈ θ ∧ ∀ γ ∈ x, GammaRow(ω,S,γ,θ)⟫

set_predicate JointStage / jointStage_m[𝒞] (ω S b F θ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ b ∈ θ ∧
    ∀ i x, rd_entry0_sat_l(i,x,F) → Formula.satisfies_isOrdinal_iff(x) → GammaBox(ω,S,x,θ)⟫

set_predicate LeastJointStage / leastJointStage_m[𝒞] (ω S b F θ) in M using I :=
  ⟪JointStage(ω,S,b,F,θ) ∧ ∀ t ∈ θ, ¬ JointStage(ω,S,b,F,t)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
/-- Strict upper bound of all ordinal members of a set, also above b. -/
theorem ordinal_member_bound {b : M.Domain} (ob : M.IsOrdinal b) (L : M.Domain) :
    ∃ θ, M.IsOrdinal θ ∧ M.mem b θ ∧ ∀ x, M.mem x L → M.IsOrdinal x → M.mem x θ := by
  obtainₛ D,hD := ⟪x ∈ L | Formula.satisfies_isOrdinal_iff(x)⟫
  obtainₛ p,hp := ⟪{b,b}⟫
  obtainₛ U,hU := ⟪D ∪ p⟫
  obtainₛ a,ha := ⟪⋃U⟫
  have oa := Structure.IsOrdinal.of_union (ZF.modelsKP z) ha fun x hx =>
    ((hU x).mp hx).elim (fun h => ((hD x).mp h).2)
      (fun h => ((hp x).mp h).elim (fun e => e.symm ▸ ob) (fun e => e.symm ▸ ob))
  obtainₛ θ,hθ := ⟪succₛ(a)⟫
  have bound (x : M.Domain) (ox : M.IsOrdinal x) (xu : M.mem x U) : M.mem x θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ox oa with e | lt | gt
    · exact e.symm ▸ hθ.predecessor_mem
    · exact (hθ x).mpr (.inl lt)
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((ha a).mpr ⟨x,xu,gt⟩)).elim
  exact ⟨θ,KP.successor_isOrdinal (ZF.modelsKP z) oa hθ,
    bound b ob ((hU b).mpr (.inr ((hp b).mpr (.inl rfl)))),
    fun x hx ox => bound x ox ((hU x).mpr (.inl ((hD x).mpr ⟨hx,ox⟩)))⟩

theorem gammaRow_unbounded {ω lam S γ b : M.Domain} (hw : M.IsOmega ω)
    (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (elig : ∀ T, M.mem T S → EligibleType J ω lam T)
    (og : M.IsOrdinal γ) (ob : M.IsOrdinal b) :
    ∃ θ, M.mem b θ ∧ GammaRow J ω S γ θ := by
  have vals : ∀ T, M.mem T S → ∃ t, JointGamma J ω T γ t := by
    intro T hT
    obtain ⟨t,_,v⟩ := jointGamma_unbounded z hw ol ωl (elig T hT) og ob
    exact ⟨t,v⟩
  obtainₛ (via [vals]) L,hL := ⟪∀ T ∈ S, ∃ t ∈ L, JointGamma(ω,T,γ,t)⟫ using J
  obtain ⟨θ,oθ,bθ,ub⟩ := ordinal_member_bound z ob L
  refine ⟨θ,bθ,oθ,fun T hT => ?_⟩
  obtain ⟨t,ht,v⟩ := hL T hT
  exact jointGamma_upward z hw v oθ (ub t ht v.1)

theorem gammaBox_unbounded {ω lam S x : M.Domain} (hw : M.IsOmega ω)
    (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (elig : ∀ T, M.mem T S → EligibleType J ω lam T) (ox : M.IsOrdinal x) :
    ∃ θ, GammaBox J ω S x θ := by
  have vals : ∀ γ, M.mem γ x → ∃ t, GammaRow J ω S γ t := by
    intro γ hγ
    obtain ⟨t,_,v⟩ := gammaRow_unbounded z hw ol ωl elig (ox.mem hγ) ox
    exact ⟨t,v⟩
  obtainₛ (via [vals]) L,hL := ⟪∀ γ ∈ x, ∃ t ∈ L, GammaRow(ω,S,γ,t)⟫ using J
  obtain ⟨θ,oθ,xθ,ub⟩ := ordinal_member_bound z ox L
  refine ⟨θ,oθ,xθ,fun γ hγ => ?_⟩
  obtain ⟨t,ht,v⟩ := hL γ hγ
  exact ⟨oθ,fun T hT => jointGamma_upward z hw (v.2 T hT) oθ (ub t ht v.1)⟩

theorem jointStage_total {ω lam S b : M.Domain} (hw : M.IsOmega ω)
    (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (elig : ∀ T, M.mem T S → EligibleType J ω lam T) (ob : M.IsOrdinal b) :
    M.IsClassFunctionOnTransfiniteSequences J (LeastJointStage J ω S b) := by
  rintro F ⟨d,seq⟩
  obtainₛ R,hR := ⟪ranₛ(F)⟫ using J via seq.2.1,seq.2.2
  obtainₛ D,hD := ⟪x ∈ R | Formula.satisfies_isOrdinal_iff(x)⟫
  have vals : ∀ x, M.mem x D → ∃ t, GammaBox J ω S x t :=
    fun x hx => gammaBox_unbounded z hw ol ωl elig ((hD x).mp hx).2
  obtainₛ (via [vals]) L,hL := ⟪∀ x ∈ D, ∃ t ∈ L, GammaBox(ω,S,x,t)⟫ using J
  obtain ⟨u,ou,bu,ub⟩ := ordinal_member_bound z ob L
  have hu : JointStage J ω S b F u := by
    refine ⟨ou,bu,fun i x ix ox => ?_⟩
    obtain ⟨t,ht,v⟩ := hL x ((hD x).mpr ⟨(hR x).mpr ⟨i,ix⟩,ox⟩)
    have tu := ub t ht v.1
    exact ⟨ou,ou.transitive t tu x v.2.1,fun γ hγ =>
      ⟨ou,fun T hT => jointGamma_upward z hw ((v.2.2 γ hγ).2 T hT) ou tu⟩⟩
  obtainₛ a,ha := ⟪succₛ(u)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) ou ha
  obtainₛ K,hK := ⟪t ∈ a | JointStage(ω,S,b,F,t)⟫ using J
  obtain ⟨η,hη,least⟩ := oa.least_eq_l z.1 (fun x hx => ((hK x).mp hx).1)
    ⟨u,(hK u).mpr ⟨ha.predecessor_mem,hu⟩⟩
  obtain ⟨ηa,v⟩ := (hK η).mp hη
  have min : ∀ t, M.mem t η → ¬ JointStage J ω S b F t := by
    intro t ht h
    rcases least t ((hK t).mpr ⟨oa.transitive η ηa t ht,h⟩) with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (eq.symm ▸ ht)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) η (v.1.transitive t ht η lt)
  refine ⟨η,⟨v,min⟩,fun other h => ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) h.1.1 v.1 with e | lt | gt
  · exact e
  · exact (min other lt h.1).elim
  · exact (h.2 η gt v).elim

/-- A single ordinal simultaneously handles every smaller γ and every
eligible type in an internal set, with a prescribed regular cofinality. -/
theorem common_joint_closure {ω lam S b k : M.Domain} (hw : M.IsOmega ω)
    (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (elig : ∀ T, M.mem T S → EligibleType J ω lam T) (ob : M.IsOrdinal b)
    (reg : M.IsCofinality J k k) :
    ∃ θ, M.mem b θ ∧ M.IsCofinality J k θ ∧
      ∀ γ, M.mem γ θ → ∀ T, M.mem T S → JointGamma J ω T γ θ := by
  let env : Env M 3 := triple M b S ω
  let φ : BinarySchema 3 := {code := closedₛ[leastJointStage_m_freeClosed kpair_convention_l (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest rfl rfl rfl rfl rfl] leastJointStage_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read F t : φ.denote env F t ↔ LeastJointStage J ω S b F t := by
    simp only [φ,schema_read]
    exact leastJointStage_sat_l J z.1 ((env.push F).push t) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have total : M.IsClassFunctionOnTransfiniteSequences J (φ.denote env) := by
    intro F seq
    obtain ⟨t,v,min⟩ := jointStage_total z hw ol ωl elig ob F seq
    exact ⟨t,(read F t).mpr v,fun t' h => min t' ((read F t').mp h)⟩
  obtain ⟨f,hf⟩ := ZF.recursiveSequence_exists z J env φ total reg.1.1
  have val {i d : M.Domain} (hi : M.mem i k) (id : M.PairMember J i d f) : M.IsOrdinal d ∧ M.mem b d := by
    obtain ⟨g,_,step⟩ := hf.2 i hi d id
    exact ⟨((read g d).mp step).1.1,((read g d).mp step).1.2.1⟩
  have vals : M.IsOrdinalValuedSequence J f k := ⟨hf.1,fun _ hi _ id => (val hi id).1⟩
  have box {i j d e : M.Domain} (hj : M.mem j k) (ij : M.mem i j)
      (id : M.PairMember J i d f) (je : M.PairMember J j e f) : GammaBox J ω S d e := by
    obtain ⟨g,res,step⟩ := hf.2 j hj e je
    exact ((read g e).mp step).1.2.2 i d ((res.2 i d).mpr ⟨ij,id⟩)
      (val (reg.1.1.transitive j hj i ij) id).1
  have inc : M.IsIncreasingOrdinalSequence J f k :=
    ⟨vals,fun _ _ _ hj ij _ _ id je => (box hj ij id je).2.1⟩
  obtainₛ R,hR := ⟪ranₛ(f)⟫ using J via hf.1.2.1,hf.1.2.2
  obtainₛ θ,hθ := ⟪⋃R⟫
  have oθ := Structure.IsOrdinal.of_union (ZF.modelsKP z) hθ fun d hd => by
    obtain ⟨i,id⟩ := (hR d).mp hd
    exact (val ((hf.1.2.2 i).mpr ⟨d,id⟩) id).1
  obtain ⟨_,cof⟩ := reg.hasCofinalSequence
  have lim := cof.isLimitOrdinal
  have within {i d : M.Domain} (hi : M.mem i k) (id : M.PairMember J i d f) : M.mem d θ := by
    obtain ⟨j,hj,ij⟩ := lim.2.2 i hi
    obtain ⟨e,je⟩ := (hf.1.2.2 j).mp hj
    exact (hθ d).mpr ⟨e,(hR e).mpr ⟨j,je⟩,(box hj ij id je).2.1⟩
  obtain ⟨i,hi⟩ := lim.2.1
  obtain ⟨d,id⟩ := (hf.1.2.2 i).mp hi
  have bθ := oθ.transitive d (within hi id) b (val hi id).2
  have tl : M.IsLimitOrdinal θ := ⟨oθ,⟨b,bθ⟩,fun x hx => by
    obtain ⟨e,he,xe⟩ := (hθ x).mp hx
    obtain ⟨j,je⟩ := (hR e).mp he
    exact ⟨e,within ((hf.1.2.2 j).mpr ⟨e,je⟩) je,xe⟩⟩
  have mono : M.IsCofinalNondecreasingOrdinalSequence J f k θ :=
    ⟨tl,⟨vals,fun i hi j hj ij d e id je => .inr (inc.2 i hi j hj ij d e id je)⟩,
      ⟨oθ,vals,R,hR,hθ⟩,fun _ hi _ id => within hi id⟩
  obtain ⟨cf,hcf⟩ := ZF.cofinality_exists_l J z tl
  have eq := mono.cofinality_eq_lengthCofinality z J reg hcf
  refine ⟨θ,bθ,eq.symm ▸ hcf,fun γ hγ T hT => ?_⟩
  obtain ⟨e,he,γe⟩ := (hθ γ).mp hγ
  obtain ⟨j,je⟩ := (hR e).mp he
  have hj := (hf.1.2.2 j).mpr ⟨e,je⟩
  obtain ⟨a,ha,ja⟩ := lim.2.2 j hj
  obtain ⟨u,au⟩ := (hf.1.2.2 a).mp ha
  exact jointGamma_upward z hw (((box ha ja je au).2.2 γ γe).2 T hT) oθ (within ha au)

end Goldberg.Internal
