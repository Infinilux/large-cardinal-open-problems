import UltraexactingNativeConstraints
import UltraexactingCriticalRank
import YesMetaZFC.SetTheory.InnerModel.OD.Definition

/-!
A uniform OD chain compactness principle for native ordinary first-order
constant expansions of the fixed rank structure. This is narrower than
the arbitrary-vocabulary principle in the paper: the variable names are
constants, the fixed logical reduct is membership with one OD predicate.
The family of chains is encoded by one OD predicate over the rank.
-/
namespace UltraNative
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate FamilyEntry_d / familyentry_m (B μ i q) in M using I :=
  ⟪∃ p r, OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r,μ,p) ∧ r∈B⟫

set_predicate LocalFamily_d / localfamily_m (ω X lam c B pos neg mt nt) in M using I :=
  ⟪∀ μ∈lam, ω∈μ → ∀ i∈μ,
    ((∀ q∈X, FamilyEntry_d(B,μ,i,q) → Valid_d(ω,X,pos,neg,mt,nt,q)) ∧
     (∀ k∈μ, i∈k → ∀ q∈X, FamilyEntry_d(B,μ,i,q) → FamilyEntry_d(B,μ,k,q)) ∧
     (∃ g, Formula.satisfies_isFunctionFromTo_iff(g,X,X) ∧
      ∀ q∈X, FamilyEntry_d(B,μ,i,q) → ConstraintSat_d(ω,X,c,g,pos,neg,mt,nt,q)))⟫

set_predicate UniformResult_d / uniformresult_m (ω X lam c B pos neg mt nt) in M using I :=
  ⟪∃ μ∈lam, ω∈μ ∧ Formula.satisfies_isLimitOrdinal_iff(μ) ∧
    ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,X,X) ∧
    ∀ i∈μ, ∀ q∈X, FamilyEntry_d(B,μ,i,q) → ConstraintSat_d(ω,X,c,g,pos,neg,mt,nt,q)⟫

/-- OD-predicate definition of ultraexactness relative to a genuine rank
V_(λ+1). The rank hypotheses are explicit in the equivalence theorem. -/
set_predicate UE_d / ue_m (ω X lam) in M using I :=
  ⟪∀ B, B⊆X → Od_d(B) → ∃ j μ k, μ∈lam ∧ Spred_emb_d(ω,X,B,X,B,j) ∧ Wd_crit_native_d(X,j,μ,k)⟫

set_predicate UniformCP_d / uniformcp_m (ω X lam) in M using I :=
  ⟪∀ A, A⊆X → Od_d(A) → ∀ c R, Spred_d(c,X,A,R) →
    ∀ B, B⊆X → Od_d(B) → ∀ pos∈ω, ∀ neg∈ω, ∀ mt∈ω, ∀ nt∈ω,
    TagsDistinct_d(pos,neg,mt,nt) → LocalFamily_d(ω,X,lam,c,B,pos,neg,mt,nt) →
    UniformResult_d(ω,X,lam,c,B,pos,neg,mt,nt)⟫

theorem ue_read (_Z : M.Models ZF) {ω X lam : M.Domain} (h : UE_d I ω X lam) :
    ∀ B, M.MemberSubset B X → Od_d B →
      ∃ j μ k, M.mem μ lam ∧ Spred_emb_d I ω X B X B j ∧ Wd_crit_d I X j μ k := by
  intro B hB od
  obtain ⟨j,μ,k,hμ,emb,hcrit⟩ := h B hB od
  exact ⟨j,μ,k,hμ,emb, hcrit.1,hcrit.2.1,hcrit.2.2.1,hcrit.2.2.2.1,hcrit.2.2.2.2.1,hcrit.2.2.2.2.2⟩

section Flat
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

theorem family_entry_image {ω ν X B j μ i q μ' i' q' : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d J ω X B X B j)
    (hB : M.MemberSubset B X)
    (jμ : M.PairMember J μ μ' j) (ji : M.PairMember J i i' j)
    (jq : M.PairMember J q q' j)
    (h : FamilyEntry_d J B μ i q) : FamilyEntry_d J B μ' i' q' := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  obtain ⟨p,r,cp,cr,hr⟩ := h
  have fp := (fp_fixed_l Z.1 hω).mp cp
  have fr := (fp_fixed_l Z.1 hω).mp cr
  obtain ⟨_,pX⟩ := fr.inverse_rank_l J Z hω.1 hV (hB r hr)
  obtain ⟨p',_,jp⟩ := hj.1.1.2.2 p pX
  obtain ⟨r',_,jr⟩ := hj.1.1.2.2 r (hB r hr)
  have E : Spred_emb_d J ω X B X B j := ⟨c,R,d,S,hX,hY,hj⟩
  exact ⟨p',r',(fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E ji jq jp).mp fp),
    (fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E jμ jp jr).mp fr),
    (spred_predicate_l J Z hω E jr).mp hr⟩

/-- Ultraexactness implies the uniform native constant-expansion chain
compactness principle. There is no assumption that a union model exists,
or that a syntax or OD predicate is transported other than via actual
elementarity of the OD predicate rank structure. -/
theorem ue_to_uniform_cp {ω lam ν X : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d J ν X) (hωX : M.mem ω X) (hUE : UE_d J ω X lam) :
    UniformCP_d J ω X lam := by
  intro A hA odA c R hM B hB odB pos hp neg hn mt hm nt ht tags hlocal
  obtain ⟨j,μ,k,hμ,emb,hc⟩ := ue_read J Z hUE B hB odB
  obtain ⟨hw,lim,hμk,hk⟩ := critical_index_data J Z hω hlam hν hV hωX emb hc hμ
  have fix i (hi : M.mem i ω) : M.PairMember J i i j :=
    hc.fixed i (hc.ordinal.transitive ω hw i hi)
  have hωk := hc.ordinal_image.transitive μ hμk ω hw
  obtain ⟨g',hg',hs'⟩ := (hlocal k hk hωk μ hμk).2.2
  obtain ⟨c₀,R₀,d₀,S₀,hX,hY,hj⟩ := emb
  have E : Spred_emb_d J ω X B X B j := ⟨c₀,R₀,d₀,S₀,hX,hY,hj⟩
  obtain ⟨g,hg,rec⟩ := ZF.fseq_compose_l J Z hg' hj.1.1
  refine ⟨μ,hμ,hw,lim,g,hg,?_⟩
  intro i hi q hq hEntry
  obtain ⟨q',hq',jq⟩ := hj.1.1.2.2 q hq
  have valid := (hlocal μ hμ hw i hi).1 q hq hEntry
  have hEntry' := family_entry_image Z hω hV hωX E hB hc.image (hc.fixed i hi) jq hEntry
  have hiK := hc.ordinal_image.transitive μ hμk i hi
  have hNext := (hlocal k hk hωk i hiK).2.1 μ hμk hi q' hq' hEntry'
  exact constraint_pullback Z hω hV hωX E fix (fix pos hp) (fix neg hn) (fix mt hm) (fix nt ht)
    tags hM.1 hg' rec jq valid (hs' q' hq' hNext)
end Flat

#print axioms ue_to_uniform_cp
end UltraNative
