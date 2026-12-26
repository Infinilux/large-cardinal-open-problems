import Goldberg.ReflectedRankRestriction

/-! A common one-height instance of the upward and downward properties
used in Goldberg 2.5–2.10. Both properties follow from a single high
reflecting rank self-embedding, with all restrictions constructed. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate SmallRankWitness / smallRankWitness_m[𝒞] (ω θ V γ A) in M using I :=
  ⟪∃ β U c d R T g B, β ∈ θ ∧ v_sat_l(β,U) ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
      smem_sat_l(c,U,R) ∧ smem_sat_l(d,V,T) ∧ smap_sat_l(ω,c,d,U,V,g) ∧
      rd_entry0_sat_l(γ,γ,g) ∧ rd_entry0_sat_l(B,A,g)⟫

/-- A stronger, type-wise closure condition, whose restriction to any
single member gives Goldberg's parameter-closed extendibility. -/
set_predicate TypeExtendibilityAt / typeExtendibilityAt_m[𝒞] (ω T γ θ ν V) in M using I :=
  ⟪∃ ν' W c d R S g θ', v_sat_l(ν',W) ∧ smem_sat_l(c,V,R) ∧ smem_sat_l(d,W,S) ∧
      smap_sat_l(ω,c,d,V,W,g) ∧ rd_entry0_sat_l(γ,γ,g) ∧
      rd_entry0_sat_l(θ,θ',g) ∧ ν ∈ θ' ∧ rd_entry0_sat_l(T,T,g) ∧
      ∀ Y ∈ T, ∃ Y', rd_entry0_sat_l(Y,Y',g) ∧ GraphFull(Y,Y',g)⟫

set_predicate JointExtendibilityAt / jointExtendibilityAt_m[𝒞] (ω T γ θ ν V) in M using I :=
  ⟪TypeExtendibilityAt(ω,T,γ,θ,ν,V) ∧ ∀ A ∈ V, SmallRankWitness(ω,θ,V,γ,A)⟫

noncomputable abbrev smallWitnessFormula : Formula 1 5 :=
  smallRankWitness_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- One high elementary self-embedding supplies the full upward and
downward witness at an arbitrary smaller limit rank ν. The high layer
reflects just four named formulas. -/
theorem joint_good_at_from_high
    {ω α H c R e k k' T γ θ θ' ν V : M.Domain}
    (hw : M.IsOmega ω) (hH : V_d J α H) (hl : M.IsLimitOrdinal α)
    (src : Smem_d J c H R) (map : Smap_d J ω c c H H e)
    (crit : Rd_entry_d k k' e) (klim : M.IsLimitOrdinal k)
    (ωk : M.mem ω k) (fixed : ∀ x, M.mem x k → Rd_entry_d x x e)
    (hV : V_d J ν V) (vl : M.IsLimitOrdinal ν) (να : M.mem ν α)
    (θV : M.mem θ V) (γV : M.mem γ V) (TV : M.mem T V) (ωV : M.mem ω V)
    (θedge : Rd_entry_d θ θ' e) (rise : M.mem ν θ')
    (γedge : Rd_entry_d γ γ e) (Tedge : Rd_entry_d T T e)
    (full : ∀ Y, M.mem Y T → ∃ Y', Rd_entry_d Y Y' e ∧ GraphFull (M := M) Y Y' e)
    (rs : Lr_reflect_d (satFormula : Formula 1 4) H)
    (rm : Lr_reflect_d (smemFormula : Formula 1 3) H)
    (rr : Lr_reflect_d (rankFormula : Formula 1 2) H)
    (rd : Lr_reflect_d (smallWitnessFormula : Formula 1 5) H) :
    JointExtendibilityAt J ω T γ θ ν V := by
  have tr := v_transitive_l J hH
  have tv := v_transitive_l J hV
  obtain ⟨ν',_,nedge⟩ := map.1.1.2.2 ν (ZF.v_ordinal_mem_l J z hH να)
  obtain ⟨W,_,vedge⟩ := map.1.1.2.2 V (ZF.v_mem_l J z hV hH να)
  obtain ⟨c₀,d₀,R₀,T₀,j,hW,m₀,m₁,jmap,read⟩ := restrict_rank_of_reflected_satisfaction z hw hH hl
    src map crit klim ωk fixed hV ⟨ω,ωV⟩ nedge vedge rs rm rr
  have jγ := (read γ γ).mpr ⟨γV,γedge⟩
  have jθ := (read θ θ').mpr ⟨θV,θedge⟩
  have jT := (read T T).mpr ⟨TV,Tedge⟩
  refine ⟨⟨ν',W,c₀,d₀,R₀,T₀,j,θ',hW,m₀,m₁,jmap,jγ,jθ,rise,jT,?_⟩,?_⟩
  · intro Y hY
    obtain ⟨Y',edge,cover⟩ := full Y hY
    have yV := tv T TV Y hY
    refine ⟨Y',(read Y Y').mpr ⟨yV,edge⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,xy⟩ := cover y hy
    exact ⟨x,hx,(read x y).mpr ⟨tv Y yV x hx,xy⟩⟩
  · intro A hA
    obtain ⟨A',_,aedge⟩ := map.1.1.2.2 A (tr V (map.1.1.input_mem_of_pairMember vedge) A hA)
    have witness : SmallRankWitness J ω θ' W γ A' :=
      ⟨ν,V,c₀,d₀,R₀,T₀,j,A,rise,hV,vl,m₀,m₁,jmap,jγ,(read A A').mpr ⟨hA,aedge⟩⟩
    let ρ : Env M 5 := ⟨Fin.cases ω (Fin.cases θ (Fin.cases V (Fin.cases γ (fun _ => A)))),fun _ => ω⟩
    let η : Env M 5 := ⟨Fin.cases ω (Fin.cases θ' (Fin.cases W (Fin.cases γ (fun _ => A')))),fun _ => ω⟩
    have transfer := graph_reflected_transfer z hw tr src map smallWitnessFormula (by decide) rd ρ η
      (Fin.cases (fixed ω ωk) (Fin.cases θedge (Fin.cases vedge (Fin.cases γedge (fun _ => aedge)))))
    rw [smallWitnessFormula] at transfer
    exact (smallRankWitness_sat_l J z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      (transfer.mpr ((smallRankWitness_sat_l J z.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr witness))

end Goldberg.Internal

