import KYPriorHeadCode

set_option maxHeartbeats 1750000
set_option Elab.async false

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (tuple Condition)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

private theorem components_of_pair_ground {E : Type u} (D : CodedGround E)
    {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ D.ground) :
    a ∈ D.ground ∧ b ∈ D.ground := by
  have hP : ({a,b} : ZFSet.{u}) ∈ ZFSet.pair a b := ZFSet.mem_pair.2 (.inr rfl)
  have hh := D.transitive hP hp
  exact ⟨D.transitive (ZFSet.mem_pair.2 (.inl rfl)) hh,
    D.transitive (ZFSet.mem_pair.2 (.inr rfl)) hh⟩

private theorem tuple_components_ground {E : Type u} (D : CodedGround E)
    {a n i d b : ZFSet.{u}} (hp : tuple a n i d b ∈ D.ground) :
    a ∈ D.ground ∧ n ∈ D.ground ∧ i ∈ D.ground ∧ d ∈ D.ground ∧ b ∈ D.ground := by
  obtain ⟨ha,ht₁⟩ := components_of_pair_ground D
    (show ZFSet.pair a (ZFSet.pair n (ZFSet.pair i (ZFSet.pair d b))) ∈ D.ground from hp)
  obtain ⟨hn,ht₂⟩ := components_of_pair_ground D ht₁
  obtain ⟨hi,ht₃⟩ := components_of_pair_ground D ht₂
  obtain ⟨hd,hb⟩ := components_of_pair_ground D ht₃
  exact ⟨ha,hn,hi,hd,hb⟩

/-- Every source cutoff, including the critical κ, is a literal
target cutoff. The κ case uses target regularity just proved by
recovering all putative short counterexample graphs in the prior ground. -/
theorem source_cutoff_in_target (hK : Regular C K) {A L R : GroundType C}
    (hS : StageData C Ω K A L R)
    (δ : GroundType C) (hδ : δ.val ∈ R.val) :
    ∃ δ' : GroundType V₁, δ'.val = δ.val ∧ δ'.val ∈ (J R).val := by
  rcases ((hS.cutoff δ).1 hδ).1 with h | eq
  · exact ⟨J δ,relativeJ_fixes_below AC hΩ hΩK hU hK.1.1 δ h,
      (j_mem_j M AC hΩ hΩK hU δ R).2 hδ⟩
  · let κt := literalIndexInTarget M AC hΩ hΩK hU hK.1.1
    have HT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
    have ho : (J Ω).val = Ω.val := relativeJ_fixes_below AC hΩ hΩK hU hK.1.1 Ω hΩK
    have he : κt.val = δ.val := (congrArg Subtype.val eq).symm
    exact ⟨κt,he,(HT.cutoff κt).2 ⟨.inl (literal_index_in_j_image AC hΩ hΩK hU hK.1.1),
      .inr (ho.symm ▸ hΩK),literalIndex_regular M AC hΩ hΩK hU hK⟩⟩

/-- Literal low head of any actual target condition is a genuine prior
condition. Its local-size witnesses are recovered from the very same
target slice and injection, not replaced by external cardinal bounds. -/
theorem actual_low_head_condition (hK : Regular C K)
    {A L R : GroundType C} (hS : StageData C Ω K A L R)
    (p : GroundType V₁) (hp : Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R)) :
    ∃ q : GroundType C, q.val = headRestriction K.val p.val ∧ Condition C q A Ω L (bits C M) R := by
  have hOrd := hK.1.1
  let q : GroundType C := ⟨headRestriction K.val p.val,
    headRestriction_in_prior M AC hΩ hΩK hU hOrd hS p hp⟩
  refine ⟨q,rfl,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,n,i,d,b,α,he,ha,hn,hb,hL,hi,hd⟩ :=
      low_entry_old_coordinates M AC hΩ hΩK hU hOrd hS p hp z.val hz
    exact ⟨a,n,i,d,b,he,ha,hn,hb,α,hL,hi,hd⟩
  · intro a n i d b b' h₁ h₂
    have hpt₁ := (mem_headRestriction.1 h₁).1
    have hpt₂ := (mem_headRestriction.1 h₂).1
    obtain ⟨ha,hn,hi,hd,hb⟩ := tuple_components_ground V₁ ((V₁).transitive hpt₁ p.property)
    obtain ⟨_,_,_,_,hb'⟩ := tuple_components_ground V₁ ((V₁).transitive hpt₂ p.property)
    have e := hp.functional ⟨a.val,ha⟩ ⟨n.val,hn⟩ ⟨i.val,hi⟩ ⟨d.val,hd⟩
      ⟨b.val,hb⟩ ⟨b'.val,hb'⟩ hpt₁ hpt₂
    have he : b.val = b'.val := congrArg (fun x : GroundType V₁ => x.val) e
    exact Subtype.ext he
  · intro δ hδ
    obtain ⟨δ',heδ,hδ'⟩ := source_cutoff_in_target M AC hΩ hΩK hU hK hS δ hδ
    obtain ⟨β,hβ,hBR⟩ := hp.support δ' hδ'
    have hβδ : β.val ∈ δ.val := heδ ▸ hβ
    have hβK : β.val ∈ K.val := (((hS.cutoff δ).1 hδ).1).elim
      (fun h => hOrd.isTransitive.mem_trans hβδ h) (fun h => h ▸ hβδ)
    let β₀ : GroundType C := ⟨β.val,C.transitive hβK K.property⟩
    refine ⟨β₀,hβδ,?_⟩
    intro a ha had hex
    obtain ⟨tail,htail⟩ := hex
    have haK := ((hS.active a).1 ha).1
    have hJa : (J a).val = a.val := relativeJ_fixes_below AC hΩ hΩK hU hOrd a haK
    have hpt : ZFSet.pair a.val tail.val ∈ p.val := (mem_headRestriction.1 htail).1
    have ht := (pair_components_ground V₁ p.property hpt).2
    have hAd : (J a).val ∈ δ'.val := hJa.symm ▸ heδ.symm ▸ had
    have hAct : ∃ tl : GroundType V₁, ZFSet.pair (J a).val tl.val ∈ p.val :=
      ⟨⟨tail.val,ht⟩,hJa.symm ▸ hpt⟩
    rcases hBR (J a) ((j_mem_j M AC hΩ hΩK hU a A).2 ha) hAd hAct with h | h
    · exact .inl (hJa ▸ h)
    · have he : (J a).val = β.val := congrArg Subtype.val h
      exact .inr (Subtype.ext (hJa.symm.trans he))
  · intro a ha
    have haK := ((hS.active a).1 ha).1
    have hJa : (J a).val = a.val := relativeJ_fixes_below AC hΩ hΩK hU hOrd a haK
    have haJ : (J a).val ∈ (J A).val := (j_mem_j M AC hΩ hΩK hU a A).2 ha
    obtain ⟨α,D,I,β,hβα,hα,hD,hI,hInj⟩ := hp.size (J a) haJ
    obtain ⟨a₀,α₀,ha₀,hα₀,_,hαK,hαL⟩ :=
      source_stage_bound_of_low M AC hΩ hΩK hU hOrd hS (J a) α haJ (hJa.symm ▸ haK) hα
    have haeq : a₀ = a := Subtype.ext (ha₀.trans hJa)
    have hL : ZFSet.pair a.val α₀.val ∈ L.val := haeq ▸ hαL
    have hβ₀ : β.val ∈ α₀.val := hα₀.symm ▸ hβα
    have hβK : β.val ∈ K.val := hOrd.isTransitive.mem_trans hβ₀ hαK
    let β₀ : GroundType C := ⟨β.val,C.transitive hβK K.property⟩
    have hDq : D.val ⊆ q.val := by
      intro z hz
      let zt : GroundType V₁ := ⟨z,(V₁).transitive hz D.property⟩
      obtain ⟨hzp,t,he⟩ := (hD zt).1 hz
      exact mem_headRestriction.2 ⟨hzp,a.val,t.val,haK,by rwa [hJa] at he⟩
    have hDB : D.val ⊆ (headTupleBound (K:=K) (Ω:=Ω) M A).val :=
      fun _ hz => headRestriction_subset_bound M AC hΩ hΩK hU hOrd hS p hp (hDq hz)
    let D₀ : GroundType C := ⟨D.val,target_subset_ground_of_pointwise_fixed M AC hΩ hΩK hU
      (headTupleBound (K:=K) (Ω:=Ω) M A) D hDB
      (headTupleBound_pointwise M AC hΩ hΩK hU hOrd hS)⟩
    let I₀ : GroundType C := ⟨I.val,prior_code_of_target_graph M AC hΩ hΩK hU D₀ β₀
      (fun x hx => headTupleBound_pointwise M AC hΩ hΩK hU hOrd hS x (hDB hx))
      (fun x hx => relativeJ_fixes_below AC hΩ hΩK hU hOrd x (hOrd.isTransitive.mem_trans hx hβK))
      I hI⟩
    refine ⟨α₀,D₀,I₀,β₀,hβ₀,hL,?_ ,hI,?_⟩
    · intro z
      constructor
      · intro hz
        let zt : GroundType V₁ := ⟨z.val,(V₁).transitive hz D.property⟩
        obtain ⟨_,t,ht⟩ := (hD zt).1 hz
        change z.val = ZFSet.pair (J a).val t.val at ht
        rw [hJa] at ht
        have hg := (components_of_pair_ground C (ht ▸ z.property)).2
        exact ⟨hDq hz,⟨⟨t.val,hg⟩,ht⟩⟩
      · rintro ⟨hzq,t,he⟩
        have hzp : z.val ∈ p.val := (mem_headRestriction.1 hzq).1
        have ht := (pair_components_ground V₁ p.property (he ▸ hzp)).2
        let zt : GroundType V₁ := ⟨z.val,(V₁).transitive hzp p.property⟩
        exact (hD zt).2 ⟨hzp,⟨⟨t.val,ht⟩,hJa.symm ▸ he⟩⟩
    · intro x hx y hy z hz hpair
      let xx : GroundType V₁ := ⟨x.val,(V₁).transitive hx D.property⟩
      let yy : GroundType V₁ := ⟨y.val,(V₁).transitive hy D.property⟩
      let zz : GroundType V₁ := ⟨z.val,(V₁).transitive hz β.property⟩
      have he : xx.val = yy.val := congrArg Subtype.val (hInj xx hx yy hy zz hz hpair)
      exact Subtype.ext he

theorem actual_low_head_in_source_pool (hK : Regular C K)
    {A L R Q : GroundType C} (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (p : GroundType V₁) (hp : p.val ∈ (J Q).val) :
    headRestriction K.val p.val ∈ Q.val := by
  have H := exact_conditions_transfer M AC hΩ hΩK hU Q A Ω L (bits C M) R hQ
  obtain ⟨q,e,hq⟩ := actual_low_head_condition M AC hΩ hΩK hU hK hS p ((H p).1 hp)
  exact e ▸ (hQ q).2 hq

#print axioms actual_low_head_condition
#print axioms actual_low_head_in_source_pool

end KYGroundModel.PriorEastonTransport
