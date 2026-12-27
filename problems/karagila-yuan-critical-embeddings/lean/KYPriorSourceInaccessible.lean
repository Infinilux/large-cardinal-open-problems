import KYPriorActualWellOrder
import KYPriorShortSequence
import KYPriorSequenceCover

set_option maxHeartbeats 1100000
set_option Elab.async false

/-! A literal normal nonprincipal measure in the prior ground makes
its carrier inaccessible there. The proof derives both regularity and
the strong limit property using the actual prior-relative collapse,
without ambient cardinal arithmetic or ambient closure. -/

namespace KYGroundModel.PriorSourceInaccessible

open Set
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open PriorGroundUltrapower (GroundWellOrdering)
open ActualPriorGroundCollapse
open PriorEastonTransport
open PriorEastonStages
open UltrapowerSentence (NormalOn)
open CriticalSentenceParts (GraphFunction ordinalAt realize_ordinalAt)
open PriorActualWellOrder (ground_owned_ordinal_bij least_ordinal_bij)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C} (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = KYFinalRank.ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "T" => GroundType C
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

theorem j_prior_ordinal (β : T) (hβ : β.val.IsOrdinal) :
    (J β).val.IsOrdinal :=
  (realize_ordinalAt V₁ 0 (fun _ : Fin 1 => J β)).mp
    ((j_elementary M AC hΩ hΩK hU (ordinalAt (0 : Fin 1)) (fun _ => β)).mpr
      ((realize_ordinalAt C 0 (fun _ : Fin 1 => β)).mpr hβ))

include M AC hΩ hΩK hU in
theorem no_short_cofinal_graph_of_measure (hKo : K.val.IsOrdinal)
    (a F : T) (ha : a.val ∈ K.val) (hF : GraphFunction F.val a.val K.val) :
    ¬ CofinalGraph C F a K := by
  intro hco
  let κ := literalIndexInTarget M AC hΩ hΩK hU hKo
  have hκ : κ.val ∈ (J K).val := literal_index_in_j_image (M:=M) AC hΩ hΩK hU hKo
  have hco' : CofinalGraph V₁ (J F) (J a) (J K) := by
    have ht := (j_elementary M AC hΩ hΩK hU (cofinalGraphAt (0 : Fin 3) 1 2) (vec3 F a K )).mpr
      ((realize_cofinalGraphAt C (M:=M) 0 1 2 (vec3 F a K)).mpr hco)
    exact (realize_cofinalGraphAt V₁ (M:=Z₁) 0 1 2 (vec3 (J F) (J a) (J K))).mp
      (by simpa only [map_vec3] using ht)
  obtain ⟨x,y,hx,_,hxy,horder⟩ := hco' κ hκ
  have ha' := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo a ha
  have hx₀ : x.val ∈ a.val := ha' ▸ hx
  let x₀ : T := ⟨x.val,C.transitive hx₀ a.property⟩
  obtain ⟨y₀,hy₀,hxy₀⟩ := hF.total x.val hx₀
  let y₀' : T := ⟨y₀,C.transitive hy₀ K.property⟩
  have ex := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo x₀ (hKo.mem_trans hx₀ ha)
  have ey := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo y₀' hy₀
  have hr := (j_pair_mem_j M AC hΩ hΩK hU F x₀ y₀').mpr hxy₀
  have hr' : ZFSet.pair x.val y₀ ∈ (J F).val := by
    change ZFSet.pair (J x₀).val (J y₀').val ∈ (J F).val at hr
    rwa [show (J x₀).val=x.val from ex,show (J y₀').val=y₀ from ey] at hr
  have eq := (j_graph_function (M:=M) AC hΩ hΩK hU F a K hF).single x.val y.val y₀ hxy hr'
  have hyK : y.val ∈ K.val := eq.symm ▸ hy₀
  rcases horder with h|h
  · exact ZFSet.mem_asymm hyK h
  · have he : K.val = y.val := congrArg Subtype.val h
    exact ZFSet.mem_irrefl _ (he ▸ hyK)

include M AC hΩ hΩK hU in
theorem regular_of_prior_normal_measure (hKo : K.val.IsOrdinal) : Regular C K := by
  refine ⟨⟨hKo,?_⟩,?_⟩
  · rintro a ha ⟨F,hF⟩
    apply no_short_cofinal_graph_of_measure M AC hΩ hΩK hU hKo a F ha hF.fn
    intro y hy
    obtain ⟨x,hx,h⟩ := hF.onto y hy
    exact ⟨x,y,hx,hy,h,.inr rfl⟩
  · rintro a ha ⟨F,hF,hco⟩
    exact no_short_cofinal_graph_of_measure M AC hΩ hΩK hU hKo a F ha hF hco

theorem relativeJ_fixes_prior_subset (hKo : K.val.IsOrdinal)
    (a s : T) (ha : a.val ∈ K.val) (hs : s.val ⊆ a.val) :
    (J s).val = s.val := by
  have ha' := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo a ha
  have hsub : (J s).val ⊆ (J a).val := by
    have ht := (j_elementary M AC hΩ hΩK hU (GroundRelationRecursion.subsetsAt (0 : Fin 2) 1) (vec2 s a )).mpr
      ((GroundRelationRecursion.realize_subsetsAt C 0 1 (vec2 s a)).mpr hs)
    exact (GroundRelationRecursion.realize_subsetsAt V₁ 0 1 (vec2 (J s) (J a))).mp
      (by
        have e : (fun i : Fin 2 => J (vec2 s a i)) = vec2 (J s) (J a) := by
          simp only [vec2,map_extend,map_empty]
        rwa [e] at ht)
  ext z
  constructor
  · intro hz
    have hz₀ : z ∈ a.val := ha' ▸ hsub hz
    let z₀ : T := ⟨z,C.transitive hz₀ a.property⟩
    have he := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo z₀ (hKo.mem_trans hz₀ ha)
    exact (j_mem_j M AC hΩ hΩK hU z₀ s).mp (he.symm ▸ hz)
  · intro hz
    let z₀ : T := ⟨z,C.transitive hz s.property⟩
    have he := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo z₀ (hKo.mem_trans (hs hz) ha)
    have e : (J z₀).val = z := he
    rw [← e]
    exact (j_mem_j M AC hΩ hΩK hU z₀ s).mpr hz

theorem relativeJ_fixes_prior_power (hKo : K.val.IsOrdinal)
    (a S : T) (ha : a.val ∈ K.val) (hS : InternalPower C a S) :
    (J S).val = S.val := by
  have ha' := relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo a ha
  have hSt : InternalPower V₁ (J a) (J S) := by
    have ht := (j_elementary M AC hΩ hΩK hU (internalPowerAt (0 : Fin 2) 1) (vec2 a S )).mpr
      ((realize_internalPowerAt C 0 1 (vec2 a S)).mpr hS)
    exact (realize_internalPowerAt V₁ 0 1 (vec2 (J a) (J S))).mp (by
        have e : (fun i : Fin 2 => J (vec2 a S i)) = vec2 (J a) (J S) := by
          simp only [vec2,map_extend,map_empty]
        rwa [e] at ht)
  have sub := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  ext z
  constructor
  · intro hz
    let z' : GroundType V₁ := ⟨z,(V₁).transitive hz (J S).property⟩
    let z₀ : T := ⟨z,sub z'.property⟩
    exact (hS z₀).mpr (ha' ▸ (hSt z').mp hz)
  · intro hz
    let z₀ : T := ⟨z,C.transitive hz S.property⟩
    have hs := (hS z₀).mp hz
    have e : (J z₀).val = z := relativeJ_fixes_prior_subset M AC hΩ hΩK hU hKo a z₀ ha hs
    rw [← e]
    exact (j_mem_j M AC hΩ hΩK hU z₀ S).mpr hz

theorem j_ordinal_ne_seed (hKo : K.val.IsOrdinal) (b : T) (hbo : b.val.IsOrdinal) :
    (J b).val ≠ K.val := by
  intro eq
  rcases ZFSet.IsOrdinal.mem_trichotomous hbo hKo with h|h|h
  · exact ZFSet.mem_irrefl K.val ((eq.symm.trans (relativeJ_fixes_below (M:=M) AC hΩ hΩK hU hKo b h)).symm ▸ h)
  · have e : b=K := Subtype.ext h
    exact relativeJ_moves_index (M:=M) AC hΩ hΩK hU hKo (e ▸ eq)
  · have h₁ := (j_mem_j M AC hΩ hΩK hU K b).mpr h
    have h₂ := literal_index_in_j_image (M:=M) AC hΩ hΩK hU hKo
    exact ZFSet.mem_asymm h₂ (eq ▸ h₁)

include M AC hΩ hΩK hU in
theorem prior_power_ordinal_below (hKo : K.val.IsOrdinal)
    (a S β F : T) (ha : a.val ∈ K.val) (hS : InternalPower C a S)
    (hβ : β.val.IsOrdinal) (hF : Bij C F S β) : β.val ∈ K.val := by
  by_contra hn
  have hkβ : K.val ∈ (J β).val := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hβ hKo with h|h|h
    · exact (hn h).elim
    · have e : β=K := Subtype.ext h
      exact e.symm ▸ literal_index_in_j_image (M:=M) AC hΩ hΩK hU hKo
    · exact (j_prior_ordinal M AC hΩ hΩK hU β hβ).mem_trans
        (literal_index_in_j_image (M:=M) AC hΩ hΩK hU hKo) ((j_mem_j M AC hΩ hΩK hU K β).mpr h)
  have hFt : Bij V₁ (J F) (J S) (J β) := by
    have ht := (j_elementary M AC hΩ hΩK hU (bijAt (0 : Fin 3) 1 2) (vec3 F S β )).mpr
      ((realize_bijAt C (M:=M) 0 1 2 (vec3 F S β)).mpr hF)
    exact (realize_bijAt V₁ (M:=Z₁) 0 1 2 (vec3 (J F) (J S) (J β))).mp
      (by simpa only [map_vec3] using ht)
  let κ := literalIndexInTarget M AC hΩ hΩK hU hKo
  obtain ⟨X,hX,hXg⟩ := hFt.onto κ hkβ
  have hfS := relativeJ_fixes_prior_power M AC hΩ hΩK hU hKo a S ha hS
  have hXs : X.val ∈ S.val := hfS ▸ hX
  let x : T := ⟨X.val,C.transitive hXs S.property⟩
  have hx := relativeJ_fixes_prior_subset M AC hΩ hΩK hU hKo a x ha ((hS x).mp hXs)
  obtain ⟨v,hv,hxv⟩ := hF.fn.total x.val hXs
  let v₀ : T := ⟨v,C.transitive hv β.property⟩
  have hv' : ZFSet.pair X.val (J v₀).val ∈ (J F).val := hx ▸ (j_pair_mem_j M AC hΩ hΩK hU F x v₀).mpr hxv
  have eq := hFt.fn.single X.val (J v₀).val κ.val hv' hXg
  exact j_ordinal_ne_seed M AC hΩ hΩK hU hKo v₀ (hβ.mem hv) eq

include M AC hΩ hΩK hU in
theorem strongLimit_of_prior_normal_measure (hKo : K.val.IsOrdinal) : StrongLimit C K := by
  intro a ha
  obtain ⟨P,hP,hPow⟩ := internal_power_ground C M a.property
  let S : T := ⟨P,hP⟩
  have hS : InternalPower C a S := fun s => (hPow s.val).trans (and_iff_right s.property)
  obtain ⟨β,F,hβ,hF⟩ := ground_owned_ordinal_bij M AC S
  have hβK := prior_power_ordinal_below M AC hΩ hΩK hU hKo a S β F ha hS hβ hF
  obtain ⟨γ,G,hγ,hsub,hG⟩ := least_ordinal_bij M S β hβ ⟨F,hF⟩
  exact ⟨S,γ,G,hS,hγ.1.mem_of_subset_of_mem hKo hsub hβK,hγ,hG⟩

include M AC hΩ hΩK hU in
theorem inaccessible_of_prior_normal_measure (hKo : K.val.IsOrdinal) : Inaccessible C Ω K :=
  ⟨hΩK,regular_of_prior_normal_measure M AC hΩ hΩK hU hKo,
    strongLimit_of_prior_normal_measure M AC hΩ hΩK hU hKo⟩

#print axioms inaccessible_of_prior_normal_measure
#print axioms regular_of_prior_normal_measure
#print axioms relativeJ_fixes_prior_power
#print axioms prior_power_ordinal_below
end KYGroundModel.PriorSourceInaccessible
