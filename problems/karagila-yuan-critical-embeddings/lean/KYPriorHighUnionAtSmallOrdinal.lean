import KYPriorHighTailUnion
import KYPriorHighChoicePacking

set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Actual native union indexed by any ordinal bounded below all high
cutoffs, not just ordinals α≤κ. This distinguishes ordinal-length from
the cardinality needed by the high-tail closure argument. -/

namespace KYGroundModel.PriorHighFamily

open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonStages (Regular CofinalGraph)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonTransport (HighOnly)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

private theorem graph_values_bounded_at {α δ B : T} (hδ : Regular C δ)
    (hα : α.val ∈ δ.val) (hB : GraphFunction B.val α.val δ.val) :
    ∃ d : T, d.val ∈ δ.val ∧ ∀ i r : T, i.val ∈ α.val → r.val ∈ δ.val →
      ZFSet.pair i.val r.val ∈ B.val → r.val ∈ d.val := by
  classical
  have hNon : ¬ CofinalGraph C B α δ := fun h => hδ.2 α hα ⟨B,hB,h⟩
  have h : ∃ d : T, d.val ∈ δ.val ∧ ¬ ∃ i r : T, i.val ∈ α.val ∧ r.val ∈ δ.val ∧
      ZFSet.pair i.val r.val ∈ B.val ∧ (d.val ∈ r.val ∨ d=r) := by
    by_contra hn
    apply hNon
    intro d hd
    by_contra hD
    exact hn ⟨d,hd,hD⟩
  obtain ⟨d,hd,hn⟩ := h
  refine ⟨d,hd,fun i r hi hr he => ?_⟩
  rcases ZFSet.IsOrdinal.mem_trichotomous (hδ.1.1.mem hr) (hδ.1.1.mem hd) with h|h|h
  · exact h
  · exact (hn ⟨i,r,hi,hr,he,.inr (Subtype.ext h.symm)⟩).elim
  · exact (hn ⟨i,r,hi,hr,he,.inl h⟩).elim

include M in
/-- The literal union of a target-coded family of high conditions
indexed below all high cutoffs has genuine Easton support. No closure of the
prior ambient universe or external regularity of κ is involved. -/
theorem high_union_bounded_at {κ α F Q A W L Bit R r : T}
    (hκ : κ.val.IsOrdinal)
    (hα : ∀ δ : T, Regular C δ → κ.val ∈ δ.val → α.val ∈ δ.val)
    (hF : GraphFunction F.val α.val Q.val)
    (hQ : ∀ p : T, p.val ∈ Q.val → Condition C p A W L Bit R ∧ HighOnly κ.val p.val)
    (hR : ∀ δ : T, δ.val ∈ R.val → Regular C δ ∧ ∃ b : T, b.val ∈ δ.val)
    (hr : ∀ z, z ∈ r.val ↔ UnionRows C α F Q z) :
    Bounded C r A R := by
  intro δ hδ
  obtain ⟨hδr,hem⟩ := hR δ hδ
  have disj : δ.val ∈ κ.val ∨ δ.val = κ.val ∨ κ.val ∈ δ.val :=
    ZFSet.IsOrdinal.mem_trichotomous hδr.1.1 hκ
  have noBelow (hd : δ.val ⊆ κ.val) (a : T) (haδ : a.val ∈ δ.val) :
      ¬ activeCode C r a := by
    rintro ⟨t,ht⟩
    obtain ⟨_,p,_,hp,_,hpt⟩ := (hr _).1 ht
    obtain ⟨a',t',ha',e⟩ := ((hQ p hp).2 _) hpt
    have eq : a.val = a' := (ZFSet.pair_inj.1 e).1
    exact ZFSet.mem_asymm (hd haδ) (eq.symm ▸ ha')
  rcases disj with h|h|h
  · obtain ⟨b,hb⟩ := hem
    exact ⟨b,hb,fun a _ haδ hp => (noBelow (hκ.subset_of_mem h) a haδ hp).elim⟩
  · obtain ⟨b,hb⟩ := hem
    exact ⟨b,hb,fun a _ haδ hp => (noBelow (fun _ hz => h ▸ hz) a haδ hp).elim⟩
  · have hαδ : α.val ∈ δ.val := hα δ hδr h
    obtain ⟨B,hB,hBR⟩ := actual_capGraph C M α F Q A δ hF hδr.1.1
      (fun p hp => (hQ p hp).1.support δ hδ)
    obtain ⟨d,hd,hBound⟩ := graph_values_bounded_at C hδr hαδ hB
    refine ⟨d,hd,fun a ha haδ hAct => ?_⟩
    obtain ⟨t,ht⟩ := hAct
    obtain ⟨i,p,hi,hp,hip,hpt⟩ := (hr _).1 ht
    obtain ⟨z,hz,hip'⟩ := hB.total i.val hi
    let b : T := ⟨z,C.transitive hz δ.property⟩
    obtain ⟨p',_,hip'',hcap⟩ := (hBR i b hi hz).1 hip'
    have he : p'=p := Subtype.ext (hF.single _ _ _ hip'' hip)
    have hb : b.val ∈ d.val := hBound i b hi hz hip'
    have hcap' : Cap C p A δ b := he ▸ hcap.1
    have ha' := hcap' a ha haδ ⟨t,hpt⟩
    exact .inl (ha'.elim (fun h => (hδr.1.1.mem hd).isTransitive.mem_trans h hb) (fun he' => he'.symm ▸ hb))

include M in
theorem high_family_union_condition_at
    {κ α F Q A W L Bit R K empty : T}
    (hκ : κ.val.IsOrdinal) (hα : α.val.IsOrdinal)
    (hle : ∀ δ : T, Regular C δ → κ.val ∈ δ.val → α.val ∈ δ.val)
    (hF : GraphFunction F.val α.val Q.val) (hd : Descending C F α Q)
    (hQ : ∀ p : T, p.val ∈ Q.val → Condition C p A W L Bit R ∧ HighOnly κ.val p.val)
    (hR : ∀ δ : T, δ.val ∈ R.val → Regular C δ ∧ ∃ b : T, b.val ∈ δ.val)
    (hL : GraphFunction L.val A.val K.val)
    (he : empty.val = ∅) (hp₀ : Condition C empty A W L Bit R)
    (localSize : ∀ a b : T, κ.val ∈ a.val → ZFSet.pair a.val b.val ∈ L.val →
      InternalSmallUnion C α b) :
    ∃ r : T, (∀ z, z ∈ r.val ↔ UnionRows C α F Q z) ∧
      Condition C r A W L Bit R ∧ HighOnly κ.val r.val := by
  obtain ⟨r,hr⟩ := actual_union C M α F Q
  obtain ⟨hv,hp,hh⟩ := union_valid_partial_high C hα hF hd hQ hr
  refine ⟨r,hr,⟨hv,hp,high_union_bounded_at C M hκ hle hF hQ hR hr,?_⟩,hh⟩
  intro a ha
  by_cases hk : κ.val ∈ a.val
  · obtain ⟨b,hb,hpair⟩ := hL.total a.val ha
    let b' : T := ⟨b,C.transitive hb K.property⟩
    obtain ⟨D,hD,β,I,hβ,hI,hInj⟩ := actual_slice_union_small C M hF
      (fun p hp => (hQ p hp).1) hL hr ha hpair (localSize a b' hk hpair)
    exact ⟨b',D,I,β,hβ,hpair,hD,hI,hInj⟩
  · obtain ⟨b,D,I,β,hβ,hpair,hD,hI,hInj⟩ := hp₀.size a ha
    have hno := no_slice_on_low C (fun p hp => (hQ p hp).2) hr hk
    refine ⟨b,D,I,β,hβ,hpair,fun z => ?_,hI,hInj⟩
    constructor
    · intro hz
      exact (ZFSet.notMem_empty z.val (he ▸ ((hD z).1 hz).1)).elim
    · rintro ⟨hz,t,heq⟩
      exact (hno ⟨t,heq ▸ hz⟩).elim

#print axioms high_union_bounded_at
#print axioms high_family_union_condition_at

end KYGroundModel.PriorHighFamily

namespace KYGroundModel.PriorEastonTransport
open GroundDischarge GroundHS GroundOrbit
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.ActualPriorGroundCollapse (relativeJ_fixes_below)
open KYGroundModel.PriorEastonStages (Regular)
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (Condition)
open KYGroundModel.PriorEastonForcingCodes (Typed code code_mem code_surjective le_iff_code)
open KYGroundModel.PriorHighFamily (Descending InternalSmallUnion UnionRows high_family_union_condition_at)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- Proper native high-tail lower union, conditional solely on the
internal union cardinal law at the true high successor bounds. All
family graphs, support bounds and output conditions are actual sets of
the relative target. This does not yet discharge InternalSmallUnion. -/
theorem actual_high_tail_union_of_internal_local_at (hK : Regular C K)
    {A L R Q : GroundType C} (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (α F : GroundType V₁) (hα : α.val.IsOrdinal)
    (hle : ∀ δ : GroundType V₁, Regular V₁ δ → K.val ∈ δ.val → α.val ∈ δ.val)
    (hF : GraphFunction F.val α.val (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val)
    (hd : Descending V₁ F α (actualHighPool M AC hΩ hΩK hU hK.1.1 Q))
    (hLocal : ∀ a b : GroundType V₁, K.val ∈ a.val → ZFSet.pair a.val b.val ∈ (J L).val →
      InternalSmallUnion V₁ α b) :
    ∃ q : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val,
      (∀ z, z ∈ code q ↔ UnionRows V₁ α F (actualHighPool M AC hΩ hΩK hU hK.1.1 Q) z) ∧
      (∀ (i : GroundType V₁) (p : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val),
        i.val ∈ α.val → ZFSet.pair i.val (code p) ∈ F.val → q ≤ p) := by
  let H := actualHighPool M AC hΩ hΩK hU hK.1.1 Q
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK.1.1
  let p₀ : GroundType V₁ := ⟨∅,empty_ground V₁ Z₁⟩
  have hT := PriorEastonAssembly.stage_data_transfer C M AC hΩ hΩK hU A L R hS
  have hQT := exact_conditions_transfer M AC hΩ hΩK hU Q A Ω L (bits C M) R hQ
  have hHQ (p : GroundType V₁) (hp : p.val ∈ H.val) :
      Condition V₁ p (J A) (J Ω) (J L) (J (bits C M)) (J R) ∧ HighOnly K.val p.val := by
    have h := (actualHighPool_spec M AC hΩ hΩK hU hK.1.1 Q p.val).1 hp
    exact ⟨(hQT p).1 h.1,h.2⟩
  have hω : (J Ω).val = KYFinalRank.ωSet :=
    (relativeJ_fixes_below AC hΩ hΩK hU hK.1.1 Ω hΩK).trans hΩ
  have hzω : (∅ : ZFSet.{u}) ∈ (J Ω).val := by
    rw [hω]
    exact (KYFinalRank.mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  have hCut (δ : GroundType V₁) (hδ : δ.val ∈ (J R).val) :
      Regular V₁ δ ∧ ∃ x : GroundType V₁, x.val ∈ δ.val := by
    obtain ⟨_,hw,hreg⟩ := (hT.cutoff δ).1 hδ
    have h : (∅ : ZFSet.{u}) ∈ δ.val := hw.elim
      (fun e => e ▸ hzω) (fun h => hreg.1.1.isTransitive.mem_trans hzω h)
    exact ⟨hreg,p₀,h⟩
  have hp₀ := (hHQ p₀ (actual_high_pool_top M AC hΩ hΩK hU hK hS hQ)).1
  obtain ⟨r,hr,hCond,hHigh⟩ := high_family_union_condition_at V₁ Z₁ (κ:=κt)
    hK.1.1 hα hle hF hd hHQ hCut hT.graph rfl hp₀ hLocal
  have hmr := (actualHighPool_spec M AC hΩ hΩK hU hK.1.1 Q r.val).2 ⟨(hQT r).2 hCond,hHigh⟩
  obtain ⟨q,hq⟩ := code_surjective hmr
  refine ⟨q,fun z => ?_,?_⟩
  · rw [hq]; exact hr z
  · intro i p hi hp
    apply (le_iff_code q p).2
    intro z hz
    rw [hq]
    let p' : GroundType V₁ := ⟨code p,(V₁).transitive (code_mem p) H.property⟩
    exact (hr z).2 ⟨i,p',hi,code_mem p,hp,hz⟩

#print axioms actual_high_tail_union_of_internal_local_at
end KYGroundModel.PriorEastonTransport
