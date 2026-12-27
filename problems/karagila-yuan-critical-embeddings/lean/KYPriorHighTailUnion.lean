import KYPriorHighLocalSlices
import KYActualPriorProductGeneric

set_option maxHeartbeats 1400000
set_option Elab.async false

namespace KYGroundModel.PriorHighFamily
open GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonStages (Regular)
open KYGroundModel.PriorEastonTransport (HighOnly)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- Descending in reverse-inclusion order. Only comparisons of actual
rows of the owned family graph are used. -/
def Descending (F α Q : T) : Prop :=
  ∀ i j p q : T, i.val ∈ α.val → j.val ∈ α.val → p.val ∈ Q.val → q.val ∈ Q.val →
    ZFSet.pair i.val p.val ∈ F.val → ZFSet.pair j.val q.val ∈ F.val →
    i.val ∈ j.val → p.val ⊆ q.val

theorem union_valid_partial_high {κ α F Q A W L Bit R r : T}
    (hOrdinal : α.val.IsOrdinal) (hF : GraphFunction F.val α.val Q.val)
    (hd : Descending C F α Q)
    (hQ : ∀ p : T, p.val ∈ Q.val → Condition C p A W L Bit R ∧ HighOnly κ.val p.val)
    (hr : ∀ z, z ∈ r.val ↔ UnionRows C α F Q z) :
    Valid C r A W L Bit ∧ Partial C r ∧ HighOnly κ.val r.val := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨_,p,_,hp,_,hzp⟩ := (hr _).1 hz
    exact (hQ p hp).1.valid z hzp
  · intro a n i d b c hb hc
    obtain ⟨s,p,hs,hp,he₁,hb₁⟩ := (hr _).1 hb
    obtain ⟨t,q,ht,hq,he₂,hc₂⟩ := (hr _).1 hc
    rcases ZFSet.IsOrdinal.mem_trichotomous (hOrdinal.mem hs) (hOrdinal.mem ht) with h|h|h
    · exact (hQ q hq).1.functional a n i d b c (hd s t p q hs ht hp hq he₁ he₂ h hb₁) hc₂
    · have he : p.val = q.val := hF.single s.val p.val q.val he₁ (h.symm ▸ he₂)
      exact (hQ q hq).1.functional a n i d b c (he ▸ hb₁) hc₂
    · exact (hQ p hp).1.functional a n i d b c hb₁ (hd t s q p ht hs hq hp he₂ he₁ h hc₂)
  · intro z hz
    obtain ⟨_,p,_,hp,_,hzp⟩ := (hr _).1 hz
    exact (hQ p hp).2 z hzp

theorem no_slice_on_low {κ α F Q r a : T}
    (hQ : ∀ p : T, p.val ∈ Q.val → HighOnly κ.val p.val)
    (hr : ∀ z, z ∈ r.val ↔ UnionRows C α F Q z) (ha : κ.val ∉ a.val) :
    ¬ activeCode C r a := by
  rintro ⟨t,ht⟩
  obtain ⟨_,p,_,hp,_,hpt⟩ := (hr _).1 ht
  obtain ⟨b,x,hκ,he⟩ := hQ p hp _ hpt
  exact ha ((ZFSet.pair_inj.1 he).1.symm ▸ hκ)

include M in
theorem high_family_union_condition
    {κ α F Q A W L Bit R K empty : T}
    (hκ : κ.val.IsOrdinal) (hα : α.val.IsOrdinal)
    (hle : α.val ∈ κ.val ∨ α.val = κ.val)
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
  refine ⟨r,hr,⟨hv,hp,high_union_bounded C M hκ hle hF hQ hR hr,?_⟩,hh⟩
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

#print axioms high_family_union_condition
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
open KYGroundModel.PriorHighFamily (Descending InternalSmallUnion UnionRows high_family_union_condition)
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
theorem actual_high_tail_union_of_internal_local (hK : Regular C K)
    {A L R Q : GroundType C} (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (α F : GroundType V₁) (hα : α.val.IsOrdinal)
    (hle : α.val ∈ K.val ∨ α.val = K.val)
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
  obtain ⟨r,hr,hCond,hHigh⟩ := high_family_union_condition V₁ Z₁ (κ:=κt)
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

#print axioms actual_high_tail_union_of_internal_local
end KYGroundModel.PriorEastonTransport
