
import KYLiteralGlobalFamily
import KYConcreteNegativeFromGround
import KYConcreteCriticalObstruction
import KYHighRow
import KYOrdinalAdmission

/-! The actual literal Easton negative obstruction from an arbitrary
W-coded elementary graph moving the critical ordinal. The graph is
a legitimate input, not a newly assumed admission theorem. -/
namespace KYFinalRank
open KYForcingNames UniformSupportChoice UniformSupportChoice.ActualNameBridge
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundOrbit
open KYGroundModel.GroundForcing KYGroundModel.GroundNameAction
open Cardinal KYEastonCohen KYCohenNames
open KaragilaYuan.MahloStages
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open FirstOrder
open scoped FirstOrder Classical

universe u
variable {μ : Cardinal.{u}}

noncomputable abbrev literalLocalCard (a : Active μ) := Order.succ (stageCard a)

theorem literalLocalInfinite (a : Active μ) : ℵ₀ ≤ literalLocalCard a :=
  (stageCard_mem a).2.1.aleph0_lt.le.trans (Order.le_succ _)

theorem literalCutoffsPositive : ∀ δ ∈ regularCutoffsThrough μ, ∃ β, β < δ := by
  intro δ hδ
  obtain ⟨c,hREG,_,rfl⟩ := hδ
  exact ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hREG.aleph0_le)⟩

noncomputable abbrev literalAllowedRows (μ : Cardinal.{u}) :=
  allowedRows (LocalIx (κ := μ)) (literalLocalCard (μ := μ))
    (literalStage (κ := μ)) (regularCutoffsThrough μ)
    (literalLocalInfinite (μ := μ)) (literalCutoffsPositive (μ := μ))

noncomputable abbrev literalSupport (μ : Cardinal.{u}) :=
  blockFix (LocalIx (κ := μ)) (literalAllowedRows μ)

noncomputable abbrev literalTop (μ : Cardinal.{u}) : GroundCondition μ :=
  topCondition (literalLocalInfinite (μ := μ)) (literalCutoffsPositive (μ := μ))

theorem literalStage_cofinal (hM : StationaryInaccessibleMahlo μ) :
    ∀ β < μ.ord, ∃ a : Active μ, β < literalStage a := by
  intro β hβ
  obtain ⟨c,hc,hib⟩ := activeStages_unbounded_of_mahlo hM β.card (Cardinal.lt_ord.mp hβ)
  let a : Active μ := equivShrink _ ⟨c,hc⟩
  have he : stageCard a=c := by
    change ((equivShrink.{u} ↥(activeStages μ)).symm ((equivShrink.{u} ↥(activeStages μ)) ⟨c,hc⟩)).val=c
    rw [Equiv.symm_apply_apply]
  refine ⟨a,?_⟩
  change β<(stageCard a).ord
  rw [he]
  exact Cardinal.lt_ord.mpr hib

theorem literalStage_lt (a : Active μ) : literalStage a < μ.ord :=
  Cardinal.ord_lt_ord.mpr (stageCard_mem a).1

theorem literalStage_inj : Function.Injective (literalStage (κ := μ)) :=
  fun _ _ h => stageCard_injective (Cardinal.ord_injective h)

theorem ordinalColumn_inj (a : Active μ) : Function.Injective (ordinalColumn a) :=
  fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective h))

/-- Any W-coded graph of an elementary embedding of the rank container
which fixes the lower ordinals and genuinely moves the critical
ordinal cannot have a relatively countably closed transitive target.
Neither a chosen high coordinate nor any chosen row value, ground
support index, or condition is an additional input. -/
theorem literal_negative_of_W_coded_critical_graph
    (hM : StationaryInaccessibleMahlo μ)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg))
    (K : Context (CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg)
      (conditionCode (κ := μ)) (literalSupport μ))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set (GroundCondition μ)) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p∈Γ → p≤q → q∈Γ)
    (dir : ∀ {p q}, p∈Γ → q∈Γ → ∃ r∈Γ, r≤p ∧ r≤q)
    (meet : ∀ E∈GroundConditionSets (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg) conditionCode,
      (∀ q : GroundCondition μ, ∃ r≤q, r∈E) → ∃ q∈Γ, q∈E) :
    let C := CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg
    let W := ConcreteW C.arena (literalAllowedRows μ) Γ
    ∀ (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W μ.ord ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W μ.ord) (β : Ordinal.{u}), β<μ.ord →
          b.val=β.toZFSet → (e b).val=b.val) →
      (∃ k : rankPart W μ.ord, k.val=μ.ord.toZFSet ∧ (e k).val≠k.val) →
      ∀ G∈W, RepresentsElementaryGraph e G → ¬ RelativeCountablyClosed W N := by
  intro C W N hN e hfix hmove G hG hgraph
  let L := literalAllowedRows μ
  let H := literalSupport μ
  let top := literalTop μ
  let enc := conditionCode (κ := μ)
  have ht : top∈Γ := by
    obtain ⟨p,hp⟩ := hn
    exact up hp (top_greatest _ _ p)
  have hTop (g : Rows (LocalIx (κ := μ))) : g • top=top := smul_top _ _ g
  obtain ⟨k,hk,hMove⟩ := hmove
  have hκGround : μ.ord.toZFSet∈C.ground := ordinal_in_ground C
    (GroundRank.rankGround_of_groundZF C M) (acceptable H) Γ _
      (hk ▸ k.property.1) (ZFSet.isOrdinal_toZFSet _)
  have hPEq : K.poset.conditions.val=forcingCode μ := by
    apply ZFSet.ext
    intro x
    exact ⟨fun h => ZFSet.mem_range.mpr (K.poset.exactCode x h),fun h => by
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
      exact K.poset.complete p⟩
  have hP : forcingCode μ∈C.ground := hPEq ▸ K.poset.conditions.property
  have hωGround : ωSet∈C.ground := omega_eq_ωSet ▸ actual_omega_in_ground C M
  let DC := CanonicalDecoder.rootCoding enc conditionCode_injective Vg hVg
    K.poset.conditions.val K.poset.conditions.property K.poset.complete
  obtain ⟨admC,⟨raw⟩⟩ := literalGlobalFamily_and_zeroSelectedBits_of_groundPoset C M DC top rfl hP hκGround hωGround
  have hStageGround : coordinateSet (literalStage (κ := μ))∈C.ground :=
    literalStageSet_ground_of_forcingCode C M top hκGround hP
  have hκ : KYRankGraph.SuccClosed μ.ord :=
    fun h => (Cardinal.isSuccLimit_ord hM.1.aleph0_lt.le).succ_lt h
  have hω : Ordinal.omega0<μ.ord := by
    rw [←Cardinal.ord_aleph0]
    exact Cardinal.ord_lt_ord.mpr hM.1.aleph0_lt
  let code := ordinalColumn (κ := μ)
  let sel := literalZeroSelector (κ := μ)
  let γ := fun a : Active μ => (literalLocalCard a).ord
  have hγ (a : Active μ) : γ a<μ.ord :=
    Cardinal.ord_lt_ord.mpr (hM.1.isSuccLimit.succ_lt (stageCard_mem a).1)
  have hγω (a : Active μ) : Ordinal.omega0≤γ a := by
    rw [←Cardinal.ord_aleph0]
    exact Cardinal.ord_le_ord.mpr (literalLocalInfinite a)
  have hc (a : Active μ) (d : LocalIx a) : (code a d).rank<γ a := by
    change d.toOrd.val.toZFSet.rank<_
    rw [Ordinal.rank_toZFSet]
    exact d.toOrd.property
  have hI (a : Active μ) : literalLocalCard a ≤ #(LocalIx a) := by
    rw [show #(LocalIx a) = (literalLocalCard a).ord.card from Cardinal.mk_toType _,Cardinal.card_ord]
  have groundAction (g : L) (x : Name (GroundCondition μ)) (hx : C.arena.admits x) :
      C.arena.admits (g • x) :=
    canonicalGround_smul_admitted enc conditionCode_injective Vg hVg M g
      (K.actions.specialize C enc H K.supports g) x hx
  obtain ⟨t⟩ := canonicalSelectorCodes_from_valueIncidence C M DC top raw hStageGround hωGround K.poset.exactCode
  have admF (n : ℕ) : C.arena.admits (canonicalPick top code sel n) := by
    obtain ⟨f,hf⟩ := t.defined n
    obtain ⟨j,hj,hdec⟩ := t.correct _ _ hf
    have hnj : n=j := natSet_inj hj
    exact ⟨f,(GroundHS.pair_components_ground C t.table.property hf).2,hnj.symm ▸ hdec⟩
  have r : CanonicalReady C.arena L Γ μ.ord top code sel :=
    concreteCanonicalReady C.arena L ht hTop hκ literalStage_lt code γ hγ hγω hc sel
      (GroundCheck.arbitrary_checkName_admitted C M DC top hStageGround) admC admF
      (fun n g => groundAction g _ (admF n))
  let coord : rankPart W μ.ord := ⟨coordinateSet literalStage,r.coord_mem⟩
  let family : rankPart W μ.ord := ⟨Name.val Γ (globalFamily top code),r.family_mem⟩
  let f : rankPart W μ.ord := ⟨Name.val Γ (canonicalPick top code sel 0),r.pick_mem 0⟩
  let i : rankPart W μ.ord := ⟨(0 : Ordinal.{u}).toZFSet,
    ordinal_rankPart C.arena L ht hTop bot_le
      (GroundCheck.arbitrary_checkName_admitted C M DC top
        (C.transitive (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω)) hκGround))⟩
  have hSel : SelectsAtEveryCoord coord.val family.val f.val i.val := by
    change SelectsAtEveryCoord _ _ _ (0 : Ordinal.{u}).toZFSet
    rw [show (0 : Ordinal.{u}).toZFSet=natSet 0 from (by simp [natSet])]
    exact canonical_source_selects ht code sel 0
  have hW : TransitivePart W := evalW_trans C.arena H Γ
  obtain ⟨ζ,η,d,hη,hηOrd,hhigh,hd⟩ := high_row_from_critical hW hN e
    coord k family f i hk hMove hfix (hk.symm ▸ coordinateSet_subset literalStage literalStage_lt)
    (hk.symm ▸ coordinateSet_unbounded literalStage (literalStage_cofinal hM)) hSel
  have hPairW := hW ((hgraph coord (e coord).val).mpr rfl) hG
  have hMinorW := hW (show ({coord.val,(e coord).val} : ZFSet.{u}) ∈
    ZFSet.pair coord.val (e coord).val from ZFSet.mem_pair.mpr (Or.inr rfl)) hPairW
  have hValueW := hW (ZFSet.mem_pair.mpr (Or.inr rfl)) hMinorW
  have hηGround := ordinal_in_ground C (GroundRank.rankGround_of_groundZF C M)
    (acceptable H) Γ η.val (hW hη hValueW) (hηOrd.symm ▸ ZFSet.isOrdinal_toZFSet ζ)
  obtain ⟨E,⟨b,hb,hdec⟩,hsE,hval⟩ := hG
  obtain ⟨m,hm⟩ := ((Name.hs_iff _ _).mp hsE).1
  have hfixE : ∀ g∈H m, g • E=E := fun g hg => MulAction.mem_stabilizer_iff.mp (hm hg)
  have hκcut : μ.ord∈regularCutoffsThrough μ := ⟨μ,hM.1.isRegular,le_rfl,rfl⟩
  exact concrete_N_not_countablyClosed_from_actual_coded_ground
    (literalLocalInfinite (μ := μ)) (literalCutoffsPositive (μ := μ))
    enc conditionCode_injective Vg hVg M K groupInj Γ hn up dir meet
    hκGround hStageGround hκ literalStage_lt literalStage_inj hκcut hω code sel hI hI ordinalColumn_inj
    r admC N hN e hfix η hη hηOrd hhigh d hd m top ht ⟨b,hb⟩ E hdec hηGround hsE hfixE
    (hval.symm ▸ hgraph) raw

open Filter KaragilaYuan.NormalMeasureMahlo KaragilaYuan.GroundUltrapower

/-- The standard nonprincipal complete normal measure yields the
Mahlo/cofinal-stage fact used by the negative theorem. -/
theorem literal_negative_of_W_coded_normal_measure
    (U : Ultrafilter μ.ord.ToType) (hμ : ℵ₀<μ)
    (hc : KaragilaYuan.GroundUltrapower.CompleteBelow U μ)
    (hnon : ∀ i : μ.ord.ToType, ({i} : Set μ.ord.ToType) ∉ (U : Filter μ.ord.ToType))
    (hnorm : PressingDown U)
    (Vg : Set ZFSet.{u}) (hVg : ∀ {a b}, a∈b → b∈Vg → a∈Vg)
    (M : GroundModelZF (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg))
    (K : Context (CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg)
      (conditionCode (κ := μ)) (literalSupport μ))
    (groupInj : Function.Injective K.supports.groupCode)
    (Γ : Set (GroundCondition μ)) (hn : Γ.Nonempty)
    (up : ∀ {p q}, p∈Γ → p≤q → q∈Γ)
    (dir : ∀ {p q}, p∈Γ → q∈Γ → ∃ r∈Γ, r≤p ∧ r≤q)
    (meet : ∀ E∈GroundConditionSets (CanonicalDecoder.codedGround (conditionCode (κ := μ))
      conditionCode_injective Vg hVg) conditionCode,
      (∀ q : GroundCondition μ, ∃ r≤q, r∈E) → ∃ q∈Γ, q∈E) :
    let C := CanonicalDecoder.codedGround (conditionCode (κ := μ)) conditionCode_injective Vg hVg
    let W := ConcreteW C.arena (literalAllowedRows μ) Γ
    ∀ (N : Set ZFSet.{u}) (_hN : TransitivePart N) (e : rankPart W μ.ord ↪ₑ[memLanguage] N),
      (∀ (b : rankPart W μ.ord) (β : Ordinal.{u}), β<μ.ord →
          b.val=β.toZFSet → (e b).val=b.val) →
      (∃ k : rankPart W μ.ord, k.val=μ.ord.toZFSet ∧ (e k).val≠k.val) →
      ∀ G∈W, RepresentsElementaryGraph e G → ¬ RelativeCountablyClosed W N :=
  literal_negative_of_W_coded_critical_graph
    (stationaryInaccessibleMahlo_of_normal_measure U hμ hc hnon hnorm) Vg hVg M K groupInj Γ hn up dir meet

#print axioms KYFinalRank.literal_negative_of_W_coded_critical_graph
#print axioms KYFinalRank.literal_negative_of_W_coded_normal_measure
end KYFinalRank

