import KYGlobalCollapseFromPure
import KYGlobalSequenceBridge
import KYActualGlobalQ41
import KYWBaseClosure

/-! Convert actual-source arbitrary-index global candidates in both
directions. The Q4.1 native no-closure result uses exactly the same real
W and κ. No external head or relative consistency step is produced here. -/

namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Set
open KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.GlobalUltrapowerSentence KYGroundModel.GlobalNativeCharts
  KYGroundModel.GlobalSequenceBridge KYGroundModel.GlobalCollapseFromPure
  KYGroundModel.GlobalTypedMeasure
open KYEastonCohen GroundConditions GroundRows KYFinalRank
open UniformSupportChoice.ActualNameBridge
open KaragilaYuan.InternalLos
open scoped FirstOrder Classical
noncomputable section
universe u

variable {κ : Cardinal.{u}}
variable (F : Set (GroundCondition κ)) (gF : OrdinaryGeneric (actualSource (κ:=κ)) F)
local notation "A" => actualSource (κ:=κ)
local notation "X" => actualWSet A F
abbrev actualPureCarrier (F : Set (GroundCondition κ)) :=
  carrier (actualSource (κ:=κ)).codeGround.arena (actualSource (κ:=κ)).chain F

local notation "B" => actualPureCarrier (κ:=κ) F

include gF in
theorem pure_noClosed_of_native
    (hNo : ∀ (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T),
      IsActualGlobalUltrapower F T e → GlobalCriticalAt F T e → ¬ RelativeCountablyClosed X T)
    (ω : X) (hω : ω.val=ωSet) :
    NoClosed B (actualIndex F gF) ω := by
  rintro ⟨K,U,⟨hCert,hChoice,hCrit⟩,hClosed⟩
  let hModel : GroundModelZF B := actualSource_W_modelOfZF F gF
  let I := Shrink.{u} ↥K.val
  let equiv := (equivShrink ↥K.val).symm
  let iota (i : I) : ZFSet.{u} := (equiv i).val
  have hi (z : ZFSet.{u}) : z∈K.val ↔ ∃ i, iota i=z := by
    constructor
    · intro hz
      refine ⟨equiv.symm ⟨z,hz⟩,?_⟩
      exact congrArg Subtype.val (equiv.apply_symm_apply _)
    · rintro ⟨i,rfl⟩
      exact (equiv i).property
  have hiK (i : I) : iota i∈K.val := (equiv i).property
  let O := WCodeOperations_of_modelOfZF (A).codeGround.arena (A).chain F hModel iota K hiK
  let C := WBaseClosure.baseClosure_of_modelOfZF (A).codeGround.arena (A).chain F hModel iota K hiK O
  let U' := internalMeasure (O:=O) hModel K U hi hCert.ultrafilter
  let T := globalCarrier B K U
  let e := nativeEmbedding (O:=O) hModel K U hi C hCert hChoice
  let c := actualCollapseMap (O:=O) hModel K U hi C hCert
  have hL : IsActualGlobalUltrapower F T e := by
    refine ⟨I,iota,K,U,hi,O,C,U',internalMeasure_same (O:=O) hModel K U hi hCert.ultrafilter,
      c,actualCollapseMap_injective hModel K U hi C hCert,?_,?_,?_,?_⟩
    · exact collapse_relation hModel K U hi C hCert
    · exact actualCollapseMap_predecessor hModel K U hi C hCert
    · exact (actualCollapseMap_range hModel K U hi C hCert).symm
    · exact nativeEmbedding_constant hModel K U hi C hCert hChoice
  have hc : GlobalCriticalAt F T e := by
    constructor
    · intro β hβ x hx
      have hm : x.val∈(actualIndex F gF).val := by
        rw [hx,show (actualIndex F gF).val=κ.ord.toZFSet from rfl,Ordinal.toZFSet_mem_toZFSet_iff]
        exact hβ
      exact (nativeEmbedding_literal hModel K U hi C hCert hChoice x x).mp (hCrit.1 x hm)
    · intro x hx
      have he : x=actualIndex F gF := Subtype.ext hx
      obtain ⟨y,_,hy,hd⟩ := hCrit.2
      have hp := (nativeEmbedding_literal hModel K U hi C hCert hChoice (actualIndex F gF) y).mp hd
      rw [he]
      have hp' : (e (actualIndex F gF)).val=y.val := hp
      exact fun hz => ZFSet.mem_irrefl _ ((hp'.symm.trans hz) ▸ hy)
  exact hNo T e hL hc (successorClosed_implies_relativeCountablyClosed B hModel hω hClosed)

include gF in
theorem pure_positive_of_native
    (T : Set ZFSet.{u}) (e : X ↪ₑ[memLanguage] T)
    (hLineage : IsActualGlobalUltrapower F T e) (hCrit : GlobalCriticalAt F T e)
    (hmoved : (e (actualIndex F gF)).val.IsOrdinal ∧ κ.ord.toZFSet∈(e (actualIndex F gF)).val) :
    PositiveWitness B false (actualIndex F gF) := by
  let hModel : GroundModelZF B := actualSource_W_modelOfZF F gF
  obtain ⟨I,idx,K,U,hi,O,C,U',same,c,ci,cm,ct,hT,diag⟩ := hLineage
  refine ⟨K,U,certificates_of_native hModel K U hi C U' same c ci cm ct,
    relationalChoice_of_native hModel K U hi C U' same c ci cm ct,?_,?_⟩
  · intro β hβ
    obtain ⟨α,hα,hβ'⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    apply (nativeDiagonal_iff hModel K U hi C U' same c ci cm ct β β).mpr
    exact (hCrit.1 α hα β hβ'.symm).symm.trans (diag β)
  · have hy : (e (actualIndex F gF)).val∈globalCarrier B K U := by
      have hr : (e (actualIndex F gF)).val∈Set.range c := hT ▸ (e (actualIndex F gF)).property
      exact (globalCarrier_eq_nativeRange hModel K U hi C U' same c ci cm ct).symm ▸ hr
    obtain ⟨y,he,_⟩ := hy
    refine ⟨y,he.symm ▸ hmoved.1,he.symm ▸ hmoved.2,?_⟩
    exact (nativeDiagonal_iff hModel K U hi C U' same c ci cm ct _ y).mpr (he.trans (diag _))

#print axioms pure_noClosed_of_native
#print axioms pure_positive_of_native


theorem no_admitted_injection_below_actual_cardinal (a : X)
    (ha : a.val∈(actualIndex F gF).val) :
    ¬ CriticalClosedBound.AdmittedInjection B (actualIndex F gF) a := by
  intro h
  obtain ⟨r,hr,hInj⟩ := h
  let k := actualIndex F gF
  have hk : k.val=κ.ord.toZFSet := rfl
  rw [show (actualIndex F gF).val=κ.ord.toZFSet from rfl] at ha
  obtain ⟨β,hβ,he⟩ := Ordinal.mem_toZFSet_iff.mp ha
  let j (x : ↥k.val) : ↥a.val :=
    ⟨Classical.choose (hr.total x.val x.property),(Classical.choose_spec (hr.total x.val x.property)).1⟩
  have hEdge (x : ↥k.val) : ZFSet.pair x.val (j x).val∈r.val :=
    (Classical.choose_spec (hr.total x.val x.property)).2
  have hJ : Function.Injective j := by
    intro x y hxy
    let x' : X := ⟨x.val,(B).transitive x.property k.property⟩
    let y' : X := ⟨y.val,(B).transitive y.property k.property⟩
    let z : X := ⟨(j x).val,(B).transitive (j x).property a.property⟩
    have hY := congrArg Subtype.val hxy
    have heq := hInj x' x.property y' y.property z (j x).property
      ⟨hEdge x,hY.symm ▸ hEdge y⟩
    exact Subtype.ext (congrArg (fun x : X => x.val) heq)
  have hLe := Cardinal.mk_le_of_injective hJ
  rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,hk,←he,Ordinal.card_toZFSet,
    Ordinal.card_toZFSet,Cardinal.card_ord] at hLe
  exact (not_lt_of_ge (Cardinal.lift_le.mp hLe)) (Cardinal.lt_ord.mp hβ)

include gF in
theorem actual_Q41_realizes_PhiKY_from_single_head
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀<κ) (hc : CompleteBelow U κ)
    (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) (hGCH : (2 : Cardinal.{u}) ^ κ=Order.succ κ) :
    realize (GroundMem (C:=B)) (PhiKY false) Axioms.emptyEnv := by
  obtain ⟨hModel,⟨T,_,_,_,e,hCrit,hmoved,_,_,μ,_,_,_,hli⟩,hNo⟩ :=
    actual_Q41_global_from_single_head F gF U hκ hc tails normal nonnull i₀ hGCH
  let Ω : X := ⟨_,CriticalSentenceParts.actual_omega_ground B hModel⟩
  have hcκ : UncountableCardinal B (actualIndex F gF) Ω := by
    refine ⟨ZFSet.isOrdinal_toZFSet _,Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Cardinal.omega0_lt_ord.mpr hκ),?_⟩
    exact no_admitted_injection_below_actual_cardinal F gF
  have hNative : IsActualGlobalUltrapower F T e :=
    isActualGlobalUltrapower_of_lineage F
      (fun i : κ.ord.ToType => i.toOrd.val.toZFSet) (actualIndex F gF) μ T e
      (by
        intro z
        rw [show (actualIndex F gF).val=κ.ord.toZFSet from rfl,Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨α,hα,he⟩
          let i : κ.ord.ToType := Ordinal.ToType.mk ⟨α,hα⟩
          exact ⟨i,(congrArg (fun y : Set.Iio κ.ord => y.val.toZFSet)
            (Ordinal.ToType.mk.symm_apply_apply ⟨α,hα⟩)).trans he⟩
        · rintro ⟨i,hi⟩
          exact ⟨i.toOrd.val,i.toOrd.property,hi⟩) hli
  exact (realize_PhiKY B hModel false).mpr
    ⟨actualIndex F gF,Ω,rfl,hcκ,pure_positive_of_native F gF T e hNative hCrit hmoved,
      pure_noClosed_of_native F gF hNo Ω rfl⟩

#print axioms actual_Q41_realizes_PhiKY_from_single_head

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
