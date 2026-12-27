import KYPriorActualQ41GlobalGCH
import KYPriorSourceInaccessible
import KYPriorActualQ41Pure
import KYPriorEastonSourceSystem

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Pure and semantic Q4.1 in the same native W. The actual source
system is chosen from the proper prior ground and normal measure.
No existence of an external ordinary head generic is asserted. -/

namespace KYGroundModel.PriorEastonPresentation
open Set KYForcingNames GroundDischarge GroundHS GroundForcing
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonTransport KYGroundModel.PriorGenericTransport
open KYGroundModel.ForcingTransfer (Presentation)
open KYGroundModel.ForcingTransfer.RelativeSeed (literalEnumerate literalEnumerate_exact)
open KYGroundModel.BoundedUltrapower KYGroundModel.Positive KYGroundModel.WBaseClosure
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open KYFinalRank
open KYGroundModel.PriorPureGlobal KYGroundModel.GlobalUltrapowerSentence
open KYGroundModel.GlobalNativeCharts
open scoped FirstOrder Classical
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hΩK : S.Ω.val ∈ S.K.val)
local notation "HEAD" => Typed X.Q.val

include AC hU hΩK in
theorem prior_actual_Q41_global_of_normal_measure_GCH
    {Θ B Pw G : GroundType C} (hΘ : SuccCard C B S.K Θ)
    (hPw : InternalPower C S.K Pw) (hG : Bij C G Θ Pw)
    (F : Set HEAD) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∃ A : Presentation HEAD (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ∃ _ordF : OrdinaryGeneric A F,
      let W := actualWSet A F
      ZFSyntax.WModelOfZF (@Mem W) ∧
      (∃ K₀ U₀ : W, K₀.val=S.K.val ∧
        ∃ N : Set ZFSet.{u}, TransitivePart N ∧ N⊆W ∧
          ZFSyntax.WModelOfZF (fun a b : N => a.val∈b.val) ∧
          ∃ e : W ↪ₑ[memLanguage] N,
            PriorGlobalCriticalAt A F S.K.val N e ∧
            ((e K₀).val.IsOrdinal ∧ K₀.val∈(e K₀).val) ∧
            (∀ d : W, ∃ target graph : W, target.val=(e d).val ∧
              ∀ z, z∈graph.val ↔ ∃ a : W, a.val∈d.val ∧ z=ZFSet.pair a.val (e a).val) ∧
            GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U₀ N e ∧
            ActualInternalUltrafilter K₀ U₀ ∧
            WCountablyComplete A.codeGround.arena A.chain F natSet U₀ ∧
            ¬ RelativeCountablyClosed W N) ∧
      ∀ (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N),
        PriorIsActualGlobalUltrapower A F N e → PriorGlobalCriticalAt A F S.K.val N e →
        ¬ RelativeCountablyClosed W N := by
  have hK := PriorSourceInaccessible.inaccessible_of_prior_normal_measure M AC S.exactOmega hΩK hU S.ordinal
  exact prior_actual_Q41_global_of_native_GCH S X AC hU hK hΘ hPw hG F gF

/-- The exact head-filter predicate exposed to the caller. -/
abbrev NativeQ41HeadGeneric (F : Set HEAD) : Prop := ExternalF C X.Q F

/-- Full semantic witnesses and the pure sentence hold simultaneously
on the same actual source symmetric model, not merely in two models. -/
def NativeQ41Result (F : Set HEAD) : Prop :=
    letI := actualMulAction S X
    ∃ A : Presentation HEAD (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      ∃ _ordF : OrdinaryGeneric A F,
      let W := actualWSet A F
      ZFSyntax.WModelOfZF (@Mem W) ∧
      realize (GroundMem (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F))
        (PhiKY false) Axioms.emptyEnv ∧
      (∃ K₀ U₀ : W, K₀.val=S.K.val ∧
        ∃ N : Set ZFSet.{u}, TransitivePart N ∧ N⊆W ∧
          ZFSyntax.WModelOfZF (fun a b : N => a.val∈b.val) ∧
          ∃ e : W ↪ₑ[memLanguage] N,
            PriorGlobalCriticalAt A F S.K.val N e ∧
            ((e K₀).val.IsOrdinal ∧ K₀.val∈(e K₀).val) ∧
            (∀ d : W, ∃ target graph : W, target.val=(e d).val ∧
              ∀ z, z∈graph.val ↔ ∃ a : W, a.val∈d.val ∧ z=ZFSet.pair a.val (e a).val) ∧
            GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U₀ N e ∧
            ActualInternalUltrafilter K₀ U₀ ∧
            WCountablyComplete A.codeGround.arena A.chain F natSet U₀ ∧
            ¬ RelativeCountablyClosed W N) ∧
      ∀ (N : Set ZFSet.{u}) (e : W ↪ₑ[memLanguage] N),
        PriorIsActualGlobalUltrapower A F N e → PriorGlobalCriticalAt A F S.K.val N e →
        ¬ RelativeCountablyClosed W N

include AC hU hΩK in
theorem prior_actual_Q41_global_pure_of_normal_measure_GCH
    {Θ B Pw G : GroundType C} (hΘ : SuccCard C B S.K Θ)
    (hPw : InternalPower C S.K Pw) (hG : Bij C G Θ Pw)
    (F : Set HEAD) (gF : NativeQ41HeadGeneric S X F) :
    NativeQ41Result S X F := by
  let := actualMulAction S X
  obtain ⟨A,hA,hEnc,hChain,ord,hZF,pos,neg⟩ :=
    prior_actual_Q41_global_of_normal_measure_GCH S X AC hU hΩK hΘ hPw hG F gF
  have pure : realize (GroundMem (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F))
      (PhiKY false) Axioms.emptyEnv := by
    obtain ⟨K₀,U₀,hK₀,N,_,_,_,e,crit,_,_,lineage,_,_,_⟩ := pos
    have ordK : K₀.val.IsOrdinal := hK₀.symm ▸ S.ordinal
    have literalCrit : LiteralCritical (C:=GlobalNativeCharts.carrier A.codeGround.arena A.chain F) K₀ e := by
      constructor
      · intro a ha
        obtain ⟨β,hβ,hval⟩ := Ordinal.mem_toZFSet_iff.mp (ordK.toZFSet_rank_eq.symm ▸ ha)
        exact crit.1 β (hK₀ ▸ hβ) a hval.symm
      · exact crit.2 K₀ hK₀
    have universal : NativeNoClosed A.codeGround.arena A.chain F K₀ := by
      intro I idx K' U' T e' hi cd ct
      have candidate : PriorIsActualGlobalUltrapower A F T e' := by
        obtain ⟨O,D,μ,rest⟩ := cd
        exact ⟨I,idx,K',U',hi,O,D,μ,rest⟩
      have hc : PriorGlobalCriticalAt A F S.K.val T e' := by
        constructor
        · intro β hβ a he
          apply ct.1 a
          rw [he,hK₀,← S.ordinal.toZFSet_rank_eq]
          exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβ
        · intro a ha
          have eq : a=K₀ := Subtype.ext (ha.trans hK₀.symm)
          exact eq.symm ▸ ct.2
      exact neg T e' candidate hc
    exact presented_PhiKY A F hZF K₀ K₀ U₀ ordK
      (literalEnumerate K₀.val) (literalEnumerate_exact K₀.val) N e lineage literalCrit universal
  exact ⟨A,hA,hEnc,hChain,ord,hZF,pure,pos,neg⟩

/-- A reusable actual native source system and its head forcing.
The function is conditional on a caller-supplied external ordinary head
generic; the system itself and its internally owned high filter are
not supplied by the caller. -/
structure ChosenNativeQ41Setup (Ω K : GroundType C) where
  system : System C M
  pool : PosetPool system
  exactOmega : system.Ω = Ω
  exactKappa : system.K = K
  emptyMem : (∅ : ZFSet.{u}) ∈ pool.Q.val
  realizeFromHead : ∀ F : Set (Typed pool.Q.val),
    NativeQ41HeadGeneric system pool F → NativeQ41Result system pool F

/-- Single native proper-prior entry point from a normal measure at κ
and GCH there. No externally supplied head generic is inferred. -/
theorem exists_chosen_native_Q41_setup (AC : GroundWellOrdering C)
    {Ω K U Θ B Pw G : GroundType C} (hΩ : Ω.val=KYFinalRank.ωSet)
    (hΩK : Ω.val ∈ K.val) (hKo : K.val.IsOrdinal)
    (hU : NormalOn C K U) (hΘ : SuccCard C B K Θ)
    (hPw : InternalPower C K Pw) (hG : Bij C G Θ Pw) :
    Nonempty (ChosenNativeQ41Setup (M:=M) Ω K) := by
  have hK := PriorSourceInaccessible.inaccessible_of_prior_normal_measure M AC hΩ hΩK hU hKo
  obtain ⟨S,X,hΩS,hKS,hEmpty⟩ := exists_native_system_of_inaccessible M Ω K hΩ hK
  refine ⟨⟨S,X,hΩS,hKS,hEmpty,?_⟩⟩
  intro F gF
  exact prior_actual_Q41_global_pure_of_normal_measure_GCH S X AC (hKS.symm ▸ hU)
    (hΩS.symm ▸ hKS.symm ▸ hΩK) (hKS.symm ▸ hΘ) (hKS.symm ▸ hPw) hG F gF

#print axioms exists_chosen_native_Q41_setup
#print axioms prior_actual_Q41_global_pure_of_normal_measure_GCH
#print axioms prior_actual_Q41_global_of_normal_measure_GCH
end KYGroundModel.PriorEastonPresentation
