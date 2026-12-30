import KYPortableNativeLiftedSeedCut
import KYPortableExactPositiveFromLift

/-! Apply the literal checked-seed argument to the genuine Easton
source and its actual same-head lifted quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice)
open PortableEaston PortableGroundUltrapower
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u v w
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D CC Cuts K U I : A} (S : ActualSource R M D CC Cuts K)
variable (C : PortableCandidate.Certificate R M K U)
local notation "Ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
local notation "vP" => nativeValues R M S.Q S.G Ω S.Inc S.Act
local notation "P" => Cond R nativeLanguage vP
local notation "BP" => codeFrame R nativeLanguage vP (native_code_laws R M S.Q S.G Ω S.Inc S.Act)
local instance : Preorder P := codePreorder R nativeLanguage vP (native_code_laws R M S.Q S.G Ω S.Inc S.Act)
local notation "QT" => ChartTarget (K:=K) (U:=U) R
local notation "QTmem" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "j₀" => PortableCandidate.diagonalMap R M C

/-- The actual same-head construction supplies the original Q4.2
positive clause, including the cardinal requirement, once the target
is embedded back by its actual end extension and the same-model graph
of the restricted lift is owned for every set. -/
theorem exact_positive_of_native_lift {T : Type v} {Y : Type w} [Preorder T]
    (hU : CompleteMeasure R M K U) (hN : PressesDown R M K U) (AC : NamedChoice R M)
    (seed₀ : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (BQ : Frame (P × T) Y) (F : Set P) (H : Set T)
    (f : GenericOver (obligations BP) F) (g : GenericOver (obligations BQ) (F ×ˢ H))
    (lift : SameHeadLift BP BQ F H) (meet : PortableBucket.MeetsGround R M S.Q S.G Ω S.Inc S.Act F)
    (ZFP : WModelOfZF (genericMem BP F f)) (ZFQ : WModelOfZF (genericMem BQ (F ×ˢ H) g))
    (p : P × T → QT) (nq : Y → QT)
    (reads : RootReader QTmem (chartTarget_ZF R M C) BQ (F ×ˢ H) g p nq)
    (top : P × T) (topIn : top ∈ F ×ˢ H) (topEq : p top=j₀ zero)
    (qInject : Function.Injective nq)
    (cq : QT → Y) (checks : ∀ y, PortableCheck.Check QTmem (p top) y (nq (cq y)))
    (names : ∀ a, nq (lift.names a)=j₀ a.val)
    (e : EndExtension (genericMem BQ (F ×ˢ H) g) (genericMem BP F f))
    (images : ∀ d : GenericModel BP F f, ∃ L, ∀ a b,
      Edge (genericMem BP F f) ZFP L a b ↔ genericMem BP F f a d ∧
        b=e.map (actualLiftQuotient BP BQ F H f g lift a)) :
    let ω := InternalOmega.omega (genericMem BP F f) ZFP
    let κ := classOf BP F f (ActualSource.checkName R M S K)
    realize (genericMem BP F f) (GlobalUltrapowerSentence.uncountableCardinalAt 1 0) ![ω,κ] ∧
      realize (genericMem BP F f) (GlobalUltrapowerSentence.positiveWitnessAt false 1) ![ω,κ] := by
  let memP := genericMem BP F f
  let memQ := genericMem BQ (F ×ˢ H) g
  let κ := classOf BP F f (ActualSource.checkName R M S K)
  let ω := InternalOmega.omega memP ZFP
  let σ := classOf BQ (F ×ˢ H) g (cq (literalK R M seed₀))
  let l := actualLiftQuotient BP BQ F H f g lift
  obtain ⟨ord,ωκ⟩ := ActualSource.checked_kappa_ordinal_omega R M S F f meet ZFP
  obtain ⟨inside,cut⟩ := checked_seed_of_native_lift R M S C hU hN seed₀ BQ F H f g lift meet
    p nq reads top topIn topEq qInject cq checks names
  have elem : Elementary memP memQ l := by
    intro n φ ρ
    exact exact_elementary_lift BP BQ F H f g lift φ ρ
  have choice (u : GenericModel BP F f) (m : CompleteMeasure memP ZFP κ u) :
      realize memP (UltrapowerChoiceSentence.choiceAt 0 1) ![κ,u] :=
    PortableBucket.native_UChoice R M S.Q S.G Ω S.Inc S.Act zero Ω
      (ActualSource.bucketActions R M S) F f meet ZFP rfl AC m ωκ
  obtain ⟨hκ,u,hu⟩ := exact_critical_witness_of_lift memP ZFP memQ ZFQ e l
    (K:=κ) elem ord ωκ σ inside cut images choice
  exact ⟨hκ,κ,u,hu⟩

#print axioms exact_positive_of_native_lift
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

