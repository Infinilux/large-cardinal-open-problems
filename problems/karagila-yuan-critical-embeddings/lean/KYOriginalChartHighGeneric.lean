import KYPortablePreparedHighGeneric

/-! Enumerate the normal chart's dense subsets for the original
forcing. The construction works from the exact prefix closure of its
own high factor; no successor-width Q4.2 closure assertion is reused. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic.PortableEaston
open PortableCandidate (Certificate diagonalMap)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

theorem source_owned_original_high_filter {Q J : A}
    {D T k anchor : Tgt} (AC : NamedChoice R M) (hU : CompleteMeasure R M K U)
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hN : PressesDown R M K U)
    (hGCH : realize R (Q42Theory.localGCHAt 0) (fun _ : Fin 1 => K))
    (hk : k.val = K) (hHigh : HighPool S N (j Q) T D k)
    (hAnchor : S anchor T)
    (close : ∀ θ W : Tgt,
      CodedSuccessorCard S N W k θ → CodedPrefixClosure S N θ T)
    (hQ : CodedInjection R M Q K J) :
    ∃ H, OwnedForcingFilter R T.val H ∧ R anchor.val H ∧
      ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  obtain ⟨W,Θ,G,hΘ,hG⟩ := coded_GCH_of_actual_local_formula R M hGCH
  obtain ⟨I,seed,_,hFix,_,V,Θt,hΘt,hΘeq⟩ := actual_chart_measured_cut R M C AC hU hK hω hN hΘ
  have ek : k = literalK R M seed := Subtype.ext hk
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU hK.1
  exact source_owned_chart_high_filter R M C AC seed hFix hΘ hΘeq
    (fun p hp => ((hHigh p).1 hp).1) hAnchor hQ hSq hG
    (close Θt V (ek.symm ▸ hΘt))

#print axioms source_owned_original_high_filter
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
