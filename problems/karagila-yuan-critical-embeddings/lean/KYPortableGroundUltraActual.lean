import KYPortableGroundUltraLos
import KYSyntacticInternalRankBounds

/-! The arbitrary-model literal reduced power with all rank and
Collection obligations discharged internally by ZF. It has no
external well-foundedness requirement and no collapse claim. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax Q42Theory
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice realize_namedChoice)
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A) {U : A}
variable (hU : CompleteMeasure R M K U)
local notation "H" => actual_internal_rank_bounds R M

abbrev ActualReduced := Reduced R M K H hU
def actualMem : ActualReduced R M K hU → ActualReduced R M K hU → Prop :=
  reducedMem R M K H hU
def actualClass : Representative R M K → ActualReduced R M K hU :=
  reducedClass R M K H hU
def actualDiagonal : A → ActualReduced R M K hU :=
  diagonal R M K H hU

theorem actual_los (AC : NamedChoice R M) {n}
    (φ : Formula n) (ρ : Fin n → Representative R M K) :
    realize (actualMem R M K hU) φ (actualClass R M K hU ∘ ρ) ↔
      LargeTrace R K U (evSet R φ ρ) :=
  literal_ground_los R M K H hU AC φ ρ

theorem actual_diagonal_elementary (AC : NamedChoice R M) {n}
    (φ : Formula n) (ρ : Fin n → A) :
    realize (actualMem R M K hU) φ (actualDiagonal R M K hU ∘ ρ) ↔ realize R φ ρ :=
  literal_ground_diagonal_elementary R M K H hU AC φ ρ

theorem actual_reduced_ZFC (AC : NamedChoice R M) :
    WModelOfZF (actualMem R M K hU) ∧
    realize (actualMem R M K hU) groundWellOrderingSentence Axioms.emptyEnv :=
  literal_ground_reduced_ZFC R M K H hU AC

theorem actual_reduced_realizes_prepared (hP : RealizesTheory R preparedTheory) :
    RealizesTheory (actualMem R M K hU) preparedTheory :=
  literal_ground_reduced_models_theory R M K H hU
    ((realize_namedChoice R M).1 ((realizes_prepared_iff R).1 hP).2.1) hP

/-- A concrete normal measure gives the very same literal quotient.
Normality is additional retained input for its critical-point/seed
properties, not an assumption needed by the first-order Łoś proof. -/
structure NormalReducedInput : Prop where
  choice : NamedChoice R M
  normal : PressesDown R M K U

theorem actual_normal_reduced_ZFC (A₀ : NormalReducedInput R M K (U:=U)) :
    (WModelOfZF (actualMem R M K hU) ∧
      realize (actualMem R M K hU) groundWellOrderingSentence Axioms.emptyEnv) ∧
    PressesDown R M K U :=
  ⟨actual_reduced_ZFC R M K hU A₀.choice,A₀.normal⟩

#print axioms actual_los
#print axioms actual_diagonal_elementary
#print axioms actual_reduced_ZFC
#print axioms actual_reduced_realizes_prepared
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

