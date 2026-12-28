import KYOriginalSourceModel
import KYOriginalSupportConjugation

/-! The original finite-coordinate, finite-row symmetric system, with
actual internally owned condition, group, support, and incidence sets.
The model existence theorem below has no supplied filter of supports
or source generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF PortableMove KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M

structure ExactSystem (D Cuts : A) where
  action : OriginalAction R M D Cuts
  keys : A
  I : A
  Inc : A
  keyRead : RowKeyPool R M D keys
  supportRead : ∀ e, R e I ↔ FiniteSupport R M keys e
  incidenceRead : OriginalIncidence R M I action.G Inc
  laws : PortableCohen.LiteralGroupLaws R M action.Q action.G I Inc action.Act
  commonSupport : PortableSlice.MeetSupports R M action.G I Inc
  cut : ∀ δ, R δ Cuts → CodedOrdinal R δ
  cutPos : ∀ δ, R δ Cuts → R zero δ
  active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a

theorem exists_exact_system (D Cuts : A)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R zero δ)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a) :
    Nonempty (ExactSystem R M D Cuts) := by
  obtain ⟨X⟩ := exists_original_action R M D Cuts
  have merge := original_add_compatible_merge R M X.width X.widths X.conditions active cut
  obtain ⟨B,I,Inc,keys,hI,inc,laws,meet⟩ := exists_original_support_tables R M X merge
  exact ⟨⟨X,B,I,Inc,keys,hI,inc,laws,meet,cut,cutPos,active⟩⟩

variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "Laws" => native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "B" => codeFrame R nativeLanguage d Laws
local instance : Preorder P := codePreorder R nativeLanguage d Laws

theorem ExactSystem.emptySupport : R zero Y.I :=
  (Y.supportRead _).mpr (finite_zero R M Y.keys)

theorem ExactSystem.directed : DirectedSupports R M Y.action.G Y.I Y.Inc :=
  ⟨⟨zero,Y.emptySupport R M⟩,Y.commonSupport⟩

theorem ExactSystem.orbit : OrbitAction R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act zero :=
  Y.action.orbit R M Y.I Y.Inc ⟨zero,Y.emptySupport R M⟩ Y.cut Y.cutPos Y.active Y.laws.conjugates

theorem ExactSystem.exists_ZF_source [Countable A] :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F),
      WModelOfZF (genericMem B F hF) ∧
      (∃ p₀ : P, p₀.val = zero ∧ p₀ ∈ F) ∧
      ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E :=
  Y.action.head_model_exists R M Y.I Y.Inc Y.cut Y.cutPos Y.active
    (Y.directed R M) Y.laws.conjugates

#print axioms exists_exact_system
#print axioms ExactSystem.exists_ZF_source
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
