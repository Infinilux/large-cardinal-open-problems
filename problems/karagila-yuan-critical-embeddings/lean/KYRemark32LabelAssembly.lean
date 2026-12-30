import KYRemark32LabelAtoms
import KYRemark32LabelConjugacy

/-! The actual short label base, with normality, binary compatibility,
and every model-owned short common-support property. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge
open InternalAtomic.Remark32 (CommonSupportOfLength)
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1050000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z" => InternalOmega.zero R M
local notation "o" => InternalOmega.succ R M z
local notation "t" => InternalOmega.succ R M o
local notation "ω" => InternalOmega.omega R M

theorem OriginalAction.exists_short_support_tables {D Cuts lam : A}
    (X : OriginalAction R M D Cuts) (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hω : R ω lam) (pack : ShortOrdinalPacking R M lam)
    (merge : PortableCohen.CompatibleMerge R M X.Q) :
    ∃ B I Inc, RowKeyPool R M D B ∧
      (∀ e, R e I ↔ ShortRowKeys R M B lam e) ∧ OriginalIncidence R M I X.G Inc ∧
      R z I ∧ (∀ a ξ, R a D → R ξ a → R (single R M (pair R M a ξ)) I) ∧
      PortableCohen.LiteralGroupLaws R M X.Q X.G I Inc X.Act ∧
      PortableSlice.MeetSupports R M X.G I Inc ∧
      ∀ μ, R μ lam → CommonSupportOfLength R M μ X.G I Inc := by
  obtain ⟨B,keys⟩ := exists_rowKeyPool R M D
  obtain ⟨I,hI⟩ := exists_short_label_pool R M B lam
  obtain ⟨Inc,inc⟩ := exists_original_incidence R M I X.G
  have nn := InternalOmega.omega_inductive R M
  have inside (i : A) (hi : R i ω) : R i lam := reg.1.1.1 i ω hi hω
  have zlam := inside z nn.1
  have olam := inside o (nn.2 z nn.1)
  have tlam := inside t (nn.2 o (nn.2 z nn.1))
  have common (μ : A) (hμ : R μ lam) := common_support_of_short_labels R M AC reg hμ pack hI inc
  exact ⟨B,I,Inc,keys,hI,inc,empty_short_label R M hI zlam,short_label_atoms R M keys hI olam,
    X.literalLaws R M I Inc (fun _ hg => X.conjugatesShortLabels R M keys hI inc merge hg),
    meetSupports_of_two R M (common t tlam),common⟩

#print axioms OriginalAction.exists_short_support_tables
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
