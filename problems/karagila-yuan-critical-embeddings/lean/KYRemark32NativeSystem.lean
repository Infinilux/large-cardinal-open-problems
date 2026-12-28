import KYRemark32CompleteLabels
import KYRemark32Closure

/-! The concrete widened symmetry system uses the same group of literal
row permutations on the restricted Easton condition set. Neither its
forcing closure nor its support completeness is assumed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax GroundHS GroundDischarge PortableMove
open InternalAtomic.Remark32 (CommonSupportOfLength)
open KYGroundModel.PortableMeasure (NamedChoice)
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M

structure ShortSystem {D Cuts : A} (X : OriginalAction R M D Cuts) (B I Inc lam : A) : Prop where
  keys : RowKeyPool R M D B
  short : ∀ e, R e I ↔ ShortRowKeys R M B lam e
  incidence : OriginalIncidence R M I X.G Inc
  seed : R z I
  atoms : ∀ a ξ, R a D → R ξ a → R (single R M (pair R M a ξ)) I
  group : PortableCohen.LiteralGroupLaws R M X.Q X.G I Inc X.Act
  orbit : OrbitAction R M X.Q X.G I Inc X.Act z
  meet : PortableSlice.MeetSupports R M X.G I Inc
  complete : ∀ μ, R μ lam → CommonSupportOfLength R M μ X.G I Inc
  closed : CodedPrefixClosure R M lam X.Q

theorem OriginalAction.exists_actual_short_system {D Cuts lam : A}
    (X : OriginalAction R M D Cuts) (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hω : R ω lam) (above : ∀ a, R a D → R lam a)
    (cut : ∀ δ, R δ Cuts → R z δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (stage : ∀ α, R α D → R ω α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α) :
    ∃ B I Inc, ShortSystem R M X B I Inc lam := by
  have act (a : A) (ha : R a D) : R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a :=
    ⟨(stage a ha).1,(realize_literalRegular R M 0 _).1 (stage a ha).2.1 |>.1,(stage a ha).2.2⟩
  have order (δ : A) (hd : R δ Cuts) : CodedOrdinal R δ :=
    ((realize_literalRegular R M 0 _).1 (cut δ hd).2).1.1
  have pos (δ : A) (hd : R δ Cuts) : R z δ := (cut δ hd).1
  have merge := original_add_compatible_merge R M X.width X.widths X.conditions act order
  obtain ⟨B,I,Inc,hB,hI,inc,seed,atoms,group,meet,complete⟩ :=
    X.exists_actual_complete_short_support_tables R M AC reg hω merge
  have orb := X.orbit R M I Inc ⟨z,seed⟩ order pos act
    (fun _ hg => X.conjugatesShortLabels R M hB hI inc merge hg)
  have stage' (α : A) (hα : R α D) : R z α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α :=
    ⟨(act α hα).2.1.1.1 _ _ (InternalOmega.omega_inductive R M).1 (stage α hα).1,(stage α hα).2⟩
  have closed := original_restricted_easton_closed R M AC reg.1.1 X.conditions X.width above cut stage'
  exact ⟨B,I,Inc,hB,hI,inc,seed,atoms,group,orb,meet,complete,closed⟩

#print axioms OriginalAction.exists_actual_short_system
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
