import KYOriginalEastonAction
import KYPortableNativeActualZF

/-! The native symmetric-model construction works with the original
finite-row support incidence, rather than requiring an initial-block
filtration. Once incidence refinement and conjugation are supplied,
neither the source generic nor its ZF axioms are hypotheses. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF PortableMove KYGroundModel ZFSyntax
open FiniteRowTransfer
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1050000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (X : OriginalAction R M D Cuts)
variable (I Inc : A)
local notation "ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "Laws" => native_code_laws R M X.Q X.G I Inc X.Act
local notation "P" => Cond R nativeLanguage d
local notation "B" => codeFrame R nativeLanguage d Laws
local instance : Preorder P := codePreorder R nativeLanguage d Laws

theorem OriginalAction.native_actions (s : DirectedSupports R M X.G I Inc)
    (conj : ∀ g, R g X.G → ConjugatesSupports R M X.Q X.G I Inc X.Act g) :
    NativeConditionActions R M X.Q X.G I Inc X.Act := by
  let L := X.literalLaws R M I Inc conj
  refine ⟨s,?_⟩
  intro g hg
  obtain ⟨h,hh,hInv⟩ := L.inv g hg
  exact ⟨h,L.iso g hg,hInv,L.unique g hg,L.unique h hh,L.conjugates g hg,L.conjugates h hh⟩

theorem OriginalAction.identity_action
    (cutPos : ∀ δ, R δ Cuts → R zero δ)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a) :
    IdentityConditionAction R M X.Q X.G X.Act := by
  have hC (a : A) (ha : R a D) : ∃ L, Edge R X.L a L ∧ R zero L := by
    have hi := active a ha
    exact ⟨a,(X.width a a).2 ⟨ha,rfl⟩,hi.2.1.1.1 _ _ (InternalOmega.omega_inductive R M).1 hi.1⟩
  have id := exists_literal_group_identity R M (X.pool R M) X.groups cutPos hC
  exact ⟨zero,id,literal_action_identity R M (X.pool R M) X.actions id⟩

theorem OriginalAction.head_model_exists [Countable A]
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R zero δ)
    (active : ∀ a, R a D → R ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (s : DirectedSupports R M X.G I Inc)
    (conj : ∀ g, R g X.G → ConjugatesSupports R M X.Q X.G I Inc X.Act g) :
    ∃ (F : Set P) (hF : GenericOver (obligations B) F),
      WModelOfZF (genericMem B F hF) ∧
      (∃ p₀ : P, p₀.val = zero ∧ p₀ ∈ F) ∧
      ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E := by
  have orbit := X.orbit R M I Inc s.nonempty cut cutPos active conj
  let p₀ : P := ⟨zero,orbit.topCondition⟩
  obtain ⟨F,hp,hF,meet⟩ :=
    PortableCheck.exists_native_generic_meeting R M X.Q X.G I Inc X.Act p₀
  exact ⟨F,hF,native_generic_model_ZF_of_source R M X.Q X.G I Inc X.Act zero
    (X.native_actions R M I Inc s conj) orbit (X.identity_action R M cutPos active) p₀ F hF hp,
    ⟨p₀,rfl,hp⟩,meet⟩

#print axioms OriginalAction.head_model_exists
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
