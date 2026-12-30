import KYOriginalSupportProjection
import KYOriginalSupportTransport
import KYPortableActualTargetSlice

/-! Every name with original target hereditary symmetry has a genuine
old-head name on the same high filter. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N

include elem in
theorem OriginalAction.original_target_slice_HS {D Cuts κ B I C : A}
    (X : OriginalAction R M D Cuts) (hκ : CodedInitial R M κ)
    (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (hω : R (InternalOmega.omega R M) κ)
    (σ : T) (hσ : CodedOrdinal S σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G C)
    (L : A) (typed : TypedProjection R M (E.map (j X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (E.map (j X.Q)) X.Q
      L (E.map (j X.Act)) X.Act (E.map (j g)) g)
    (a : HSCode S nativeLanguage (nativeValues S N (j X.Q) (j X.G) (j I) (j C) (j X.Act)))
    (s : A) (hs : Slice R M (E.map (j X.Q)) L (E.map a.val) s) :
    ClosedHS R M s X.Q X.G I C X.Act z := by
  have hzκ := hκ.1.1 _ _ (InternalOmega.omega_inductive R M).1 hω
  have fixZero := elementary_image_zero R M S N j elem
  have eZero := (congrArg E.map fixZero).symm.trans (fix z hzκ)
  obtain ⟨keys',supports',inc'⟩ := original_rowKey_support_incidence_image R M S N j elem
    D B I X.G C fixZero keys supports inc
  have σne : ∃ y, S y σ := ⟨j z,(cut _).2 ⟨z,hzκ,rfl⟩⟩
  have σsucc (b : T) (hb : S b σ) : S (InternalOmega.succ S N b) σ := by
    obtain ⟨β,hβ,rfl⟩ := (cut b).1 hb
    rw [← elementary_image_succ R M S N j elem]
    exact (cut _).2 ⟨_,PortableCohen.internal_initial_succ_closed R M hκ hω hβ,rfl⟩
  have moves := X.image_moves_below_seed R M S N j elem hκ.1 κCut below cofinal active σ hσ cut
  have sup := original_image_supportProjection R M S N E j elem
    D B X.Q X.G I C X.Act L κ σ hσ σne σsucc cut fix fixZero keys' supports supports' inc' moves diagonal
  have oldHS := (PortableSlice.native_iff_closedHS S N (j X.Q) (j X.G) (j I) (j C) (j X.Act) a.val).1 a.property
  have mapped := end_closedHS S R N M E _ _ _ _ _ _ _ oldHS
  rw [eZero] at mapped
  exact slice_closedHS R M (E.map (j X.Q)) X.Q L (E.map (j X.G)) (E.map (j I))
    (E.map (j C)) (E.map (j X.Act)) X.G I C X.Act z (E.map a.val) typed sup mapped s hs

include elem in
def OriginalAction.original_target_slice {D Cuts κ B I C : A}
    (X : OriginalAction R M D Cuts) (hκ : CodedInitial R M κ)
    (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (hω : R (InternalOmega.omega R M) κ)
    (σ : T) (hσ : CodedOrdinal S σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G C)
    (L : A) (typed : TypedProjection R M (E.map (j X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (E.map (j X.Q)) X.Q
      L (E.map (j X.Act)) X.Act (E.map (j g)) g)
    (a : HSCode S nativeLanguage (nativeValues S N (j X.Q) (j X.G) (j I) (j C) (j X.Act)))

    : HSCode R nativeLanguage (nativeValues R M X.Q X.G I C X.Act) := by
  let s := sliceFun R M (E.map (j X.Q)) L (E.map a.val)
  refine ⟨s,(PortableSlice.native_iff_closedHS R M X.Q X.G I C X.Act s).2 ?_⟩
  exact X.original_target_slice_HS R M S N E j elem hκ κCut below cofinal active hω
    σ hσ cut fix keys supports inc L typed diagonal a s
    (sliceFun_exact R M (E.map (j X.Q)) L (E.map a.val))

include elem in
theorem OriginalAction.original_target_slice_exact {D Cuts κ B I C : A}
    (X : OriginalAction R M D Cuts) (hκ : CodedInitial R M κ)
    (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (hω : R (InternalOmega.omega R M) κ)
    (σ : T) (hσ : CodedOrdinal S σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G C)
    (L : A) (typed : TypedProjection R M (E.map (j X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (E.map (j X.Q)) X.Q
      L (E.map (j X.Act)) X.Act (E.map (j g)) g)
    (a : HSCode S nativeLanguage (nativeValues S N (j X.Q) (j X.G) (j I) (j C) (j X.Act)))

    : Slice R M (E.map (j X.Q)) L (E.map a.val)
      (X.original_target_slice R M S N E j elem hκ κCut below cofinal active hω
        σ hσ cut fix keys supports inc L typed diagonal a).val :=
  sliceFun_exact R M (E.map (j X.Q)) L (E.map a.val)

#print axioms OriginalAction.original_target_slice_HS
#print axioms OriginalAction.original_target_slice_exact
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

