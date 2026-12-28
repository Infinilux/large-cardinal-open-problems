import KYRemark32CriticalSupport
import KYOriginalTargetSlice
import KYPortableEndLiteralOrder

/-! All target short-supported names have an actual source short-supported
slice, after restricting stages above the support floor. This is the
name/symmetry step, not an assertion of lift elementarity or amenability. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1450000
noncomputable section
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N
variable {D Cuts κ lam B I C : A} (X : OriginalAction R M D Cuts)
local notation "d" => nativeValues R M X.Q X.G I C X.Act
local notation "dt" => nativeValues S N (j X.Q) (j X.G) (j I) (j C) (j X.Act)
local notation "A₀" => HSCode R nativeLanguage d
local notation "A₁" => HSCode S nativeLanguage dt

include elem in
theorem OriginalAction.original_target_short_slice_HS
    (hκ : CodedOrdinal R κ) (hLam : R lam κ)
    (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (σ : T) (reg : LiteralRegular S N σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (inc : OriginalIncidence R M I X.G C)
    (L : A) (typed : TypedProjection R M (E.map (j X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (E.map (j X.Q)) X.Q
      L (E.map (j X.Act)) X.Act (E.map (j g)) g)
    (a : A₁) (s : A) (hs : Slice R M (E.map (j X.Q)) L (E.map a.val) s) :
    ClosedHS R M s X.Q X.G I C X.Act z := by
  have fixZero := elementary_image_zero R M S N j elem
  obtain ⟨keys',supports',inc'⟩ := original_short_key_support_incidence_image R M S N j elem
    D B I X.G C lam fixZero keys supports inc
  have moves := X.image_moves_below_seed R M S N j elem hκ κCut below cofinal active σ reg.1.1 cut
  have sup := original_image_short_supportProjection R M S N E j elem
    D B X.Q X.G I C X.Act L κ lam σ hκ hLam reg cut fix keys' supports supports' inc' moves diagonal
  have oldHS := (PortableSlice.native_iff_closedHS S N (j X.Q) (j X.G) (j I) (j C) (j X.Act) a.val).1 a.property
  have mapped := end_closedHS S R N M E _ _ _ _ _ _ _ oldHS
  rw [end_maps_zero S R N M E] at mapped
  exact slice_closedHS R M (E.map (j X.Q)) X.Q L (E.map (j X.G)) (E.map (j I))
    (E.map (j C)) (E.map (j X.Act)) X.G I C X.Act z (E.map a.val) typed sup mapped s hs

include elem in
theorem OriginalAction.exists_original_target_short_slice
    (hκ : CodedOrdinal R κ) (hLam : R lam κ)
    (κCut : R κ Cuts) (below : sub R D κ)
    (cofinal : ∀ b, R b κ → ∃ a, R a D ∧ R b a)
    (active : ∀ a, R a D → R (InternalOmega.omega R M) a)
    (σ : T) (reg : LiteralRegular S N σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (inc : OriginalIncidence R M I X.G C)
    (L : A) (typed : TypedProjection R M (E.map (j X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (E.map (j X.Q)) X.Q
      L (E.map (j X.Act)) X.Act (E.map (j g)) g) :
    ∃ f : A₁ → A₀, ∀ a, Slice R M (E.map (j X.Q)) L (E.map a.val) (f a).val := by
  let f (a : A₁) : A₀ :=
    ⟨sliceFun R M (E.map (j X.Q)) L (E.map a.val),
      (PortableSlice.native_iff_closedHS R M X.Q X.G I C X.Act _).2
        (X.original_target_short_slice_HS R M S N E j elem hκ hLam κCut below
          cofinal active σ reg cut fix keys supports inc L typed diagonal a _
          (sliceFun_exact R M (E.map (j X.Q)) L (E.map a.val)))⟩
  exact ⟨f,fun a => sliceFun_exact R M (E.map (j X.Q)) L (E.map a.val)⟩

#print axioms OriginalAction.original_target_short_slice_HS
#print axioms OriginalAction.exists_original_target_short_slice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
