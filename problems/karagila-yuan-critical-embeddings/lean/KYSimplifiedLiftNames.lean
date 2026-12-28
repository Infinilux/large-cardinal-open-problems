import KYSimplifiedLiftProjection
import KYPortableSameHeadImageMove
import KYPortableEndLiteralOrder

/-! The actual name layer of the simplified lifting theorem.  The ambient
old model owns the factor code and H, and the target model is included
as an end submodel.  This constructs the partial interpretation on all
target hereditarily symmetric names, not merely names in the image. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u v
noncomputable section
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (j : A → B)
variable (P G I Inc Act T H F : A)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.zero S N
local notation "Q" => e.map (j P)
local notation "GT" => e.map (j G)
local notation "IT" => e.map (j I)
local notation "CT" => e.map (j Inc)
local notation "ActT" => e.map (j Act)
local notation "d" => nativeValues R M P G I Inc Act
local notation "dt" => nativeValues S N (j P) (j G) (j I) (j Inc) (j Act)
local notation "SourceNames" => HSCode R nativeLanguage d
local notation "TargetNames" => HSCode S nativeLanguage dt

structure SimplifiedNameFactor : Prop where
  factor : CodedBijection R M (product R M P T) Q F
  diagonal : ∀ g, R g G → SplitDiagonal R M Q F ActT Act (e.map (j g)) g
  pullback : PullbackSupports R M GT IT CT G I Inc (e.map ∘ j)

variable (Cfg : SimplifiedNameFactor R M S e j P G I Inc Act T F)

include Cfg

theorem simplified_slice_HS (L : A) (proj : SplitProjection R M Q P H F L)
    (a : TargetNames) (s : A) (hs : Slice R M Q L (e.map a.val) s) :
    ClosedHS R M s P G I Inc Act z₀ := by
  have hNative := (PortableSlice.native_iff_closedHS S N (j P) (j G) (j I) (j Inc)
    (j Act) a.val).1 a.property
  have hEnd := end_closedHS S R N M e a.val (j P) (j G) (j I) (j Inc) (j Act) z₁ hNative
  rw [end_maps_zero S R N M e] at hEnd
  exact split_slice_hereditary R M (e.map ∘ j) Cfg.factor proj Cfg.diagonal Cfg.pullback hEnd hs

def simplified_slice (L : A) (proj : SplitProjection R M Q P H F L)
    (a : TargetNames) : SourceNames :=
  let s := sliceFun R M Q L (e.map a.val)
  ⟨s,(PortableSlice.native_iff_closedHS R M P G I Inc Act s).2
    (simplified_slice_HS R M S N e j P G I Inc Act T H F Cfg L proj a s
      (sliceFun_exact R M Q L (e.map a.val)))⟩

theorem simplified_slice_exact (L : A) (proj : SplitProjection R M Q P H F L)
    (a : TargetNames) :
    Slice R M Q L (e.map a.val)
      (simplified_slice R M S N e j P G I Inc Act T H F Cfg L proj a).val :=
  sliceFun_exact R M Q L (e.map a.val)

theorem simplified_slice_commutes (L : A) (proj : SplitProjection R M Q P H F L)
    (g : A) (hg : R g G) (a b : TargetNames)
    (h : PortableMove.Moves S N (j P) (j Act) (j g) z₁ a.val b.val) :
    PortableMove.Moves R M P Act g z₀
      (simplified_slice R M S N e j P G I Inc Act T H F Cfg L proj a).val
      (simplified_slice R M S N e j P G I Inc Act T H F Cfg L proj b).val := by
  have hOut := (end_moves_iff S R N M e (j P) (j Act) (j g) z₁ a.val b.val).2 h
  rw [end_maps_zero S R N M e] at hOut
  have typed : TypedProjection R M Q P L := fun q p _ h => ((proj q p).1 h).2.1
  have diagonal := split_diagonal_projection R M Cfg.factor proj (Cfg.diagonal g hg)
  exact slice_move_commutes R M Q P L ActT Act (e.map (j g)) g z₀ (e.map a.val)
    typed diagonal (e.map b.val) _ _ hOut
    (simplified_slice_exact R M S N e j P G I Inc Act T H F Cfg L proj a)
    (simplified_slice_exact R M S N e j P G I Inc Act T H F Cfg L proj b)

theorem exists_simplified_slice_map :
    ∃ L, ∃ f : TargetNames → SourceNames,
      SplitProjection R M Q P H F L ∧
      (∀ a, Slice R M Q L (e.map a.val) (f a).val) ∧
      ∀ g, R g G → ∀ a b,
        PortableMove.Moves S N (j P) (j Act) (j g) z₁ a.val b.val →
        PortableMove.Moves R M P Act g z₀ (f a).val (f b).val := by
  obtain ⟨L,hL,_⟩ := exists_split_projection R M Q P H F
  exact ⟨L,simplified_slice R M S N e j P G I Inc Act T H F Cfg L hL,hL,
    simplified_slice_exact R M S N e j P G I Inc Act T H F Cfg L hL,
    simplified_slice_commutes R M S N e j P G I Inc Act T H F Cfg L hL⟩

#print axioms simplified_slice_HS
#print axioms simplified_slice_commutes
#print axioms exists_simplified_slice_map
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
