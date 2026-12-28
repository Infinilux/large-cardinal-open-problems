import KYPortableSameHeadImageSupports
import KYPortableNativeImageContext
import KYPortableActualSourceModel

/-! Every native target HS name (not merely names in the image of j)
has an actual HS slice in the source on the same tail filter. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open PortableMove PortableEaston
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (J : A → B) (elem : Elementary R S J)
variable {D C Cuts K : A} (X : ActualSource R M D C Cuts K)
local notation "ω" => InternalOmega.omega R M
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M X.Q X.G ω X.Inc X.Act
local notation "t" => nativeValues S N (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act)
local notation "Names" => HSCode R nativeLanguage d
local notation "TargetNames" => HSCode S nativeLanguage t

include elem in
theorem actual_target_slice_HS
    (fix : ∀ a, R a K → e.map (J a)=a) (L : A)
    (typed : TypedProjection R M (e.map (J X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (e.map (J X.Q)) X.Q
      L (e.map (J X.Act)) X.Act (e.map (J g)) g)
    (a : TargetNames) (s : A) (hs : Slice R M (e.map (J X.Q)) L (e.map a.val) s) :
    ClosedHS R M s X.Q X.G ω X.Inc X.Act z := by
  have ωK := X.geometry.omegaKappa
  have fixedIdx : ∀ n, R n ω → e.map (J n)=n := fun n hn =>
    fix n (X.geometry.kappaInitial.1.1 n ω hn ωK)
  have fixz : e.map (J z)=z := fixedIdx z (InternalOmega.omega_inductive R M).1
  have zeroEq : e.map (InternalOmega.zero S N)=z :=
    (congrArg e.map (elementary_image_zero R M S N J elem)).symm.trans fixz
  have oldHS : ClosedHS S N a.val (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act)
      (InternalOmega.zero S N) :=
    (PortableSlice.native_iff_closedHS S N (J X.Q) (J X.G) (J ω) (J X.Inc) (J X.Act) _).1 a.property
  have mapped := end_closedHS S R N M e _ _ _ _ _ _ _ oldHS
  rw [zeroEq] at mapped
  exact slice_closedHS R M (e.map (J X.Q)) X.Q L (e.map (J X.G)) (e.map (J ω))
    (e.map (J X.Inc)) (e.map (J X.Act)) X.G ω X.Inc X.Act z (e.map a.val) typed
    (actual_image_supportProjection S R N M e J elem X.Q X.G ω X.Inc X.Act L (fix ω ωK) fixedIdx diagonal)
    mapped s hs

include elem in
def actual_target_slice
    (fix : ∀ a, R a K → e.map (J a)=a) (L : A)
    (typed : TypedProjection R M (e.map (J X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (e.map (J X.Q)) X.Q
      L (e.map (J X.Act)) X.Act (e.map (J g)) g) (a : TargetNames) : Names :=
  let s := sliceFun R M (e.map (J X.Q)) L (e.map a.val)
  ⟨s,(PortableSlice.native_iff_closedHS R M X.Q X.G ω X.Inc X.Act s).2
    (actual_target_slice_HS R M S N e J elem X fix L typed diagonal a s
      (sliceFun_exact R M (e.map (J X.Q)) L (e.map a.val)))⟩

theorem actual_target_slice_exact
    (fix : ∀ a, R a K → e.map (J a)=a) (L : A)
    (typed : TypedProjection R M (e.map (J X.Q)) X.Q L)
    (diagonal : ∀ g, R g X.G → DiagonalProjection R M (e.map (J X.Q)) X.Q
      L (e.map (J X.Act)) X.Act (e.map (J g)) g) (a : TargetNames) :
    Slice R M (e.map (J X.Q)) L (e.map a.val) (actual_target_slice R M S N e J elem X fix L typed diagonal a).val :=
  sliceFun_exact R M (e.map (J X.Q)) L (e.map a.val)

#print axioms actual_target_slice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
