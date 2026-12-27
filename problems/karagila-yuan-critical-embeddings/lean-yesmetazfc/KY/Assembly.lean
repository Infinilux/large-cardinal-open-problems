import KY.InternalTruth
import KY.MeasuredGeneric
import KY.FiniteTransfer
/-! Endpoints without an external well-foundedness hypothesis. The inputs
which describe the realization of the symmetric system are explicit. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

open InnerModel Internal LargeCardinal
variable {M : Structure.{u}} {N : Structure.{v}} {Z : M.Models ZF} {W : N.Models ZF}

namespace RealLift
variable (L : RealLift Z W) {ω κ X V A C : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure CriticalAt (κ : M.Domain) : Prop where
  amenable : Amenable Z L.π
  ordinal : M.IsOrdinal κ
  moved : κ ≠ L.π κ
  fixed : ∀ x, M.mem x κ → L.π x = x

variable (crit : L.CriticalAt κ) (hw : M.IsOmega ω) (wk : M.mem ω κ)
include crit hw wk

theorem segment (tx : M.TransitiveSet X) (kx : M.mem κ X) :
    ∃ j, RankMap I ω κ X (L.π X) j (L.π κ) ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ L.π x = y := by
  have fix := fun n hn => crit.fixed n (crit.ordinal.transitive ω wk n hn)
  obtain ⟨j,pure,graph⟩ := L.restrict hw (crit.fixed _ wk) fix crit.amenable ⟨_,kx⟩
  refine ⟨j,⟨pure,BoundedMap.trans L.bounded tx,crit.ordinal,kx,
    BoundedMap.ordinal Z L.bounded crit.ordinal,(graph _ _).mpr ⟨kx,rfl⟩,
    crit.moved,fun x hx => (graph _ _).mpr ⟨tx κ kx x hx,crit.fixed x hx⟩⟩,graph⟩

theorem coherent : ∃ F, RestrictionsCode I ω κ F := by
  obtainₛ P, hp := ⟪𝒫(κ)⟫
  obtain ⟨F,_,read⟩ := crit.amenable P
  refine ⟨F,fun D => ?_⟩
  obtainₛ B, hb := ⟪{D,P}⟫
  obtain ⟨δ,T,rank,lim,bt,_⟩ := ZF.lr_closed_layer_l I Z hw [] B
  have tt := v_transitive_l I rank
  have pt := tt B bt P ((hb P).mpr (.inr rfl))
  have kt := tt P pt κ ((hp κ).mpr (fun _ h => h))
  obtain ⟨j,map,gr⟩ := L.segment crit hw wk tt kt
  refine ⟨δ,T,L.π T,j,L.π κ,rank,lim,tt B bt D ((hb D).mpr (.inl rfl)),map,
    fun a sub b => ?_⟩
  rw [gr,read]
  have ap := (hp a).mpr sub
  exact ⟨fun h => ⟨ap,h.2⟩,fun h => ⟨tt P pt a ap,h.2⟩⟩

/-- Build the ground-language construction certificate from one
amenable lift into a transitive inner target and the support action. -/
theorem construct (rank : V_d I κ V) (pow : M.IsPowerSetOf X V)
    (sub : M.MemberSubset A κ) (cof : Cof κ A)
    (s : Action M ω κ A) (r : s.Interpretation) (c : s.Cohen Z V C)
    (ground : r.ground (s.Orbit c.base)) : Construction I := by
  have kx := (pow κ).mpr (ZF.v_ordinal_subset_l I Z rank)
  obtain ⟨j,map,_⟩ := L.segment crit hw wk (transPower Z rank pow) kx
  obtain ⟨F,hF⟩ := L.coherent crit hw wk
  have lim := lowerBound Z hw rank pow ⟨L.π X,j,L.π κ,map⟩
  obtain ⟨O,data⟩ := s.makeData c r ground (lim.regular_l I Z).isLimitOrdinal sub cof rank pow
  exact ⟨ω,κ,V,X,F,A,C,O,hw,rank,pow,⟨_,_,_,map⟩,hF,s.layers r,
    sub,cof,data.low,data.indices,data.family,data.graph,s.noChoice c,
    data.inhabited,data.selectors,data.agree⟩
end RealLift

open Guarded

/-- The target of the elementary lift satisfies every ZF schema as
soon as the source guarded model does. -/
theorem elementaryZF {f : M.Domain → N.Domain} (el : Pe_d f)
    (z : M.Models ZF) (ext : Extensional N) : N.Models ZF := by
  obtain ⟨a⟩ := M.nonempty
  refine ⟨ext,fun s hs g => ?_⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a⟩
  exact (Formula.closed_env_l _ s.freeClosed (ρ := image_env_l f ρ)
    (η := ⟨Fin.elim0,g⟩) (funext fun i => Fin.elim0 i)).mp
    ((el _ s.freeClosed ρ).mp (z.2 s hs ρ.free))

/-- The still-needed realization data are set out without including
a proof of nonclosure, a measure on W, or a critical rank graph. -/
structure Realization (Z : M.Models ZF) (W : N.Models ZF) (L : RealLift Z W) where
  ω : M.Domain
  κ : M.Domain
  V : M.Domain
  X : M.Domain
  A : M.Domain
  C : M.Domain
  hw : M.IsOmega ω
  wk : M.mem ω κ
  crit : L.CriticalAt κ
  rank : V_d (kp_pair_l (ZF.modelsKP Z)) κ V
  pow : M.IsPowerSetOf X V
  sub : M.MemberSubset A κ
  cof : Cof κ A
  s : Action.{u,u,u} M ω κ A
  r : s.Interpretation
  c : s.Cohen Z V C
  ground : r.ground (s.Orbit c.base)

theorem realizeTarget {L : RealLift Z W} (d : Realization Z W L) :
    M.Models Target ∧ ∃ (ω κ V U : M.Domain) (up : Ultrapower Z κ U),
      M.IsOmega ω ∧ V_d (kp_pair_l (ZF.modelsKP Z)) κ V ∧ UncodedInTarget Z up ω V :=
  fromConstruction Z (L.construct d.crit d.hw d.wk d.rank d.pow d.sub d.cof d.s d.r d.c d.ground)
end KY
