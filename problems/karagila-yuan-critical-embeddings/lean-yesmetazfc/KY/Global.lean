import KY.Assembly

/-! The same omission in the whole inner target. No power-set cut is
assumed. It follows by elementarity in the target and fullness of the
inclusion. The candidate need not be normal, or even an ultrapower.
Its restrictions must be sets of the source. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

open InnerModel Internal LargeCardinal

variable {M : Structure.{u}} {N : Structure.{v}} {Z : M.Models ZF} {W : N.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
namespace RealLift
variable (L : RealLift Z W) {V X ω κ : M.Domain}

theorem powerCut (power : M.IsPowerSetOf X V) (y : N.Domain)
    (sub : M.MemberSubset (L.i y) (L.π V)) : M.mem (L.i y) (L.π X) := by
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => V),fun _ => V⟩
  have tr := L.elem (Formula.isPowerSet .newest (.bound 1)) (by simp -implicitDefEqProofs) ρ
  simp only [Formula.satisfies_isPowerSet_iff] at tr
  have px : N.IsPowerSetOf (L.j X) (L.j V) := tr.mp power
  apply (image_member_l L.i L.inj L.full).mpr
  apply (px y).mpr
  exact fun t ht => (image_member_l L.i L.inj L.full).mp
    (sub (L.i t) ((image_member_l L.i L.inj L.full).mpr ht))

/-- The witness graph is an actual set of M. Its range is inside
the transitive target and the graph itself is outside it. -/
theorem globalGap (crit : L.CriticalAt κ) (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (rank : V_d I κ V) (pow : M.IsPowerSetOf X V) (miss : Missing Z ω κ X V) :
    ∃ w, Fn0_d ω (L.π V) w ∧ M.MemberSubset w (L.π V) ∧
      (∀ x, M.mem x (L.π V) → ∃ t, L.i t = x) ∧ ¬ ∃ t, L.i t = w := by
  have kx := (pow κ).mpr (ZF.v_ordinal_subset_l I Z rank)
  obtain ⟨j,⟨pure,ty,pt⟩,gr⟩ := L.segment crit hw wk (transPower Z rank pow) kx
  obtain ⟨v,w,hv,fn,sub,neg⟩ := miss _ _ _ pure ty pt
  obtain rfl := ((gr _ _).mp hv).2
  refine ⟨w,fn,sub,?_,?_⟩
  · intro x hx
    obtain ⟨t,_,eq⟩ := (L.full (L.j V) x).mp hx
    exact ⟨t,eq⟩
  · rintro ⟨t,rfl⟩
    exact neg (L.powerCut pow t sub)
end RealLift

def WholeGap (Z : M.Models ZF) (ω κ : M.Domain) : Prop :=
  ∀ (T : Structure.{v}) (w : T.Models ZF) (L : RealLift Z w), L.CriticalAt κ →
    ∃ D f, Fn0_d ω D f ∧ (∀ x, M.mem x D → ∃ t, L.i t = x) ∧ ¬ ∃ t, L.i t = f

/-- The target theory supplies one κ for both the positive diagonal
ultrapower and *all* the negative tests in WholeGap. -/
theorem globalMeaning (h : M.Models Target) :
    ∃ (z : M.Models ZF) (ω κ U : M.Domain), M.IsOmega ω ∧
      Ultrapower z κ U ∧ WholeGap.{u,v} z ω κ := by
  obtain ⟨z,ω,κ,V,X,U,hw,rank,pow,⟨_,_,_,p,t,hc⟩,up,miss,_⟩ := targetMeaning h
  obtain ⟨_,e⟩ := asPredicate z p
  have wk := ed_critical_omega_l _ z hw e (transPower z rank pow) t hc
  refine ⟨z,ω,κ,U,hw,up,fun _ _ L crit => ?_⟩
  obtain ⟨f,fn,_,inside,outside⟩ := L.globalGap crit hw wk rank pow miss
  exact ⟨_,f,fn,inside,outside⟩
end KY
