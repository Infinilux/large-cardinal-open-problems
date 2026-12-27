import KY.Global
import YesMetaZFC.SetTheory.FunctionConstruction

/-! For maps given by a pure formula with set parameters there is no
need to supply restriction graphs, even in an ill-founded structure.
The conclusion is uniform in the formula and parameter arity. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {Z : M.Models ZF} {W : N.Models ZF}

/-- Definability in the source membership language, with any finite
tuple of source parameters. It concerns the collapsed diagonal itself. -/
def DefinedMap (M : Structure.{u}) (f : M.Domain → M.Domain) : Prop :=
  ∃ n, ∃ φ : BinarySchema n, ∃ ρ : Env M n,
    ∀ x y, φ.denote ρ x y ↔ f x = y

theorem RealLift.restrictionGraphs (L : RealLift Z W) (defn : DefinedMap M L.π) :
    Amenable Z L.π := by
  obtain ⟨_,φ,ρ,read⟩ := defn
  intro X
  have total x (_ : M.mem x X) := Exists.intro (L.π x) ((read x _).mpr rfl)
  have uniq x (_ : M.mem x X) y z (hy : φ.denote ρ x y) (hz : φ.denote ρ x z) :=
    ((read x y).mp hy).symm.trans ((read x z).mp hz)
  have target x y (hx : M.mem x X) (hy : φ.denote ρ x y) : M.mem y (L.π X) :=
    (read x y).mp hy ▸ (BoundedMap.mem L.bounded _ _).mp hx
  obtain ⟨j,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z))
    φ ρ total uniq target
  exact ⟨j,fn,fun x y => (graph x y).trans (and_congr Iff.rfl (read x y))⟩

/-- Definable elementary maps with set parameters, arbitrary transitive
inner targets, and a fixed critical point. No normality hypothesis on
the candidate or its possible indexing ultrafilter. -/
theorem definableGap (h : M.Models Target) :
    ∃ (z : M.Models ZF) (ω κ U : M.Domain), M.IsOmega ω ∧
      Ultrapower z κ U ∧
      ∀ (T : Structure.{v}) (w : T.Models ZF) (L : RealLift z w),
        DefinedMap M L.π → M.IsOrdinal κ → κ ≠ L.π κ →
        (∀ x, M.mem x κ → L.π x = x) →
        ∃ D f, Fn0_d ω D f ∧ (∀ x, M.mem x D → ∃ t, L.i t = x) ∧ ¬ ∃ t, L.i t = f := by
  obtain ⟨z,ω,κ,U,hw,up,gap⟩ := globalMeaning.{u,v} h
  exact ⟨z,ω,κ,U,hw,up,fun T w L code ord moved fixed =>
    gap T w L ⟨L.restrictionGraphs code,ord,moved,fixed⟩⟩

/-- Relative closure is tested on functions belonging to the source,
with every value in the inner target. The bounding set D need not belong
to that target. The length ordinal is bounded by the source Hartogs
number of the critical point. -/
def ClosedBelow (M : Structure.{u}) {T : Structure.{v}}
    (i : T.Domain → M.Domain) (θ : M.Domain) : Prop :=
  ∀ α, M.IsOrdinal α → M.mem α θ → ∀ D f, Fn0_d α D f →
    (∀ a y, Rd_entry_d a y f → ∃ t, i t = y) → ∃ t, i t = f

/-- Even the closure test stated with the internal Hartogs bound fails
for every definable critical elementary map into an inner target.
Only the ordinal ω is needed for the failed test. -/
theorem noClosedBelow (h : M.Models Target) :
    ∃ (z : M.Models ZF) (κ U θ : M.Domain),
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP z)) θ κ ∧ Ultrapower z κ U ∧
      ∀ (T : Structure.{v}) (w : T.Models ZF) (L : RealLift z w),
        DefinedMap M L.π → κ ≠ L.π κ → (∀ x, M.mem x κ → L.π x = x) →
        ¬ ClosedBelow M L.i θ := by
  obtain ⟨z,ω,κ,V,X,U,hw,rank,pow,⟨_,_,_,pure,ty,hc⟩,up,miss,_⟩ := targetMeaning h
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨θ,succ⟩ := ZF.exists_hartogsNumber z I κ
  obtain ⟨_,e⟩ := asPredicate z pure
  have wk := ed_critical_omega_l I z hw e (transPower z rank pow) ty hc
  have ow := hc.ordinal.mem wk
  have wt := (succ.2 ω ow).mpr (ZF.exists_inclusionInjection z I (hc.ordinal.transitive ω wk))
  refine ⟨z,κ,U,θ,succ,up,fun _ _ L code moved fixed closed => ?_⟩
  have crit : L.CriticalAt κ := ⟨L.restrictionGraphs code,hc.ordinal,moved,fixed⟩
  obtain ⟨f,fn,_,inside,out⟩ := L.globalGap crit hw wk rank pow miss
  exact out (closed ω ow wt _ f fn (fun _ y edge => inside y (fn.bound_l edge).2))
end KY
