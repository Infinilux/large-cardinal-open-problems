import KY.Positive
import YesMetaZFC.Model.SetTheory.Embedding.Reflect
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinal
import YesMetaZFC.SetTheory.GeneralizedContinuum

namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Model.Forcing.Internal Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {κ U : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "N" => ja_model_l Z U

include Z in
private theorem liftLevels {B : Structure.{u}} (z : B.Models ZF)
    (i : B.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ x, B.mem x a ∧ i x = y)
    (u : B.Domain) (agree : ∀ x, B.mem x u ↔ M.mem (i x) U)
    (ord : ∀ a, M.IsOrdinal a → ∃ b, i b = a)
    (x : B.Domain) (hx : Ja_member_d U (i x)) : Ja_member_d u x := by
  obtain ⟨a,X,oa,lx,hit⟩ := hx
  obtain ⟨b,rfl⟩ := ord a oa
  have ob := (KP.kp_ord_image_l (ZF.modelsKP z) (ZF.modelsKP Z) i inj full (a := b)).mpr oa
  obtain ⟨Y,ly⟩ := ja_value_exists_l (ZF.models_kpi_l z) u b
  have image := Ja_value_d.image_l i inj full ly
  have eq (t) (ht : M.mem t (i Y)) : M.mem t (i u) ↔ M.mem t U := by
    obtain ⟨v,_,rfl⟩ := (full Y t).mp ht
    exact (image_member_l i inj full).trans (agree v)
  have same := ja_value_unique_l (ZF.models_kpi_l Z)
    (ja_value_congr_l (ZF.models_kpi_l Z) oa image eq) lx
  refine ⟨b,Y,ob,ly,(image_member_l i inj full).mp ?_⟩
  rw [same]
  exact hit

/-- Inside the predicate model the trace is a genuine predicate set.
Every element of the inner model occurs in the hierarchy it builds
from that trace. No equality of the two power sets is needed. -/
theorem tracedUniverse (pred : ∀ a, M.mem a U → M.MemberSubset a κ)
    (d u : N.Domain) (eq : d.val = κ)
    (cut : ∀ a : N.Domain, N.mem a u ↔ N.MemberSubset a d ∧ M.mem a.val U)
    (x : N.Domain) : Ja_member_d u x := by
  subst κ
  refine liftLevels Z (ja_model_zf_l Z U) Subtype.val (fun _ _ h => Subtype.ext h)
    (ja_full_l Z U) u (U := U) ?_ (fun a oa => ⟨⟨a,ja_member_ordinal_l Z U oa⟩,rfl⟩)
    x x.property
  intro v
  exact (cut v).trans ⟨And.right,fun h => ⟨fun i hi => pred v.val h i.val hi,h⟩⟩

/-- Local GCH at the support ordinal. Stabilization uses the small
subset hull in the predicate hierarchy, inside the new ZFC model. -/
theorem predicatePower (C : M.Models ZFC) {ω P θ : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (pred : ∀ x, M.mem x U → M.MemberSubset x κ)
    (all : ∀ x, Ja_member_d U x)
    (pow : M.IsPowerSetOf P κ) (succ : M.IsHartogsNumber I θ κ) :
    M.Equinumerous I P θ := by
  let K := ZF.models_kpi_l Z
  obtain ⟨X,lx⟩ := ja_value_exists_l K U θ
  have idκ := ZF.exists_inclusionInjection Z I (source := κ) (target := κ) (fun _ h => h)
  have kt := (succ.2 κ inf.1.1).mpr idκ
  have kt' := ZF.exists_inclusionInjection Z I (succ.1.transitive κ kt)
  have large : ¬ M.CardinalLessOrEqual I θ κ :=
    fun h => KP.mem_irrefl_d (ZF.modelsKP Z) θ ((succ.2 θ succ.1).mpr h)
  have sub : M.MemberSubset P X := by
    intro x xp
    obtain ⟨b,Y,ob,ly,hit⟩ := ja_member_finite_l Z (F := U) (n := 2)
      (Fin.cases κ (fun _ => x)) (fun i => all _)
    exact ja_subsets_stable_l C hw inf inf.1.1 idκ pred succ.1 lx large ob ly (hit 0)
      x (hit 1) ((pow x).mp xp)
  have infθ : M.IsInfiniteCardinal I ω θ := by
    obtain ⟨f,hf⟩ := inf.2
    obtain ⟨g,hg⟩ := kt'
    exact ⟨succ.isCardinal Z I,ZF.exists_compositionInjection Z I hf hg⟩
  obtain ⟨f,hf⟩ := ja_cardinal_bound_l C hw infθ inf.1.1 kt' pred succ.1 lx
    (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.hartogs_power_eq_l I Z pow succ (ZF.exists_compositionInjection Z I hg hf)
end KY
