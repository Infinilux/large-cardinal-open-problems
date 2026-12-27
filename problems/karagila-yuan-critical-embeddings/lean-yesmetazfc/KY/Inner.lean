import KY.Main
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel
import YesMetaZFC.SetTheory.InnerModel.MeasurableClass
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! Restrict the measure to the predicate Jensen hierarchy. The predicate
itself need not be in that class. The short intersection is first formed
in the inner model and only then compared with the ambient intersection. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {κ U : M.Domain}
local_alias "N" => ja_model_l Z U

theorem traceExists (d : N.Domain) :
    ∃ u : N.Domain, ∀ a : N.Domain, N.mem a u ↔ N.MemberSubset a d ∧ M.mem a.val U := by
  have base := ja_model_zf_l Z U
  obtainₛ P, hp := ⟪𝒫(d)⟫
  obtain ⟨a,X,oa,hx,px⟩ := P.property
  obtain ⟨t,cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) U P.val
  have tx := (ja_value_closed_l (ZF.models_kpi_l Z) oa hx).2 P.val px t cut
  exact ⟨⟨t,a,X,oa,hx,tx⟩,fun b => (ra_cut_iff_l.mp cut b.val).trans
    (and_congr (hp b) Iff.rfl)⟩

theorem traceUltra (ul : Maximal_d (ℳ := M) κ U)
    (d u : N.Domain) (eq : d.val = κ)
    (cut : ∀ a : N.Domain, N.mem a u ↔ N.MemberSubset a d ∧ M.mem a.val U) :
    Maximal_d (ℳ := N) d u := by
  subst κ
  have base := ja_model_zf_l Z U
  have sub {a b : N.Domain} (ab : N.MemberSubset a b) : M.MemberSubset a.val b.val :=
    fun x hx => ab ⟨x,a.property.transitive_l Z hx⟩ hx
  apply maximal_of_decides_d (ZF.modelsKP base)
  · refine ⟨fun a ha => ((cut a).mp ha).1,(cut d).mpr ⟨fun _ h => h,ul.1.2.1⟩,?_,?_⟩
    · intro a b ha ab bd
      exact (cut b).mpr ⟨bd,ul.1.2.2.1 _ _ ((cut a).mp ha).2 (sub ab) (sub bd)⟩
    · intro a b ha hb
      obtainₛ c, hc := ⟪x ∈ a | x ∈ b⟫
      obtain ⟨p,hp,pa,pb⟩ := ul.1.2.2.2 _ _ ((cut a).mp ha).2 ((cut b).mp hb).2
      have cd : N.MemberSubset c d := fun x hx => ((cut a).mp ha).1 x ((hc x).mp hx).1
      have pc : M.MemberSubset p c.val := by
        intro x hx
        exact (hc ⟨x,a.property.transitive_l Z (pa x hx)⟩).mpr ⟨pa x hx,pb x hx⟩
      exact ⟨c,(cut c).mpr ⟨cd,ul.1.2.2.1 p _ hp pc (sub cd)⟩,
        fun x hx => ((hc x).mp hx).1,fun x hx => ((hc x).mp hx).2⟩
  · intro a ha
    obtain ⟨x,hx⟩ := ul.2.1 _ ((cut a).mp ha).2
    exact ⟨⟨x,a.property.transitive_l Z hx⟩,hx⟩
  · intro a b ad diff
    have bd : N.MemberSubset b d := fun x hx => ((diff x).mp hx).1
    have read x : M.mem x b.val ↔ M.mem x d.val ∧ ¬ M.mem x a.val :=
      ⟨fun h => (diff ⟨x,b.property.transitive_l Z h⟩).mp h,
       fun h => (diff ⟨x,d.property.transitive_l Z h.1⟩).mpr h⟩
    exact ((nu_filter_l Z ul).decides a.val b.val (sub ad) read).imp
      (fun h => (cut a).mpr ⟨ad,h⟩) (fun h => (cut b).mpr ⟨bd,h⟩)

theorem traceComplete (ul : Maximal_d (ℳ := M) κ U) (cc : Ed_complete_d κ κ U)
    (d u : N.Domain) (eq : d.val = κ)
    (cut : ∀ a : N.Domain, N.mem a u ↔ N.MemberSubset a d ∧ M.mem a.val U) :
    Ed_complete_d (M := N) d d u := by
  subst κ
  let base := ja_model_zf_l Z U
  let l := ZF.modelsKP base
  let k := ZF.modelsKP Z
  have inj : Function.Injective (fun x : N.Domain => x.val) := fun _ _ h => Subtype.ext h
  have sub : M.MemberSubset u.val U :=
    fun x hx => ((cut ⟨x,u.property.transitive_l Z hx⟩).mp hx).2
  intro μ md f fn
  have raw : Fn0_d μ.val u.val f.val := fn0_of_function_l k
    (KP.kp_function_from_to_image_l l k Subtype.val inj (ja_full_l Z U) (fn0_function_l l fn))
  obtain ⟨A,au,ha⟩ := cc μ.val md f.val (raw.mono_target_l sub)
  obtainₛ B, hb := ⟪x ∈ d | Ed_all_d(μ,u,f,x)⟫
  have ba : M.MemberSubset A B.val := by
    intro x hx
    obtain ⟨xd,all⟩ := (ha x).mp hx
    let y : N.Domain := ⟨x,d.property.transitive_l Z xd⟩
    have equiv : Ed_all_d μ u f y ↔ Ed_all_d μ.val u.val f.val y.val := by
      transferₛ via (Subtype.val : N.Domain → M.Domain) using [inj, (ja_full_l Z U), Z.1, l.1] reading ed_all_sat_l
    exact (hb y).mpr ⟨xd,equiv.mpr (fun i hi s hs => all i hi s (sub s hs))⟩
  have bd : N.MemberSubset B d := fun x hx => ((hb x).mp hx).1
  exact ⟨B,(cut B).mpr ⟨bd,ul.1.2.2.1 _ _ au ba
    (fun x hx => bd ⟨x,B.property.transitive_l Z hx⟩ hx)⟩,hb⟩

theorem traceMeasurable {ω : M.Domain} (card : M.IsCardinal I κ)
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ul : Maximal_d (ℳ := M) κ U)
    (np : Ed_nonprincipal_d U) (cc : Ed_complete_d κ κ U)
    (u : N.Domain)
    (cut : ∀ a : N.Domain, N.mem a u ↔
      N.MemberSubset a ⟨κ,ja_member_ordinal_l Z U card.1⟩ ∧ M.mem a.val U) :
    Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z U)))
      (⟨κ,ja_member_ordinal_l Z U card.1⟩ : N.Domain) := by
  let L := ja_model_l Z U
  let d : L.Domain := ⟨κ,ja_member_ordinal_l Z U card.1⟩
  have max := traceUltra Z ul d u rfl cut
  have closed := traceComplete Z ul cc d u rfl cut
  have non : Ed_nonprincipal_d u := by
    intro x a sing au
    apply np x.val a.val _ ((cut a).mp au).2
    intro y
    constructor
    · intro h
      exact congrArg Subtype.val ((sing ⟨y,a.property.transitive_l Z h⟩).mp h)
    · intro h
      exact h.symm ▸ (show M.mem x.val a.val from (sing x).mpr rfl)
  let base := ja_model_zf_l Z U
  let l := ZF.modelsKP base
  let k := ZF.modelsKP Z
  let e : L.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  obtainₛ w, wh := ⟪ωₛ[L]⟫
  have eq := KP.kp_omega_image_eq_l l k e inj (ja_full_l Z U) wh hw
  have ord := (KP.kp_ord_image_l l k e inj (ja_full_l Z U) (a := d)).mpr card.1
  exact ⟨ed_cardinal_l (kp_pair_l l) base ord max non closed,w,u,wh,
    show M.mem (e w) κ from eq.symm ▸ wk,max,non,closed⟩

theorem innerMeasurable (m : Measurable_d I κ) : Im_measurable_d Z := by
  obtain ⟨card,ω,U,hw,wk,ul,np,cc⟩ := m
  let L := ja_model_l Z U
  let d : L.Domain := ⟨κ,ja_member_ordinal_l Z U card.1⟩
  obtain ⟨u,cut⟩ := traceExists Z (U := U) d
  exact ⟨L,Subtype.val,ja_model_zfc_l Z U,ja_class_l Z U,d,
    traceMeasurable Z card hw wk ul np cc u cut⟩

/-- The ZFC inner-model lower bound needs only a critical embedding. -/
theorem consistencyLower {ω V X : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I κ V) (power : M.IsPowerSetOf X V)
    (critical : ∃ Y j k, Pure Z ω X Y j ∧ M.TransitiveSet Y ∧ Wd_crit_d I X j κ k) :
    Im_measurable_d Z :=
  innerMeasurable Z (lowerBound Z hw rank power critical)
end KY
