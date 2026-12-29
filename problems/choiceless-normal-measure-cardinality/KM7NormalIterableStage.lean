import KM7GroundPreparation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPower

/-! A measured Jensen level cut from an actual normal measure has an
internally iterable active measure. This supplies concrete comparison
inputs, not the canonical uniqueness conclusion. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.models_kpi_l Z

theorem measuredJensenStage {ω κ U α X : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ)
    (ok : M.IsOrdinal κ) (nu : Nm_measure_d κ U)
    (oa : M.IsOrdinal α) (lev : Ja_value_d U α X) (kX : M.mem κ X) :
    ∃ V, Ra_cut_d U X V ∧ Dj_iterable_d (ZF.modelsKP Z) κ X V := by
  let Z := ZFC.models_zf_l ZC
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l (ZF.modelsKP Z)
  have cl := (ja_value_closed_l K oa lev).1
  have tr := ja_value_trans_l K lev
  obtain ⟨V,cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) U X
  have uRead := ra_cut_iff_l.mp cut
  have orig A (AV : M.mem A V) := ((uRead A).mp AV).2
  obtainₛ pow,hpow := ⟪𝒫(κ)⟫
  have ultra : Sf_ultra_d X κ V := by
    refine ⟨⟨fun A AV => nu.ultra.1.1 A (orig A AV),(uRead κ).mpr ⟨kX,nu.ultra.1.2.1⟩,?_⟩,
      fun A AV => nu.ultra.2.1 A (orig A AV),?_,?_⟩
    · intro A B AV BV
      let φ : Delta0UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem ..}
      obtain ⟨D,dx,inter⟩ := ja_separation_l Z oa lev ((uRead A).mp AV).1 φ
        ⟨fun _ => B,fun _ => B⟩ (fun _ => ((uRead B).mp BV).1)
      exact ⟨D,(uRead D).mpr ⟨dx,inter_mem_d nu.ultra.1 (orig A AV) (orig B BV) inter⟩,
        fun x hx => ((inter x).mp hx).1,fun x hx => ((inter x).mp hx).2⟩
    · intro A B AV bx bk ab
      exact (uRead B).mpr ⟨bx,nu.ultra.1.2.2.1 A B (orig A AV) ab bk⟩
    · intro A B ax ak bx diff
      exact (maximal_decides_d (ZF.modelsKP Z) hpow nu.ultra ak diff).imp
        (fun h => (uRead A).mpr ⟨ax,h⟩) (fun h => (uRead B).mpr ⟨bx,h⟩)
  have stage : Dj_stage_d κ X V := by
    refine ⟨⟨α,oa,ja_value_trace_l K oa lev cut⟩,ok,kX,ultra,?_,?_⟩
    · intro A f AV fx fn down
      -- The original regressive function may take values outside κ away
      -- from A. Retarget it on A and use the identity elsewhere.
      obtainₛ (point) g,gf,gr := ⟪i ∈ κ ↦ y ∈ κ |
        (i ∈ A ∧ Entry_d(i,y,f)) ∨ (i ∉ A ∧ i = y)⟫ using I
      case value =>
        intro i hi
        by_cases ia : M.mem i A
        · obtain ⟨y,_,iy⟩ := fn.2.1 i hi
          have yk := ok.transitive i hi y (down i y ia iy)
          refine ⟨y,yk,.inl ⟨ia,iy⟩,?_⟩
          intro t ht
          rcases ht with ⟨_,it⟩|⟨no,_⟩
          · exact fn.2.2 i hi y (fn.bound_l iy).2 t (fn.bound_l it).2 iy it
          · exact (no ia).elim
        · refine ⟨i,hi,.inr ⟨ia,rfl⟩,?_⟩
          intro y hy
          exact hy.elim (fun h => (ia h.1).elim) (fun h => h.2)
      obtain ⟨y,B,yk,BU,read⟩ := nu.normal A g (orig A AV) (fn0_of_function_l (ZF.modelsKP Z) gf)
        (fun i y hi iy => by
          rcases ((gr i y).mp iy).2 with ⟨_,ip⟩|⟨no,_⟩
          · exact down i y hi ip
          · exact (no hi).elim)
      obtain ⟨C,cx,readC⟩ := cl.exists_l (ZF.modelsKP Z) .fiber fx (tr κ kX y yk) fx
      have bound : M.MemberSubset C κ := fun x hx => (fn.bound_l ((readC x).mp hx)).1
      have BC : M.MemberSubset B C := fun x hx => by
        obtain ⟨xa,xg⟩ := (read x).mp hx
        rcases ((gr x y).mp xg).2 with ⟨_,xy⟩|⟨no,_⟩
        · exact (readC x).mpr xy
        · exact (no xa).elim
      exact ⟨y,C,yk,(uRead C).mpr ⟨cx,nu.ultra.1.2.2.1 B C BU BC bound⟩,
        fun i hi => (readC i).mp hi⟩
    · intro x xk
      obtain ⟨A,AU,read⟩ := nu_tail_l Z ok nu.ultra nu.nonprincipal nu.complete xk
      let φ : Delta0UnarySchema 1 := {code := closedₛ .mem (.bound 1) .newest, delta0 := deltaₛ .mem ..}
      obtain ⟨B,bx,readB⟩ := ja_separation_l Z oa lev kX φ
        ⟨fun _ => x,fun _ => x⟩ (fun _ => tr κ kX x xk)
      have eq := Z.1.eq_of_same_members A B (fun i => (read i).trans (readB i).symm)
      exact ⟨B,(uRead B).mpr ⟨bx,eq ▸ AU⟩,fun i hi => ((read i).mp (eq.symm ▸ hi)).2⟩
  have cc : Dj_cc_d ω κ V := by
    intro f fn
    have ff := fn.mono_target_l orig
    obtain ⟨B,BU,read⟩ := nu.complete ω hwκ f ff
    obtain ⟨x,hx⟩ := nu.ultra.2.1 B BU
    exact ⟨x,((read x).mp hx).1,fun i A ia => ((read x).mp hx).2 i (ff.bound_l ia).1 A (ff.bound_l ia).2 ia⟩
  exact ⟨V,cut,stage.countable_iterable_l ZC hw cc⟩

#print axioms measuredJensenStage
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "K" => ZF.models_kpi_l Z

include ZC in
theorem measuredJensenCapturesPower {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ) (ok : M.IsOrdinal κ) (nu : Nm_measure_d κ U) :
    ∃ X V, Dj_iterable_d (ZF.modelsKP Z) κ X V ∧
      ∀ A, M.MemberSubset A κ → (Ja_member_d U A ↔ M.mem A X) := by
  let N := ja_model_l Z U
  have nz := ja_model_zf_l Z U
  let k : N.Domain := ⟨κ,ja_member_ordinal_l Z U ok⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet nz k
  obtain ⟨α,X,oa,lev,all⟩ := ja_member_finite_l Z (fun i : Fin 2 => Fin.cases κ (fun _ => P.val) i)
    (fun i => Fin.cases k.property (fun _ => P.property) i)
  have kx := all 0
  have px := all 1
  obtain ⟨V,_,it⟩ := measuredJensenStage ZC hw hwκ ok nu oa lev kx
  refine ⟨X,V,it,fun A sub => ⟨?_,fun h => ⟨α,X,oa,lev,h⟩⟩⟩
  intro am
  have inside : N.mem (⟨A,am⟩ : N.Domain) P := (pow _).mpr (fun x hx => sub x.val hx)
  exact ja_value_trans_l K lev P.val px A inside

include ZC in
theorem measuredJensenPowerComparable {ω κ U V : M.Domain}
    (hw : M.IsOmega ω) (hwκ : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) (nv : Nm_measure_d κ V) :
    (∀ A, M.MemberSubset A κ → Ja_member_d U A → Ja_member_d V A) ∨
      (∀ A, M.MemberSubset A κ → Ja_member_d V A → Ja_member_d U A) := by
  obtain ⟨X,W,it,read⟩ := measuredJensenCapturesPower ZC hw hwκ ok nu
  obtain ⟨Y,S,jt,read'⟩ := measuredJensenCapturesPower ZC hw hwκ ok nv
  exact (dj_bounded_subsets_compare_l Z it jt).imp
    (fun h A sub ja => (read' A sub).mpr (h A sub sub ((read A sub).mp ja)))
    (fun h A sub ja => (read A sub).mpr (h A sub sub ((read' A sub).mp ja)))

#print axioms measuredJensenCapturesPower
#print axioms measuredJensenPowerComparable
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.models_kpi_l Z

/-- The ambient normal measure and its inner Jensen-model trace generate
exactly the same hierarchy, stage by stage. -/
theorem measuredJensenTraceSelf {κ U : M.Domain}
    (ok : M.IsOrdinal κ) (nu : Nm_measure_d κ U) :
    ∃ (k V : (ja_model_l Z U).Domain),
      k.val = κ ∧ Nm_measure_d k V ∧
      (∀ x : (ja_model_l Z U).Domain, (ja_model_l Z U).mem x V ↔ M.mem x.val U) ∧
      (∀ α X, M.IsOrdinal α → (Ja_value_d U α X ↔ Ja_value_d V.val α X)) ∧
      (∀ x, Ja_member_d U x ↔ Ja_member_d V.val x) := by
  obtain ⟨k,V,eq,nz,nV,trace⟩ := measuredJensenGround Z ok nu
  have first α X (oa : M.IsOrdinal α) (lev : Ja_value_d U α X) :
      Ja_value_d V.val α X := by
    apply ja_value_congr_l K oa lev
    intro x hx
    let y : (ja_model_l Z U).Domain := ⟨x,α,X,oa,lev,hx⟩
    exact (trace y).symm
  have both α X (oa : M.IsOrdinal α) : Ja_value_d U α X ↔ Ja_value_d V.val α X := by
    refine ⟨first α X oa,fun lv => ?_⟩
    obtain ⟨Y,ly⟩ := ja_value_exists_l K U α
    have same := ja_value_unique_l K (first α Y oa ly) lv
    exact same ▸ ly
  exact ⟨k,V,eq,nV,trace,both,fun x => ⟨fun ⟨α,X,oa,lv,hx⟩ => ⟨α,X,oa,(both α X oa).mp lv,hx⟩,
    fun ⟨α,X,oa,lv,hx⟩ => ⟨α,X,oa,(both α X oa).mpr lv,hx⟩⟩⟩

#print axioms measuredJensenTraceSelf
end KM7
