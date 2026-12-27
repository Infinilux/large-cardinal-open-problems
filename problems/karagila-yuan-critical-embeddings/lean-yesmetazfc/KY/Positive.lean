import KY.Sentence
import KY.MeasuredGeneric
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalRankStep

/-! The critical-point fragment by itself has an unconditional
equiconsistency proof. It has no negative closure clause. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω κ U X V : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Collapse the set-sized ultrapower internally. This gives a graph
even when the ambient countable model is ill-founded externally. -/
theorem measuredSegment (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (ord : M.IsOrdinal κ) (m : Nm_measure_d κ U) (rank : V_d I κ V)
    (tx : M.TransitiveSet X) (kx : M.mem κ X) :
    ∃ Y j k, RankMap I ω κ X Y j k := by
  obtain ⟨c,R,src⟩ := codeMem Z ⟨κ,kx⟩
  obtain ⟨_,_,_,_,_,_,_,d,Y,S,j,k,_,_,dst,ty,_,_,_,_,map,_,_,move,lt,fixed⟩ :=
    nm_rank_step_l C hw wk ord m.ultra m.nonprincipal m.complete m.normal rank src tx kx
  have pure : Pure Z ω X Y j := ⟨c,R,d,S,src,dst,map⟩
  obtain ⟨_,e⟩ := asPredicate Z pure
  have tr := spred_delta_l I Z hw e tx ty (n := 1) (KP.ord0_m .newest)
    (by simp -implicitDefEqProofs) (KP.ord0_delta_l _)
    ⟨fun _ => κ,fun _ => κ⟩ ⟨fun _ => k,fun _ => k⟩ (fun _ => move)
  simp only [KP.ord0_sat_l (ZF.modelsKP Z)] at tr
  refine ⟨Y,j,k,pure,ty,ord,kx,tr.mp ord,move,?_,fun a ha =>
    fixed a (tx κ kx a ha) (ZF.v_ordinal_subset_l I Z rank a ha)⟩
  exact fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) k (eq ▸ lt)

theorem criticalOfSource (src : M.Models Source) : M.Models CriticalTheory := by
  obtain ⟨C,k,h⟩ := sourceIff.mp src
  obtain ⟨u,ul,np,cc,norm⟩ := measurable_normal_l _ (ZFC.models_zfdc_l C) h
  obtain ⟨ω,_,hw,wk,_⟩ := h.2
  have z := ZFC.models_zf_l C
  let i := kp_pair_l (ZF.modelsKP z)
  obtain ⟨V,rank⟩ := ZF.v_exists_l i z h.1.1
  obtainₛ X, pow := ⟪𝒫(V)⟫
  have kx := (pow k).mpr (ZF.v_ordinal_subset_l i z rank)
  exact criticalIff.mpr ⟨z,ω,k,V,X,hw,rank,pow,
    measuredSegment C hw wk h.1.1 (U := u) ⟨ul,np,cc,norm⟩ rank (transPower z rank pow) kx⟩

theorem criticalUpper (con : Consistent Source) : Consistent CriticalTheory := by
  obtain ⟨_,C,k,h,_⟩ := countableSource con
  exact FirstOrderSemantics.consistent_l (criticalOfSource (sourceIff.mpr ⟨C,k,h⟩))

theorem criticalEquiconsistent : Consistent CriticalTheory ↔ Consistent Source :=
  ⟨criticalLower,criticalUpper⟩
end KY
