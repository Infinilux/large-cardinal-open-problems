import KY.Orbit
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Lower bound inside ZF. P(κ) need not belong to V_{κ+1}.
A μ-sequence of subsets may itself have excessive rank. We transfer its
flattened incidence relation instead. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ X P Y Q j k V : M.Domain}
  (hw : M.IsOmega ω) (e : Spred_emb_d I ω X P Y Q j)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (crit : Wd_crit_d I X j κ k)
include Z hw e tx ty crit

theorem limit : M.IsLimitOrdinal κ := by
  refine ⟨crit.ordinal,⟨ω,ed_critical_omega_l I Z hw e tx ty crit⟩,fun a ha => ?_⟩
  have up := movesUp Z hw e tx ty crit
  have tr := spred_delta_l I Z hw e tx ty (n := 2)
    (Formula.existsMem (.bound 0) (.mem (.bound 2) .newest))
    (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) (.existsMem _ (.mem _ _))
    ⟨Fin.cases κ (fun _ => a),fun _ => κ⟩ ⟨Fin.cases k (fun _ => a),fun _ => κ⟩
    (Fin.cases crit.image (fun _ => crit.fixed a ha))
  simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff] at tr
  exact tr.mpr ⟨κ,up,ha⟩

theorem criticalMeasure (rank : V_d I κ V) (power : M.IsPowerSetOf X V) :
    ∃ U, Ed_filter_d I j κ κ U ∧ FilterZF.Maximal_d (ℳ := M) κ U ∧
      Ed_nonprincipal_d U ∧ Ed_complete_d κ κ U := by
  have lim := limit Z hw e tx ty crit
  have up := movesUp Z hw e tx ty crit
  have kv := ZF.v_ordinal_subset_l I Z rank
  have low (a) (sub : M.MemberSubset a κ) : M.mem a X :=
    (power a).mpr (fun x hx => kv x (sub x hx))
  obtainₛ D, hd := ⟪𝒫(κ)⟫
  obtain ⟨U,trace,rel⟩ := ed_trace_ultrafilter_l I Z hw e tx ty
    (FilterZF.field_power_l (ZF.modelsKP Z) hd) (fun a h => low a ((hd a).mp h)) crit.image up
  have measure : Ed_filter_d I j κ κ U :=
    fun a => (trace a).trans (and_congr (hd a) Iff.rfl)
  have ul := rel.full_l (ZF.modelsKP Z) hd
  refine ⟨U,measure,ul,ed_critical_nonprincipal_l I Z hw e tx ty crit measure,?_⟩
  intro μ hμ F hF
  obtainₛ R, hr, graph := ⟪i, x ∈ κ | ∃ s ∈ U, Rd_entry_d(i,s,F) ∧ x ∈ s⟫ using I
  have rx : M.mem R X := by
    apply (power R).mpr
    intro p hp
    obtain ⟨i,x,pair⟩ := hr.1 p hp
    obtain ⟨hi,hx⟩ := hr.2 i x ⟨p,pair,hp⟩
    exact ZF.v_kpair_mem_l Z lim rank (kv i hi) (kv x hx) pair
  have hj : M.IsSetFunctionFromTo I j X Y := by
    obtain ⟨_,_,_,_,_,_,h⟩ := e
    exact h.1.1
  obtain ⟨R',_,jr⟩ := hj.2.2 R rx
  have each i (hi : M.mem i μ) : Rd_entry_d i κ R' := by
    obtain ⟨s,su,is⟩ := hF.2.1 i hi
    have ik := crit.ordinal.transitive μ hμ i hi
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
      delta0 := deltaₛ rd_entry0_delta_l .. }
    have value := ed_value_delta_l I Z hw e tx ty crit.image up measure φ
      ⟨Fin.cases i (fun _ => R),fun _ => κ⟩ ⟨Fin.cases i (fun _ => R'),fun _ => κ⟩
      (Fin.cases (crit.fixed i ik) (fun _ => jr)) (low s (ul.1.1 s su))
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1] at value
    apply (value ?_).mp su
    intro x
    change M.mem x s ↔ M.mem x κ ∧ Rd_entry_d i x R
    constructor
    · intro xs
      have xk := ul.1.1 s su x xs
      exact ⟨xk,(graph i x).mpr ⟨ik,xk,s,su,is,xs⟩⟩
    · rintro ⟨_,ix⟩
      obtain ⟨_,_,t,tu,it,xt⟩ := (graph i x).mp ix
      exact (hF.2.2 i hi t tu s su it is) ▸ xt
  obtainₛ r, read := ⟪x ∈ κ | Ed_all_d(μ,U,F,x)⟫
  refine ⟨r,?_,read⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.forallMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .forallMem _ (rd_entry0_delta_l ..) }
  have value := ed_value_delta_l I Z hw e tx ty crit.image up measure ψ
    ⟨Fin.cases μ (fun _ => R),fun _ => κ⟩ ⟨Fin.cases μ (fun _ => R'),fun _ => κ⟩
    (Fin.cases (crit.fixed μ hμ) (fun _ => jr)) (low r (fun x hx => ((read x).mp hx).1))
  simp only [ψ,schema_eval,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at value
  apply (value ?_).mpr each
  intro x
  refine (read x).trans (and_congr_right fun xk => ?_)
  change Ed_all_d μ U F x ↔ ∀ i, M.mem i μ → Rd_entry_d i x R
  constructor
  · intro all i hi
    obtain ⟨s,su,is⟩ := hF.2.1 i hi
    exact (graph i x).mpr ⟨crit.ordinal.transitive μ hμ i hi,xk,s,su,is,all i hi s su is⟩
  · intro entries i hi s su is
    obtain ⟨_,_,t,tu,it,xt⟩ := (graph i x).mp (entries i hi)
    exact (hF.2.2 i hi t tu s su it is) ▸ xt

theorem criticalMeasurable (rank : V_d I κ V) (power : M.IsPowerSetOf X V) :
    Measurable_d I κ := by
  obtain ⟨U,_,ul,np,cc⟩ := criticalMeasure Z hw e tx ty crit rank power
  exact ⟨ed_cardinal_l I Z crit.ordinal ul np cc,ω,U,hw,
    ed_critical_omega_l I Z hw e tx ty crit,ul,np,cc⟩
end KY
