import SortLogicClubBerkeleyForward
import SortLogicUnionPullback

namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

noncomputable def slUnionTypeSchema : BinarySchema 15 where
  code := closedₛ sl_full_union_modeltype_m (.bound 16) (.bound 15) (.bound 14)
    (.bound 12) (.bound 11) (.bound 10) (.bound 1) .newest

theoremₛ sl_union_type_read_l
    (ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ A : M.Domain) :
    slUnionTypeSchema.denote (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) τ A ↔
      SL_full_union_modeltype_d Z ω zero one d Nbase Bbase τ A := by
  simp only [slUnionTypeSchema,schema_read,sl_full_union_modeltype_sat_l Z,slSourceEnv]
  rfl

/-- Actual native forward compactness. All eight syntax tags are internal natural numbers. The designated
relation symbol is arbitrary and is frozen together with the tables. Distinct existential/WF tags ensure
the two access graphs do not interfere. -/
theoremₛ sl_club_berkeley_union_forward_l (k : Nat)
    {ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts lam C}
    (hω : M.IsOmega ω) (hCB : CbBerkeley Z ω lam) (hC : CbClub lam C)
    (tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω ∧ M.mem tn ω ∧
      M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω ∧ M.mem ts ω)
    (diff : tx≠tw) :
    ∃ μ, M.mem μ C ∧ M.IsUncountableCardinal I ω μ ∧
      CbChainCompact slUnionTypeSchema (slSourceSatSchema k) slSourceLegalSchema
        (slSourceEnv ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts) μ := by
  apply cb_definable_logic_compact_fixed_l Z _ _ _ _ (param:=d) hω hCB hC
  intro U N c R j μ μ' τ τ' key A hU hN hUN hm map card hμLam hμ move fix indexBound hdf hτ hkey hs ht hA
  obtain_dep ⟨A0,hA0⟩ := hs
  have hSource := (sl_union_type_read_l Z ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ A0).mp hA0
  have hTarget := (sl_union_type_read_l Z ω zero one sort d Nbase Bbase te tr tv tn tc tx tw ts τ' A).mp hA
  obtain_dep ⟨B,L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,typeB,vocab,truth⟩ :=
    sl_full_union_model_pullback_fixed_l Z hω hN hm map hU hUN hCB.1.isCardinal.1 hμLam card
      fix indexBound tags diff hdf ht hSource hTarget
  refine ⟨B,(sl_union_type_read_l Z ..).mpr typeB,fun φ φ' hφ hlegal hφφ' hsat => ?_⟩
  obtain_dep ⟨μ0,τ0,L0,S0,Vi0,Vr0,C0,AI0,AR0,CL0,CT0,RL0,RT0,RC0,FL0,FA0,hk,vocab0,legal0⟩ :=
    (sl_source_legal_read_l Z ..).mp hlegal
  obtain ⟨em,et⟩ := kpair_injective_l M hk hkey
  subst μ0; subst τ0
  obtain ⟨eL,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := sl_vocabcode_unique_l vocab0 vocab
  subst L0
  exact (sl_source_sat_read_l k ..).mpr
    (truth k φ φ' hφ legal0 hφφ' ((sl_source_sat_read_l k ..).mp hsat))

#print axioms sl_club_berkeley_union_forward_l
end YesMetaZFC.SetTheory.Internal
