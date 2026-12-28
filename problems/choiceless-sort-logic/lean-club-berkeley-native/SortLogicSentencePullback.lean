import SortLogicVocabularyImage

/-!
Actual sentence pullback from an image model: empty assignments on
the two compiled root states match, and the complete actual world
renaming theorem transfers satisfaction back at every fixed level.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_initial_sentence_pullback_l (C : SLImageContext Z) (k : Nat)
    {D S Domains m m' Vind Vrel Vind' Vrel' vi vr conf root root'}
    (hm : SL_modelcode_d m D C.J C.Rav Vind Vrel)
    (hm' : SL_modelcode_d m' D C.J' C.Rav' Vind' Vrel')
    (act : SL_active_registry_d Z D C.AllInd C.AllRel Vind Vrel)
    (act' : SL_active_registry_d Z D C.AllInd' C.AllRel' Vind' Vrel')
    (hD : M.IsSetFunctionFromTo I D S Domains)
    (hi : M.IsSetFunctionFromTo I Vind vi S)
    (hr : M.IsSetFunctionFromTo I Vrel vr conf)
    (hconf : ∀ c, M.mem c conf → ∃ n, M.mem n C.ω ∧ M.IsSetFunctionFromTo I c n S)
    (hroot : M.mem root C.U) (image : Rd_entry_d root root' C.j)
    (legal : SL_legal_raw_d Z C.ω C.μ C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.L root)
    (sat : SLActualSat Z k C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd' C.AllRel' m' root') :
    SLActualSat Z k C.te C.tr C.tv C.tn C.tc C.tx C.tw C.ts C.AllInd C.AllRel m root := by
  obtain_dep ⟨s',q',a',P',As',hc',view',empty',truth⟩ := sat
  obtain_dep ⟨s,q,a,P,As,hc,view,empty⟩ := sl_actual_sentence_query_exists_l Z C.hω
    (te:=C.te) (tr:=C.tr) (tv:=C.tv) (tn:=C.tn) (tc:=C.tc) (tx:=C.tx) (tw:=C.tw) (ts:=C.ts)
    (root:=root) hm hD hi hr hconf
  have ma : SL_match_d I C.H a a' := by
    intro v v' z _
    exact ⟨fun ⟨q,_,h⟩ => False.elim (empty q h),fun ⟨q,_,h⟩ => False.elim (empty' q h)⟩
  let w : SLWorldPair Z C s q s' q' :=
    ⟨D,S,Domains,hD,m,m',Vind,Vrel,Vind',Vrel',hm,hm',act,act',root,root',
      hroot,image,legal,hc,hc',root,root',a,a',P,P',As,As',view,view',image,ma⟩
  exact ⟨s,q,a,P,As,hc,view,empty,(sl_actual_world_renaming_l Z C k ⟨w⟩).mpr truth⟩

#print axioms sl_initial_sentence_pullback_l
end YesMetaZFC.SetTheory.Internal
