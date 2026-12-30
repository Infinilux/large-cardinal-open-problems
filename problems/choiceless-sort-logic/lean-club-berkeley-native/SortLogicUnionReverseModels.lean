import SortLogicUnionType
import SortLogicReverseModels

/-! For the actual one-sorted reverse-diagram vocabulary, relation type
on the entire carrier is precisely the earlier designated-sort type.
No restriction of the source's arbitrary relation type is needed. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

theoremₛ sl_union_single_sort_graph_iff_l {zero one D S R d X E}
    (single : ∀ s, M.mem s S ↔ s=zero)
    (dom : SL_domain_valid_d Z D S) :
    SL_union_designated_graph_d I zero one D R d X E ↔
      SL_designated_graph_d I zero one D R zero d X E := by
  obtain ⟨Y,hY⟩ := (dom.2.1 zero).mp ((single zero).mpr rfl)
  have eq {s A} (h : Rd_entry_d s A D) : s=zero ∧ A=Y := by
    have es := (single s).mp ((dom.2.1 s).mpr ⟨A,h⟩)
    exact ⟨es,dom.1.2 zero A Y (es ▸ h) hY⟩
  constructor
  · rintro ⟨hX,hE,read⟩
    have e : X=Y := Z.1.eq_of_same_members X Y (fun x => ⟨fun hx => by
      obtain ⟨s,A,hA,hxA⟩ := (hX x).mp hx
      exact (eq hA).2 ▸ hxA,fun hx => (hX x).mpr ⟨zero,Y,hY,hx⟩⟩)
    exact ⟨e.symm ▸ hY,hE,read⟩
  · rintro ⟨hX,hE,read⟩
    refine ⟨?_,hE,read⟩
    intro x
    constructor
    · exact fun hx => ⟨zero,X,hX,hx⟩
    · rintro ⟨s,A,hA,hx⟩
      exact ((eq hA).2.trans (eq hX).2.symm) ▸ hx

/-- Whole-carrier and designated single-sort types coincide for every
actual typed model of the concrete reverse-diagram vocabulary. -/
theoremₛ sl_union_single_sort_type_iff_l {ω zero one two P N B A}
    (v : SLReverseVocabData Z ω zero one two P) :
    SL_full_union_modeltype_d Z ω zero one P N B v.τ A ↔
      SL_full_modeltype_d Z ω zero one zero P N B v.τ A := by
  constructor
  · rintro ⟨L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,R,Vind,Vrel,
      hvocab,hframe,ctx,mdl,hd,dom,irel,rrel,active,hconst,hrel,hfun,htype⟩
    have eS := (sl_vocabcode_unique_l hvocab v.vocab).2.1
    subst S
    obtain ⟨m0,AI0,AR0,D0,J0,R0,Vind0,Vrel0,X,E,h,ctx0,mdl0,graph,iso⟩ := htype
    have em := (sl_contextmodel_unique_l ctx0 ctx).1
    subst m0
    have ed := (sl_modelcode_unique_l mdl0 mdl).1
    subst D0
    exact ⟨L,v.S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,R,Vind,Vrel,
      hvocab,hframe,ctx,mdl,hd,dom,irel,rrel,active,hconst,hrel,hfun,
      m,AI0,AR0,D,J0,R0,Vind0,Vrel0,X,E,h,ctx0,mdl0,
      (sl_union_single_sort_graph_iff_l Z v.hS dom).mp graph,iso⟩
  · rintro ⟨L,S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,R,Vind,Vrel,
      hvocab,hframe,ctx,mdl,hd,dom,irel,rrel,active,hconst,hrel,hfun,htype⟩
    have eS := (sl_vocabcode_unique_l hvocab v.vocab).2.1
    subst S
    obtain ⟨m0,AI0,AR0,D0,J0,R0,Vind0,Vrel0,X,E,h,ctx0,mdl0,graph,iso⟩ := htype
    have em := (sl_contextmodel_unique_l ctx0 ctx).1
    subst m0
    have ed := (sl_modelcode_unique_l mdl0 mdl).1
    subst D0
    exact ⟨L,v.S,Vi,Vr,Conf,AI,AR,CL,CT,RL,RT,RC,FL,FA,m,D,J,R,Vind,Vrel,
      hvocab,hframe,ctx,mdl,hd,dom,irel,rrel,active,hconst,hrel,hfun,
      m,AI0,AR0,D,J0,R0,Vind0,Vrel0,X,E,h,ctx0,mdl0,
      (sl_union_single_sort_graph_iff_l Z v.hS dom).mpr graph,iso⟩

#print axioms sl_union_single_sort_type_iff_l
end YesMetaZFC.SetTheory.Internal
