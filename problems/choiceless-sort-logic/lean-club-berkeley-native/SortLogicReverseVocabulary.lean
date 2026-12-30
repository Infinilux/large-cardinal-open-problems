import SortLogicClubBerkeleyForward

/-! Concrete one-sorted vocabulary for the reverse ordinal-diagram
argument. Old constant names are the actual elements of P; the new
binary relation has label P itself, and variables have tags (P,i).
All declarations are genuine sets in the object model. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- The empty set is a function on the empty domain to any codomain. -/
theoremₛ sl_empty_function_l {e T} (he : ∀ x, ¬M.mem x e) :
    M.IsSetFunctionFromTo I e e T := by
  refine ⟨⟨fun x hx => (he x hx).elim,fun _ _ _ hx _ => ?_⟩,?_,fun x hx => (he x hx).elim⟩
  · obtain ⟨q,_,hq⟩ := hx
    exact (he q hq).elim
  · intro i
    exact ⟨fun hi => (he i hi).elim,fun ⟨_,q,_,hq⟩ => (he q hq).elim⟩

structure SLReverseVocabData (ω zero one two P : M.Domain) where
  τ : M.Domain
  L : M.Domain
  S : M.Domain
  W : M.Domain
  V : M.Domain
  AI : M.Domain
  CT : M.Domain
  RL : M.Domain
  RT : M.Domain
  RC : M.Domain
  cfg : M.Domain
  vocab : SL_vocabcode_d τ L S W zero zero AI zero P CT RL RT RC zero zero
  frame : SL_frame_valid_d Z ω L S W zero zero AI zero P CT RL RT RC zero zero
  hS : ∀ x, M.mem x S ↔ x=zero
  hRL : ∀ x, M.mem x RL ↔ x=P
  hRC : ∀ x, M.mem x RC ↔ x=cfg
  cfgTwo : SL_two_tuple_d I zero one cfg zero zero
  cfgFun : M.IsSetFunctionFromTo I cfg two S
  variableInj : M.IsSetInjectionFromTo I V ω W
  readAI : ∀ v s, Rd_entry_d v s AI ↔ M.mem v W ∧ s=zero
  readCT : ∀ v s, Rd_entry_d v s CT ↔ M.mem v P ∧ s=zero
  readRT : ∀ v c, Rd_entry_d v c RT ↔ v=P ∧ c=cfg
  nameIn : M.MemberSubset P L
  varIn : M.MemberSubset W L
  relIn : M.mem P L
  disjoint : ∀ v, M.mem v W → ¬M.mem v P
  empty : ∀ x, ¬M.mem x zero
  twoMem : ∀ i, M.mem i two ↔ i=zero ∨ i=one
  zeroOne : zero≠one
  twoNat : M.mem two ω

/-- Actual native finite vocabulary code, not an externally chosen
family of declarations. -/
theoremₛ sl_reverse_vocab_exists_l {ω zero one two P}
    (hP : M.TransitiveSet P) (hz : ∀ x, ¬M.mem x zero)
    (hzero : M.mem zero ω) (htwo : M.mem two ω)
    (hne : zero≠one) (hTwo : ∀ i, M.mem i two ↔ i=zero ∨ i=one) :
    Nonempty (SLReverseVocabData Z ω zero one two P) := by
  obtainₛ W0,hW0 := ⟪{P,P}⟫
  obtainₛ W,hW := ⟪W0 × ω⟫ using I
  obtainₛ Q,hQ := ⟪ω × W⟫ using I
  obtainₛ V,hV := ⟪q∈Q | ∃ i∈ω, ∃ w∈W, kpair0_sat_l(q,i,w) ∧ kpair0_sat_l(w,P,i)⟫
  have readW w : M.mem w W ↔ ∃ i, M.mem i ω ∧ KPair_d M w P i := by
    constructor
    · intro hw
      obtain_dep ⟨a,ha,i,hi,h⟩ := (hW w).mp hw
      have e : a=P := ((hW0 a).mp ha).elim id id
      exact ⟨i,hi,e ▸ h⟩
    · rintro ⟨i,hi,h⟩
      exact (hW w).mpr ⟨P,(hW0 P).mpr (Or.inl rfl),i,hi,h⟩
  have readV i w : Rd_entry_d i w V ↔ M.mem i ω ∧ M.mem w W ∧ KPair_d M w P i := by
    constructor
    · rintro ⟨q,hq,hqV⟩
      obtain_dep ⟨_,a,ha,b,hb,hq',hw⟩ := (hV q).mp hqV
      obtain ⟨e,e'⟩ := kpair_injective_l M hq hq'
      subst a; subst b
      exact ⟨ha,hb,hw⟩
    · rintro ⟨hi,hw,k⟩
      obtain_dep ⟨q,hq⟩ := I.total i w
      exact ⟨q,hq,(hV q).mpr ⟨(hQ q).mpr ⟨i,hi,w,hw,hq⟩,i,hi,w,hw,hq,k⟩⟩
  have Vinj : M.IsSetInjectionFromTo I V ω W := by
    refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
    · intro q hq
      obtain_dep ⟨_,a,_,b,_,p,_⟩ := (hV q).mp hq
      exact ⟨a,b,p⟩
    · intro i w v hw hv
      exact I.unique ((readV i w).mp hw).2.2 ((readV i v).mp hv).2.2
    · intro i
      constructor
      · intro hi
        obtain_dep ⟨w,hw⟩ := I.total P i
        exact ⟨w,(readV i w).mpr ⟨hi,(readW w).mpr ⟨i,hi,hw⟩,hw⟩⟩
      · rintro ⟨w,hw⟩
        exact ((readV i w).mp hw).1
    · intro i hi
      obtain_dep ⟨w,hw⟩ := I.total P i
      have wW := (readW w).mpr ⟨i,hi,hw⟩
      exact ⟨w,wW,(readV i w).mpr ⟨hi,wW,hw⟩⟩
    · intro i j w hi hj
      exact (I.injective ((readV i w).mp hi).2.2 ((readV j w).mp hj).2.2).2
  have Wdisj v (hv : M.mem v W) : ¬M.mem v P := by
    obtain ⟨i,_,h⟩ := (readW v).mp hv
    intro hmem
    exact KP.mem_irrefl_d (ZF.modelsKP Z) P (h.mem_l M hP hmem).1
  have WP v (hv : M.mem v W) : v≠P := by
    obtain ⟨i,_,h⟩ := (readW v).mp hv
    intro e
    subst v
    exact h.not_transitive_l M (KP.mem_irrefl_d (ZF.modelsKP Z)) hP
  obtainₛ S,hS0 := ⟪{zero,zero}⟫
  have hS x : M.mem x S ↔ x=zero := (hS0 x).trans ⟨fun h => h.elim id id,Or.inl⟩
  have zS := (hS zero).mpr rfl
  obtainₛ L0,hL0 := ⟪P ∪ W⟫
  obtainₛ L,hL := ⟪L0 ∪ W0⟫
  have inP : M.MemberSubset P L := fun x hx => (hL x).mpr (Or.inl ((hL0 x).mpr (Or.inl hx)))
  have inW : M.MemberSubset W L := fun x hx => (hL x).mpr (Or.inl ((hL0 x).mpr (Or.inr hx)))
  have inRel : M.mem P L := (hL P).mpr (Or.inr ((hW0 P).mpr (Or.inl rfl)))
  obtain_dep ⟨AI,ai,readAI⟩ := ZF.exists_constantFunction Z I (source:=W) (target:=ω) hzero
  obtain_dep ⟨CT,ct,readCT⟩ := ZF.exists_constantFunction Z I (source:=P) zS
  obtain_dep ⟨cfg,hcfg⟩ := sl_two_tuple_exists_l Z zero one zero zero
  have cfgFun := sl_two_tuple_function_l Z hne hTwo hcfg zS zS
  obtainₛ RC,hRC0 := ⟪{cfg,cfg}⟫
  have hRC x : M.mem x RC ↔ x=cfg := (hRC0 x).trans ⟨fun h => h.elim id id,Or.inl⟩
  have hRL x : M.mem x W0 ↔ x=P := (hW0 x).trans ⟨fun h => h.elim id id,Or.inl⟩
  obtain_dep ⟨RT,rt,readRT0⟩ := ZF.exists_constantFunction Z I (source:=W0) ((hRC cfg).mpr rfl)
  have readRT v c : Rd_entry_d v c RT ↔ v=P ∧ c=cfg := (readRT0 v c).trans (and_congr_left fun _ => hRL v)
  obtain_dep ⟨l,hl⟩ := I.total zero zero
  obtain_dep ⟨k,hk⟩ := I.total RC l
  obtain_dep ⟨j,hj⟩ := I.total RT k
  obtain_dep ⟨i,hi⟩ := I.total W0 j
  obtain_dep ⟨h,hh⟩ := I.total CT i
  obtain_dep ⟨g,hg⟩ := I.total P h
  obtain_dep ⟨f,hf⟩ := I.total zero g
  obtain_dep ⟨e,he⟩ := I.total AI f
  obtain_dep ⟨d,hd⟩ := I.total zero e
  obtain_dep ⟨c,hc⟩ := I.total zero d
  obtain_dep ⟨b,hb⟩ := I.total W c
  obtain_dep ⟨a,ha⟩ := I.total S b
  obtain_dep ⟨τ,hτ⟩ := I.total L a
  have vocab : SL_vocabcode_d τ L S W zero zero AI zero P CT W0 RT RC zero zero :=
    ⟨a,b,c,d,e,f,g,h,i,j,k,l,hτ,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩
  have frame : SL_frame_valid_d Z ω L S W zero zero AI zero P CT W0 RT RC zero zero := by
    refine ⟨fun x hx => (hS x).mp hx ▸ hzero,inW,fun x hx => (hz x hx).elim,inP,
      fun x hx => (hRL x).mp hx ▸ inRel,fun x hx => (hz x hx).elim,ai,sl_empty_function_l Z hz,
      ct,rt,sl_empty_function_l Z hz,fun x hx => (hz x hx).elim,?_,?_,fun v hv => (hz v hv).elim,?_,?_⟩
    · intro x hx
      exact ⟨two,htwo,(hRC x).mp hx ▸ cfgFun⟩
    · intro v hv
      exact ⟨hz v,Wdisj v hv,fun h => WP v hv ((hRL v).mp h)⟩
    · intro v hv hp
      exact KP.mem_irrefl_d (ZF.modelsKP Z) P ((hRL v).mp hp ▸ hv)
    · intro s n hsn
      obtain ⟨q,_,hq⟩ := hsn
      exact (hz q hq).elim
  exact ⟨⟨τ,L,S,W,V,AI,CT,W0,RT,RC,cfg,vocab,frame,hS,hRL,hRC,hcfg,cfgFun,Vinj,
    readAI,readCT,readRT,inP,inW,inRel,Wdisj,hz,hTwo,hne,htwo⟩⟩

#print axioms sl_reverse_vocab_exists_l
end YesMetaZFC.SetTheory.Internal
