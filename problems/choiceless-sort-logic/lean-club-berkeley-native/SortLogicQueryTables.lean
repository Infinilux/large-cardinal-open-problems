import SortLogicSyntaxClosure

/-!
One actual native access graph simultaneously realizes ordinary and
well-foundedness quantifier variants. Distinct parsed syntax tags
prevent any cross-interference between the two kinds of entries.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_queries_d / sl_queries_m (P As VMap WMap Q) in M using I, Z.1 :=
  ⟪∀ e, e∈Q ↔ SL_qentry_d(P,As,VMap,e) ∨ SL_wf_qentry_d(P,As,WMap,e)⟫

theoremₛ sl_queries_exists_l {P As N VMap WMap}
    (vdom : ∀ p v, Rd_entry_d p v VMap → M.mem p N)
    (wdom : ∀ p w, Rd_entry_d p w WMap → M.mem p N) :
    ∃ Q, SL_queries_d Z P As VMap WMap Q := by
  obtainₛ U1,h1 := ⟪⋃P⟫
  obtainₛ Vals,h2 := ⟪⋃U1⟫
  have bound v z (h : Rd_entry_d v z P) : M.mem z Vals := by
    obtain_dep ⟨q,hq,hqP⟩ := h
    obtain_dep ⟨t,ht,hz⟩ := (kpair_union_l M hq z).mpr (Or.inr rfl)
    exact (h2 z).mpr ⟨t,(h1 t).mpr ⟨q,hqP,ht⟩,hz⟩
  obtainₛ NA,hNA := ⟪N × As⟫ using I
  obtainₛ XX,hXX := ⟪Vals × Vals⟫ using I
  obtainₛ XB,hXB := ⟪XX × As⟫ using I
  obtainₛ Out,hOut := ⟪As∪XB⟫
  obtainₛ All,hAll := ⟪NA × Out⟫ using I
  obtainₛ Q,hQ := ⟪e∈All | SL_qentry_d(P,As,VMap,e) ∨ SL_wf_qentry_d(P,As,WMap,e)⟫ using I
  refine ⟨Q,fun e => (hQ e).trans ⟨And.right,?_⟩⟩
  intro h
  refine ⟨?_,h⟩
  rcases h with ⟨p,a,b,ha,hb,q,he,hq,v,hv,_⟩|⟨p,a,b,x,y,v,w,t,q,z,r,ha,hb,he,hq,ht,hz,hr,hW,hv⟩
  · exact (hAll e).mpr ⟨q,(hNA q).mpr ⟨p,vdom p v hv,a,ha,hq⟩,
      b,(hOut b).mpr (Or.inl hb),he⟩
  · have vx : Rd_entry_d v x P := by
      obtain_dep ⟨c,hc,hcb⟩ := hv.2.2.1
      exact ⟨c,hc,hv.2.1.2 c hcb⟩
    have wy : Rd_entry_d w y P := by
      obtain_dep ⟨c,hc,hcb⟩ := hv.2.2.2.1
      exact ⟨c,hc,hv.2.1.2 c hcb⟩
    have htXX := (hXX t).mpr ⟨x,bound v x vx,y,bound w y wy,ht⟩
    have hzXB := (hXB z).mpr ⟨t,htXX,b,hb,hz⟩
    exact (hAll e).mpr ⟨q,(hNA q).mpr ⟨p,wdom p r hW,a,ha,hq⟩,
      z,(hOut z).mpr (Or.inr hzXB),he⟩

/-- Ordinary access exactly matches the original one-variable variant. -/
theoremₛ sl_queries_ordinary_l {P As VMap WMap Q p a b}
    (hQ : SL_queries_d Z P As VMap WMap Q)
    (noWF : ∀ w, ¬ Rd_entry_d p w WMap)
    (ha : M.mem a As) (hb : M.mem b As) :
    RankedWFTruth.Access_d I Q p a b ↔ ∃ v, Rd_entry_d p v VMap ∧ SL_update_d I P a b v := by
  constructor
  · rintro ⟨q,hq,e,he,hQe⟩
    rcases (hQ e).mp hQe with
      ⟨p',a',b',_,_,q',he',hq',v,hv,hvar⟩|
      ⟨p',a',b',x,y,v,w,t,q',z,r,_,_,he',hq',ht,hz,hr,hW,hvar⟩
    · obtain ⟨rfl,rfl⟩ := I.injective he he'
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact ⟨v,hv,hvar⟩
    · obtain ⟨rfl,_⟩ := I.injective he he'
      obtain ⟨rfl,_⟩ := I.injective hq hq'
      exact False.elim (noWF r hW)
  · rintro ⟨v,hv,hvar⟩
    obtain_dep ⟨q,hq⟩ := I.total p a
    obtain_dep ⟨e,he⟩ := I.total q b
    exact ⟨q,hq,e,he,(hQ e).mpr (Or.inl ⟨p,a,b,ha,hb,q,he,hq,v,hv,hvar⟩)⟩

/-- WF access exactly matches the original simultaneous variant and
there is no contamination by ordinary quantifier entries. -/
theoremₛ sl_queries_wf_l {P As VMap WMap Q p a b x y}
    (hQ : SL_queries_d Z P As VMap WMap Q)
    (noEx : ∀ v, ¬ Rd_entry_d p v VMap)
    (ha : M.mem a As) (hb : M.mem b As) :
    RankedWFTruth.WFaccess_d I Q p a b x y ↔
      ∃ v w r, KPair_d M r v w ∧ Rd_entry_d p r WMap ∧ SL_variant2_d I P a b v w x y := by
  constructor
  · rintro ⟨t,z,ht,hz,q,hq,e,he,heQ⟩
    rcases (hQ e).mp heQ with
      ⟨p',a',b',_,_,q',he',hq',v,hv,hvar⟩|
      ⟨p',a',b',x',y',v,w,t',q',z',r,_,_,he',hq',ht',hz',hr,hW,hvar⟩
    · obtain ⟨rfl,_⟩ := I.injective he he'
      obtain ⟨rfl,_⟩ := I.injective hq hq'
      exact False.elim (noEx v hv)
    · obtain ⟨rfl,rfl⟩ := I.injective he he'
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      obtain ⟨rfl,rfl⟩ := I.injective hz hz'
      obtain ⟨rfl,rfl⟩ := I.injective ht ht'
      exact ⟨v,w,r,hr,hW,hvar⟩
  · rintro ⟨v,w,r,hr,hW,hvar⟩
    obtain_dep ⟨t,ht⟩ := I.total x y
    obtain_dep ⟨z,hz⟩ := I.total t b
    obtain_dep ⟨q,hq⟩ := I.total p a
    obtain_dep ⟨e,he⟩ := I.total q z
    exact ⟨t,z,ht,hz,q,hq,e,he,(hQ e).mpr (Or.inr
      ⟨p,a,b,x,y,v,w,t,q,z,r,ha,hb,he,hq,ht,hz,hr,hW,hvar⟩)⟩

#print axioms sl_queries_exists_l
#print axioms sl_queries_ordinary_l
#print axioms sl_queries_wf_l
end YesMetaZFC.SetTheory.Internal
