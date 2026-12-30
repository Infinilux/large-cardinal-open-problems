import SortLogicPermissionRenaming
import SortLogicRestrictedAssignments
import SortLogicQueryTables

/-!
Concrete local semantic matching. Once an injective renaming of
the actual source names has been established, the ordinary relation
and equality truth, individual assignments, and both quantifier
variant relations match exactly. These are the local data used by
the ranked truth bisimulation theorem.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention} (I : C.Interpretation M)

def SLArgsMatch (H f f' : M.Domain) : Prop :=
  (∀ i v, M.PairMember I i v f → ∃ v', M.PairMember I i v' f' ∧ M.PairMember I v v' H) ∧
  (∀ i v', M.PairMember I i v' f' → ∃ v, M.PairMember I i v f ∧ M.PairMember I v v' H)

structure SLAtomCodeMatch (te tr tv p p' H : M.Domain) : Prop where
  eqF : ∀ x y, RankedRelationalTruth.BinTag_d I te p x y →
    ∃ x' y', RankedRelationalTruth.BinTag_d I te p' x' y' ∧
      M.PairMember I x x' H ∧ M.PairMember I y y' H
  eqB : ∀ x' y', RankedRelationalTruth.BinTag_d I te p' x' y' →
    ∃ x y, RankedRelationalTruth.BinTag_d I te p x y ∧
      M.PairMember I x x' H ∧ M.PairMember I y y' H
  relF : ∀ s f, RankedRelationalTruth.BinTag_d I tr p s f →
    ∃ s' f', RankedRelationalTruth.BinTag_d I tr p' s' f' ∧
      M.PairMember I s s' H ∧ SLArgsMatch I H f f'
  relB : ∀ s' f', RankedRelationalTruth.BinTag_d I tr p' s' f' →
    ∃ s f, RankedRelationalTruth.BinTag_d I tr p s f ∧
      M.PairMember I s s' H ∧ SLArgsMatch I H f f'
  varF : ∀ s f, RankedRelationalTruth.BinTag_d I tv p s f →
    ∃ s' f', RankedRelationalTruth.BinTag_d I tv p' s' f' ∧
      M.PairMember I s s' H ∧ SLArgsMatch I H f f'
  varB : ∀ s' f', RankedRelationalTruth.BinTag_d I tv p' s' f' →
    ∃ s f, RankedRelationalTruth.BinTag_d I tv p s f ∧
      M.PairMember I s s' H ∧ SLArgsMatch I H f f'

theoremₛ sl_atom_bisim_l {te tr tv p p' H J J' R R' a a'}
    (code : SLAtomCodeMatch I te tr tv p p' H)
    (ma : SL_match_d I H a a')
    (cst : ∀ v v' z, M.PairMember I v v' H →
      (M.PairMember I v z J ↔ M.PairMember I v' z J'))
    (rel : ∀ s s' t, M.PairMember I s s' H →
      (M.PairMember I s t R ↔ M.PairMember I s' t R')) :
    SL_atom_d I te tr tv J R p a ↔ SL_atom_d I te tr tv J' R' p' a' := by
  have lookup v v' z (h : M.PairMember I v v' H) :
      SL_lookup_d I J a v z ↔ SL_lookup_d I J' a' v' z :=
    or_congr (cst v v' z h) (ma v v' z h)
  have args f f' t (h : SLArgsMatch I H f f') :
      SL_read_args_d I J a f t ↔ SL_read_args_d I J' a' f' t :=
    sl_read_args_renamed_l I lookup h.1 h.2
  constructor
  · rintro (⟨x,y,z,h,hx,hy⟩|⟨s,f,t,h,ht,hr⟩|⟨s,f,t,A,h,ht,hA,hr⟩)
    · obtain ⟨x',y',hc,hxx',hyy'⟩ := code.eqF x y h
      exact Or.inl ⟨x',y',z,hc,(lookup x x' z hxx').mp hx,(lookup y y' z hyy').mp hy⟩
    · obtain ⟨s',f',hc,hss',hf⟩ := code.relF s f h
      exact Or.inr (Or.inl ⟨s',f',t,hc,(args f f' t hf).mp ht,(rel s s' t hss').mp hr⟩)
    · obtain ⟨s',f',hc,hss',hf⟩ := code.varF s f h
      exact Or.inr (Or.inr ⟨s',f',t,A,hc,(args f f' t hf).mp ht,(ma s s' A hss').mp hA,hr⟩)
  · rintro (⟨x',y',z,h,hx,hy⟩|⟨s',f',t,h,ht,hr⟩|⟨s',f',t,A,h,ht,hA,hr⟩)
    · obtain ⟨x,y,hc,hxx',hyy'⟩ := code.eqB x' y' h
      exact Or.inl ⟨x,y,z,hc,(lookup x x' z hxx').mpr hx,(lookup y y' z hyy').mpr hy⟩
    · obtain ⟨s,f,hc,hss',hf⟩ := code.relB s' f' h
      exact Or.inr (Or.inl ⟨s,f,t,hc,(args f f' t hf).mpr ht,(rel s s' t hss').mpr hr⟩)
    · obtain ⟨s,f,hc,hss',hf⟩ := code.varB s' f' h
      exact Or.inr (Or.inr ⟨s,f,t,A,hc,(args f f' t hf).mpr ht,(ma s s' A hss').mpr hA,hr⟩)

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

structure SLQueryBisimData (H P P' As As' Q Q' VMap VMap' WMap WMap' G : M.Domain) : Prop where
  names : M.IsSetFunction I H
  inj : M.IsSetInjective I H
  perm : ∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z P ↔ Rd_entry_d v' z P')
  relP : M.IsSetRelation I P
  relP' : M.IsSetRelation I P'
  assignments : ∀ a, M.mem a As ↔ SL_typed_assignment_d I P a
  assignments' : ∀ a, M.mem a As' ↔ SL_typed_assignment_d I P' a
  queries : SL_queries_d Z P As VMap WMap Q
  queries' : SL_queries_d Z P' As' VMap' WMap' Q'
  matchG : ∀ a a', Rd_entry_d a a' G ↔ M.mem a As ∧ M.mem a' As' ∧ SL_match_d I H a a'

/-- Ordinary variant access is truly preserved in both directions. -/
theoremₛ sl_ordinary_query_bisim_l
    {H P P' As As' Q Q' VMap VMap' WMap WMap' G p p' a a'}
    (d : SLQueryBisimData Z H P P' As As' Q Q' VMap VMap' WMap WMap' G)
    (ha : Rd_entry_d a a' G)
    (noWF : ∀ w, ¬Rd_entry_d p w WMap)
    (noWF' : ∀ w, ¬Rd_entry_d p' w WMap')
    (vf : ∀ v, Rd_entry_d p v VMap → ∃ v', Rd_entry_d p' v' VMap' ∧ Rd_entry_d v v' H)
    (vb : ∀ v', Rd_entry_d p' v' VMap' → ∃ v, Rd_entry_d p v VMap ∧ Rd_entry_d v v' H) :
    (∀ b, M.mem b As → RankedWFTruth.Access_d I Q p a b →
      ∃ b', M.mem b' As' ∧ Rd_entry_d b b' G ∧ RankedWFTruth.Access_d I Q' p' a' b') ∧
    (∀ b', M.mem b' As' → RankedWFTruth.Access_d I Q' p' a' b' →
      ∃ b, M.mem b As ∧ Rd_entry_d b b' G ∧ RankedWFTruth.Access_d I Q p a b) := by
  obtain_dep ⟨ha0,ha0',ma⟩ := (d.matchG a a').mp ha
  constructor
  · intro b hb hacc
    obtain_dep ⟨v,hv,hupdate⟩ := (sl_queries_ordinary_l Z d.queries noWF ha0 hb).mp hacc
    obtain_dep ⟨v',hv',hvv'⟩ := vf v hv
    obtain_dep ⟨b',hb',hupdate',mb⟩ := sl_match_update_forward_l I Z d.names d.inj
      d.relP' ((d.assignments' a').mp ha0') ma hvv' d.perm hupdate
    have hb0' := (d.assignments' b').mpr hb'
    exact ⟨b',hb0',(d.matchG b b').mpr ⟨hb,hb0',mb⟩,
      (sl_queries_ordinary_l Z d.queries' noWF' ha0' hb0').mpr ⟨v',hv',hupdate'⟩⟩
  · intro b' hb' hacc
    obtain_dep ⟨v',hv',hupdate'⟩ := (sl_queries_ordinary_l Z d.queries' noWF' ha0' hb').mp hacc
    obtain_dep ⟨v,hv,hvv'⟩ := vb v' hv'
    obtain_dep ⟨b,hb,hupdate,mb⟩ := sl_match_update_backward_l I Z d.names d.inj
      d.relP ((d.assignments a).mp ha0) ma hvv' d.perm hupdate'
    have hb0 := (d.assignments b).mpr hb
    exact ⟨b,hb0,(d.matchG b b').mpr ⟨hb0,hb',mb⟩,
      (sl_queries_ordinary_l Z d.queries noWF ha0 hb0).mpr ⟨v,hv,hupdate⟩⟩

/-- Simultaneous WF variants preserve the actual ordered pair of
values x,y, not just the truth of some existential test. -/
theoremₛ sl_wf_query_bisim_l
    {H P P' As As' Q Q' VMap VMap' WMap WMap' G p p' a a'}
    (d : SLQueryBisimData Z H P P' As As' Q Q' VMap VMap' WMap WMap' G)
    (ha : Rd_entry_d a a' G)
    (noEx : ∀ v, ¬Rd_entry_d p v VMap)
    (noEx' : ∀ v, ¬Rd_entry_d p' v VMap')
    (vf : ∀ v w r, KPair_d M r v w → Rd_entry_d p r WMap →
      ∃ v' w' r', KPair_d M r' v' w' ∧ Rd_entry_d p' r' WMap' ∧
        Rd_entry_d v v' H ∧ Rd_entry_d w w' H)
    (vb : ∀ v' w' r', KPair_d M r' v' w' → Rd_entry_d p' r' WMap' →
      ∃ v w r, KPair_d M r v w ∧ Rd_entry_d p r WMap ∧
        Rd_entry_d v v' H ∧ Rd_entry_d w w' H) :
    (∀ b x y, M.mem b As → RankedWFTruth.WFaccess_d I Q p a b x y →
      ∃ b', M.mem b' As' ∧ Rd_entry_d b b' G ∧ RankedWFTruth.WFaccess_d I Q' p' a' b' x y) ∧
    (∀ b' x y, M.mem b' As' → RankedWFTruth.WFaccess_d I Q' p' a' b' x y →
      ∃ b, M.mem b As ∧ Rd_entry_d b b' G ∧ RankedWFTruth.WFaccess_d I Q p a b x y) := by
  obtain_dep ⟨ha0,ha0',ma⟩ := (d.matchG a a').mp ha
  constructor
  · intro b x y hb hacc
    obtain_dep ⟨v,w,r,hr,hW,hupdate⟩ := (sl_queries_wf_l Z d.queries noEx ha0 hb).mp hacc
    obtain_dep ⟨v',w',r',hr',hW',hvv',hww'⟩ := vf v w r hr hW
    obtain_dep ⟨b',hb',hupdate',mb⟩ := sl_match_variant2_forward_l I Z d.names d.inj
      d.relP d.relP' ((d.assignments' a').mp ha0') ma hvv' hww' d.perm hupdate
    have hb0' := (d.assignments' b').mpr hb'
    exact ⟨b',hb0',(d.matchG b b').mpr ⟨hb,hb0',mb⟩,
      (sl_queries_wf_l Z d.queries' noEx' ha0' hb0').mpr ⟨v',w',r',hr',hW',hupdate'⟩⟩
  · intro b' x y hb' hacc
    obtain_dep ⟨v',w',r',hr',hW',hupdate'⟩ := (sl_queries_wf_l Z d.queries' noEx' ha0' hb').mp hacc
    obtain_dep ⟨v,w,r,hr,hW,hvv',hww'⟩ := vb v' w' r' hr' hW'
    obtain_dep ⟨b,hb,hupdate,mb⟩ := sl_match_variant2_backward_l I Z d.names d.inj
      d.relP d.relP' ((d.assignments a).mp ha0) ma hvv' hww' d.perm hupdate'
    have hb0 := (d.assignments b).mpr hb
    exact ⟨b,hb0,(d.matchG b b').mpr ⟨hb0,hb',mb⟩,
      (sl_queries_wf_l Z d.queries noEx ha0 hb0).mpr ⟨v,w,r,hr,hW,hupdate⟩⟩

#print axioms sl_atom_bisim_l
#print axioms sl_ordinary_query_bisim_l
#print axioms sl_wf_query_bisim_l
end YesMetaZFC.SetTheory.Internal
