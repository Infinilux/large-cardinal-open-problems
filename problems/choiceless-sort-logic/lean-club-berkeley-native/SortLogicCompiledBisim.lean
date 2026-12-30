import SortLogicParsedImage
import SortLogicBisimulation

/-!
Compiled source and image states have actual loc Tarski matching
data. Atoms, all ranks, all ordinary child maps and both assignment
variant systems are derived from the native compiler. The only
remaining level-to-level condition is matching the genuine sort
expansions (handled by the separate extension lemma).
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/- The ordinary/WF tag disjointness required by the actual combined
query table follows immediately from exact parsing. -/
omit Z in theoremₛ sl_ex_no_wf_l {tx tw Nodes Ex WMap p q}
    (diff : tx≠tw)
    (rEx : ∀ p q, Rd_entry_d p q Ex ↔ M.mem p Nodes ∧ ∃ v, SL_b_code_d tx p v q)
    (rW : ∀ p w, Rd_entry_d p w WMap ↔ M.mem p Nodes ∧ ∃ q, SL_b_code_d tw p w q)
    (h : Rd_entry_d p q Ex) : ∀ w, ¬Rd_entry_d p w WMap := by
  intro w hw
  obtain_dep ⟨_,v,hv⟩ := (rEx p q).mp h
  obtain_dep ⟨_,r,hr⟩ := (rW p w).mp hw
  exact diff (sl_binary_tag_disjoint_l hv hr)

omit Z in theoremₛ sl_wf_no_ex_l {tx tw Nodes WF VMap p q}
    (diff : tx≠tw)
    (rWF : ∀ p q, Rd_entry_d p q WF ↔ M.mem p Nodes ∧ ∃ w, SL_b_code_d tw p w q)
    (rV : ∀ p v, Rd_entry_d p v VMap ↔ M.mem p Nodes ∧ ∃ q, SL_b_code_d tx p v q)
    (h : Rd_entry_d p q WF) : ∀ v, ¬Rd_entry_d p v VMap := by
  intro v hv
  obtain_dep ⟨_,w,hw⟩ := (rWF p q).mp h
  obtain_dep ⟨_,r,hr⟩ := (rV p v).mp hv
  exact diff (sl_binary_tag_disjoint_l hr hw)

/-- True loc matching of compiled source and image states. Model
interpretation and declaration hypotheses are actual graph
correspondences, provided by the native model pullback. -/
theoremₛ sl_compiled_local_bisim_l
    {ω c N R j lam μ U L L' H te tr tv tn tc tx tw ts root root' Hull Hull'
      Nodes Nodes' K' rk' Neg Neg' Con Con' Ex Ex' WF WF'
      VMap VMap' WMap WMap' SortVar SortVar' SortChild SortChild' SortNodes SortNodes'
      D J J' Rval Rval' Vind Vind' Vrel Vrel' P P' As As' Q Q' Base Base'}
    (hω : M.IsOmega ω) (hωN : M.mem ω N) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (oLam : M.IsOrdinal lam) (hμLam : M.mem μ lam)
    (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (indexBound : ∀ A α g, M.MemberSubset A U → M.mem α lam →
      M.IsSetInjectionFromTo I g A α → M.mem g N)
    (hU : M.TransitiveSet U) (hUN : M.MemberSubset U N)
    (tags : M.mem te ω ∧ M.mem tr ω ∧ M.mem tv ω ∧ M.mem tn ω ∧
      M.mem tc ω ∧ M.mem tx ω ∧ M.mem tw ω ∧ M.mem ts ω)
    (diff : tx≠tw)
    (hL : Rd_entry_d L L' j)
    (hH : M.IsSetInjective I H) (fnH : M.IsSetFunction I H)
    (readH : ∀ v v', Rd_entry_d v v' H ↔ M.mem v L ∧ Rd_entry_d v v' j)
    (hHull : M.TransitiveSet Hull) (hHull' : M.TransitiveSet Hull')
    (hroot : M.mem root Hull) (hroot' : M.mem root' Hull')
    (hrootU : M.mem root U) (hr : Rd_entry_d root root' j)
    (hS : SL_exact_support_d tn tc tx tw Hull root Nodes)
    (hS' : SL_exact_support_d tn tc tx tw Hull' root' Nodes')
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root)
    (syn' : RankedWFTruth.Syntax_d I Nodes' K' rk' Neg' Con' Ex' WF')
    (parse : SL_parse_tables_d tn tc tx tw ts Nodes Neg Con Ex WF VMap WMap SortVar SortChild SortNodes)
    (parse' : SL_parse_tables_d tn tc tx tw ts Nodes' Neg' Con' Ex' WF' VMap' WMap' SortVar' SortChild' SortNodes')
    (table : SL_compiled_tables_d Z te tr tv D J Rval Vind Vrel Nodes As P VMap WMap Q Base)
    (table' : SL_compiled_tables_d Z te tr tv D J' Rval' Vind' Vrel' Nodes' As' P' VMap' WMap' Q' Base')
    (ind : ∀ v v' s, Rd_entry_d v v' H → (Rd_entry_d v s Vind ↔ Rd_entry_d v' s Vind'))
    (rel : ∀ v v' c, Rd_entry_d v v' H → (Rd_entry_d v c Vrel ↔ Rd_entry_d v' c Vrel'))
    (const : ∀ v v' z, Rd_entry_d v v' H → (Rd_entry_d v z J ↔ Rd_entry_d v' z J'))
    (ordinary : ∀ v v' t, Rd_entry_d v v' H → (Rd_entry_d v t Rval ↔ Rd_entry_d v' t Rval')) :
    ∃ F G,
      RankedWFTruth.BisimData I Nodes Nodes' As As' Base Base' Neg Neg' Con Con' Ex Ex' WF WF' Q Q' F G ∧
      (∀ p p', Rd_entry_d p p' F ↔ M.mem p Nodes ∧ Rd_entry_d p p' j) ∧
      (∀ a a', Rd_entry_d a a' G ↔ M.mem a As ∧ M.mem a' As' ∧ SL_match_d I H a a') ∧
      (∀ p p', Rd_entry_d p p' F → (M.mem p SortNodes ↔ M.mem p' SortNodes')) := by
  obtain_dep ⟨sub,localNames⟩ := sl_legal_ordinary_support_l Z hU hrootU hHull hroot hS legal
  obtain_dep ⟨F,hF,rF⟩ := sl_support_bijection_l Z hω hωN hN hm map oLam hμLam fix indexBound hU hUN
    ⟨tags.2.2.2.1,tags.2.2.2.2.1,tags.2.2.2.2.2.1,tags.2.2.2.2.2.2.1⟩
    hHull hHull' hroot hroot' hS hS' sub hr (fun p A hp => (localNames p hp).2 A)
  obtain_dep ⟨hP,rP,rAs,hQ,_,rBase⟩ := table
  obtain_dep ⟨hP',rP',rAs',hQ',_,rBase'⟩ := table'
  obtain_dep ⟨G,rG⟩ := sl_matching_relation_exists_l I Z (F:=H) (As:=As) (As':=As')
  obtain_dep ⟨rNeg,rCon,rEx,rWF,rV,rW,rSV,rSC,rSort⟩ := parse
  obtain_dep ⟨rNeg',rCon',rEx',rWF',rV',rW',rSV',rSC',rSort'⟩ := parse'
  have perm v v' z (h : Rd_entry_d v v' H) : Rd_entry_d v z P ↔ Rd_entry_d v' z P' :=
    (rP v z).trans ((sl_value_rename_l I (ind v v' · h) (rel v v' · h)).trans (rP' v' z).symm)
  let qdata : SLQueryBisimData Z H P P' As As' Q Q' VMap VMap' WMap WMap' G :=
    ⟨fnH,hH,perm,hP,hP',rAs,rAs',hQ,hQ',rG⟩
  have node p p' (h : Rd_entry_d p p' F) := hF.1.1.input_mem_of_pairMember h
  have neg p p' q q' (hp : Rd_entry_d p p' F) (hq : Rd_entry_d q q' F) :=
    sl_unary_table_image_l Z hω hωN hN hm map tags.2.2.2.1 hF rF rNeg rNeg' hp hq
  have ex p p' q q' (hp : Rd_entry_d p p' F) (hq : Rd_entry_d q q' F) :=
    sl_binary_child_image_l Z hω hωN hN hm map tags.2.2.2.2.2.1 hF rF rEx rEx' hp hq
  have wf p p' q q' (hp : Rd_entry_d p p' F) (hq : Rd_entry_d q q' F) :=
    sl_binary_child_image_l Z hω hωN hN hm map tags.2.2.2.2.2.2.1 hF rF rWF rWF' hp hq
  have synClosed := (sl_ordinary_support_global_l Z hHull hroot hS).2.2.1
  have targetChild p (hp : M.mem p Nodes') : ∃ i, M.mem i K' ∧ Rd_entry_d p i rk' :=
    syn'.1.2.2 p hp
  have negD p q (hp : M.mem p Nodes') (h : Rd_entry_d p q Neg') : M.mem q Nodes' := by
    obtain_dep ⟨i,_,hpi⟩ := targetChild p hp
    exact ((syn'.2 p hp i hpi).1 q h).1
  have exD p q (hp : M.mem p Nodes') (h : Rd_entry_d p q Ex') : M.mem q Nodes' := by
    obtain_dep ⟨i,_,hpi⟩ := targetChild p hp
    exact ((syn'.2 p hp i hpi).2.2.1 q h).1
  have wfD p q (hp : M.mem p Nodes') (h : Rd_entry_d p q WF') : M.mem q Nodes' := by
    obtain_dep ⟨i,_,hpi⟩ := targetChild p hp
    exact ((syn'.2 p hp i hpi).2.2.2 q h).1
  have atom p p' a a' (hp : Rd_entry_d p p' F) (ha : Rd_entry_d a a' G) :
      Rd_entry_d p a Base ↔ Rd_entry_d p' a' Base' := by
    have loc := (localNames p (node p p' hp)).1
    have ac := sl_atom_code_match_image_l Z hω hωN hN hm map hL ((rF p p').mp hp).2
      ⟨tags.1,tags.2.1,tags.2.2.1⟩ ⟨loc.1,loc.2.1,loc.2.2.1⟩ readH
    have ma := (rG a a').mp ha
    have ar := sl_atom_bisim_l I ac ma.2.2 const ordinary
    exact (rBase p a).trans ⟨fun h => (rBase' p' a').mpr
      ⟨hF.1.1.output_mem_of_pairMember hp,ma.2.1,ar.mp h.2.2⟩,
      fun h => ⟨node p p' hp,ma.1,ar.mpr ((rBase' p' a').mp h).2.2⟩⟩
  have con p p' (hp : Rd_entry_d p p' F) :=
    sl_con_table_image_l Z hω hωN hN hm map tags.2.2.2.2.1 oLam hμLam fix indexBound hU hUN sub hF rF rCon rCon' hp
      (fun A h q hq => synClosed p (node p p' hp) q (Or.inr (Or.inl ⟨A,h,hq⟩)))
      ((localNames p (node p p' hp)).2)
  have ordAccess p p' a a' (hp : Rd_entry_d p p' F) (ha : Rd_entry_d a a' G)
      (hex : ∃ q, Rd_entry_d p q Ex) (hex' : ∃ q', Rd_entry_d p' q' Ex') :
      (∀ b, M.mem b As → RankedWFTruth.Access_d I Q p a b →
        ∃ b', M.mem b' As' ∧ Rd_entry_d b b' G ∧ RankedWFTruth.Access_d I Q' p' a' b') ∧
      (∀ b', M.mem b' As' → RankedWFTruth.Access_d I Q' p' a' b' →
        ∃ b, M.mem b As ∧ Rd_entry_d b b' G ∧ RankedWFTruth.Access_d I Q p a b) := by
    obtain_dep ⟨q,hq⟩ := hex
    obtain_dep ⟨q',hq'⟩ := hex'
    have vm := sl_binder_image_l Z hω hωN hN hm map tags.2.2.2.2.2.1 hF rF readH rV rV' hp
      ((localNames p (node p p' hp)).1.2.2.2.1)
    exact sl_ordinary_query_bisim_l Z qdata ha
      (sl_ex_no_wf_l diff rEx rW hq) (sl_ex_no_wf_l diff rEx' rW' hq') vm.1 vm.2
  have wfAccess p p' a a' (hp : Rd_entry_d p p' F) (ha : Rd_entry_d a a' G)
      (hwf : ∃ q, Rd_entry_d p q WF) (hwf' : ∃ q', Rd_entry_d p' q' WF') :
      (∀ b x y, M.mem b As → RankedWFTruth.WFaccess_d I Q p a b x y →
        ∃ b', M.mem b' As' ∧ Rd_entry_d b b' G ∧ RankedWFTruth.WFaccess_d I Q' p' a' b' x y) ∧
      (∀ b' x y, M.mem b' As' → RankedWFTruth.WFaccess_d I Q' p' a' b' x y →
        ∃ b, M.mem b As ∧ Rd_entry_d b b' G ∧ RankedWFTruth.WFaccess_d I Q p a b x y) := by
    obtain_dep ⟨q,hq⟩ := hwf
    obtain_dep ⟨q',hq'⟩ := hwf'
    have wm := sl_wf_binder_image_l Z hω hωN hN hm map tags.2.2.2.2.2.2.1 hF rF readH rW rW' hp
      ((localNames p (node p p' hp)).1.2.2.2.2.1)
    exact sl_wf_query_bisim_l Z qdata ha
      (sl_wf_no_ex_l diff rWF rV hq) (sl_wf_no_ex_l diff rWF' rV' hq') wm.1 wm.2
  refine ⟨F,G,?_,rF,rG,?_⟩
  · refine ⟨hF,fun a a' h => ⟨((rG a a').mp h).1,((rG a a').mp h).2.1⟩,
      atom,neg,ex,wf,negD,exD,wfD,fun p p' A hp hA => (con p p' hp).1 A hA,
      fun p p' A' hp hA' => (con p p' hp).2 A' hA',?_,?_,?_,?_⟩
    · intro p p' a a' b hp ha hex hb hacc
      obtain_dep ⟨q,hq⟩ := hex
      have qN := synClosed p (node p p' hp) q (Or.inr (Or.inr (Or.inl ((rEx p q).mp hq).2)))
      obtain_dep ⟨q',_,hqq'⟩ := hF.1.1.2.2 q qN
      have hex' : ∃ q', Rd_entry_d p' q' Ex' := ⟨q',(ex p p' q q' hp hqq').mp hq⟩
      exact (ordAccess p p' a a' hp ha ⟨q,hq⟩ hex').1 b hb hacc
    · intro p p' a a' b' hp ha hex' hb' hacc
      obtain_dep ⟨q',hq'⟩ := hex'
      obtain_dep ⟨q,_,hqq'⟩ := hF.2 q' (exD p' q' (hF.1.1.output_mem_of_pairMember hp) hq')
      have hex : ∃ q, Rd_entry_d p q Ex := ⟨q,(ex p p' q q' hp hqq').mpr hq'⟩
      exact (ordAccess p p' a a' hp ha hex ⟨q',hq'⟩).2 b' hb' hacc
    · intro p p' a a' b x y hp ha hwf hb hacc
      obtain_dep ⟨q,hq⟩ := hwf
      have qN := synClosed p (node p p' hp) q (Or.inr (Or.inr (Or.inr ((rWF p q).mp hq).2)))
      obtain_dep ⟨q',_,hqq'⟩ := hF.1.1.2.2 q qN
      have hwf' : ∃ q', Rd_entry_d p' q' WF' := ⟨q',(wf p p' q q' hp hqq').mp hq⟩
      exact (wfAccess p p' a a' hp ha ⟨q,hq⟩ hwf').1 b x y hb hacc
    · intro p p' a a' b' x y hp ha hwf' hb' hacc
      obtain_dep ⟨q',hq'⟩ := hwf'
      obtain_dep ⟨q,_,hqq'⟩ := hF.2 q' (wfD p' q' (hF.1.1.output_mem_of_pairMember hp) hq')
      have hwf : ∃ q, Rd_entry_d p q WF := ⟨q,(wf p p' q q' hp hqq').mpr hq'⟩
      exact (wfAccess p p' a a' hp ha hwf ⟨q',hq'⟩).2 b' x y hb' hacc
  · intro p p' hp
    rw [rSort,rSort']
    have jp := ((rF p p').mp hp).2
    constructor
    · rintro ⟨_,v,q,x,hx,hvq⟩
      have hvqN := hvq.mem_l M hN (hx.mem_l M hN (map.1.1.input_mem_of_pairMember jp)).2
      obtain_dep ⟨v',_,hvv'⟩ := map.1.1.2.2 v hvqN.1
      obtain_dep ⟨q',_,hqq'⟩ := map.1.1.2.2 q hvqN.2
      exact ⟨hF.1.1.output_mem_of_pairMember hp,v',q',
        sl_b_code_image_l Z hω hωN hN hm map tags.2.2.2.2.2.2.2 jp hvv' hqq' ⟨x,hx,hvq⟩⟩
    · rintro ⟨_,v',q',hc⟩
      obtain_dep ⟨v,q,_,_,h,_,_⟩ := sl_b_code_preimage_l Z hω hωN hN hm map tags.2.2.2.2.2.2.2 jp hc
      exact ⟨node p p' hp,v,q,h⟩

#print axioms sl_compiled_local_bisim_l
end YesMetaZFC.SetTheory.Internal
