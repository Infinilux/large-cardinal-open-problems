import UltraexactingNativeConstraints
import ClubBerkeleyCompactnessScheme
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Exact critical-point diagrams for the reverse implication of Q7.3.
The structure N can be any transitive set. The separate syntax/name
pool P is a pair-closed rank containing N, and the cut name is N itself.
The ordinal clause is the infinitary first-order sentence
∀y (y∈c_β → ∨_{α<β} y=c_α). It is used only for β<μ. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel UltraNative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- A well-formed signed finite constraint fits any pair-closed limit rank.
All formula numbers and all prefix lengths are internally finite. -/
theoremₛ cb_formula_code_exists_l {ω δ P a n F r f t}
    (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) (hV : V_d I δ P)
    (hωP : M.mem ω P) (hA : Sformula_d I ω a n F r)
    (hf : M.IsSetFunctionFromTo I f ω P) (ht : M.mem t P) :
    ∃ q b, M.mem q P ∧ FormulaRead_d I ω P q a b f t := by
  have close {x y p} (hx : M.mem x P) (hy : M.mem y P) (hp : I.Codes p x y) :=
    ZF.v_kpair_mem_l Z lim hV hx hy hp
  have zeroP (e : M.Domain) (he : ∀ x, ¬M.mem x e) : M.mem e P := by
    obtain_dep ⟨z,hz,hzω⟩ := hω.1.1
    have eq := Z.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))
    exact eq.symm ▸ v_transitive_l I hV ω hωP z hzω
  obtain_dep ⟨z,hz⟩ := sc_num_exists_l I Z hω hA
  obtain_dep ⟨b,hb,hB⟩ := sbound_exists_l I Z hω hA.2.1
  obtain_dep ⟨H,hH⟩ := fs_trace_exists_l I Z hω hf zeroP (fun _ _ _ => close)
  obtain_dep ⟨p,hp,hpb⟩ := hH.1.2.2 b hb
  have zP := v_transitive_l I hV ω hωP z (sc_num_natural_l I Z hω hz)
  have bP := v_transitive_l I hV ω hωP b hb
  obtain_dep ⟨v,cv⟩ := I.total b p
  obtain_dep ⟨w,cw⟩ := I.total z v
  obtain_dep ⟨q,cq⟩ := I.total t w
  exact ⟨q,b,close ht (close zP (close bP hp cv) cw) cq,
    z,p,n,F,r,⟨w,v,cq,cw,cv⟩,hz,hA,hB,hb,hf,H,hH,hpb⟩

theoremₛ cb_direct_code_exists_l {δ P t l r}
    (lim : M.IsLimitOrdinal δ) (hV : V_d I δ P)
    (ht : M.mem t P) (hl : M.mem l P) (hr : M.mem r P) :
    ∃ q, M.mem q P ∧ DirectCode_d I q t l r := by
  obtain_dep ⟨p,cp⟩ := I.total l r
  obtain_dep ⟨q,cq⟩ := I.total t p
  exact ⟨q,ZF.v_kpair_mem_l Z lim hV ht (ZF.v_kpair_mem_l Z lim hV hl hr cp) cq,p,cq,cp⟩

/-- The label set and the domain need not be the same set. -/
theoremₛ cb_signed_sat_l {ω P N c R g pos neg q a b f t v}
    (hω : M.IsOmega ω) (hM : Smdl_d I c N R)
    (hg : M.IsSetFunctionFromTo I g P N)
    (read : FormulaRead_d I ω P q a b f t) (rec : Fseq_recode_d I g f v) :
    SignedSat_d I ω P c g pos neg q ↔
      (t=pos ∧ Satisfies_d I ω c a v) ∨ (t=neg ∧ ¬Satisfies_d I ω c a v) := by
  constructor
  · rintro ⟨a',b',f',t',v',read',rec',hsat⟩
    obtain ⟨ea,eb,et,agree⟩ := formula_read_agree I Z hω read read'
    subst a'; subst b'; subst t'
    obtain ⟨z,p,n,F,r,hcode,hnum,hA,hB,hbw,hf,hpref⟩ := read
    obtain ⟨z',p',n',F',r',hcode',hnum',hA',hB',hbw',hf',hpref'⟩ := read'
    have hv := rec.function_l I Z hg hf
    have hv' := rec'.function_l I Z hg hf'
    have eq := supported_sat_agree I Z hM hA hB hv hv' (recode_agree I agree rec rec')
    exact (or_congr (and_congr_right fun _ => eq.symm)
      (and_congr_right fun _ => not_congr eq.symm)).mp hsat
  · intro hs
    exact ⟨a,b,f,t,v,read,rec,hs⟩

section Predicates
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

/-- The full signed ordinary elementary diagram without renaming the
old elements: the label x directly names x. -/
set_predicate CB_ord_diagram_d / cb_ord_diagram_m (ω P N c pos neg nt q) in M using J :=
  ⟪(∃ a b f t, FormulaRead_d(ω,P,q,a,b,f,t) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,ω,N) ∧
      ((Formula.satisfies_extensionalEq_iff_eq(t,pos) ∧ Satisfies_d(ω,c,a,f)) ∨
       (Formula.satisfies_extensionalEq_iff_eq(t,neg) ∧ ¬ Satisfies_d(ω,c,a,f)))) ∨
    (∃ x∈N, ∃ y∈N, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ DirectCode_d(q,nt,x,y))⟫

/-- The fresh ordinal-tag sentence q=(ot,β) is the abbreviation for
∀y(y∈c_β → ∨_{α∈β} y=c_α). Its truth is exactly the following test. -/
set_predicate CB_ord_clause_d / cb_ord_clause_m (g β) in M using J :=
  ⟪∃ x, Formula.satisfies_orderedPairMem_iff(β,x,g) ∧ ∀ y∈x, ∃ α∈β, Formula.satisfies_orderedPairMem_iff(α,y,g)⟫

set_predicate CB_ord_sat_d / cb_ord_sat_m (ω P c g pos neg mt nt ot q) in M using J :=
  ⟪ConstraintSat_d(ω,P,c,g,pos,neg,mt,nt,q) ∨ ∃ β, OrderedPairConvention.Interpretation.satisfies_code_iff(q,ot,β) ∧ CB_ord_clause_d(g,β)⟫

set_predicate CB_ord_stage_d / cb_ord_stage_m (ω P N c pos neg mt nt ot μ i q) in M using J :=
  ⟪CB_ord_diagram_d(ω,P,N,c,pos,neg,nt,q) ∨
    (∃ β∈μ, OrderedPairConvention.Interpretation.satisfies_code_iff(q,ot,β)) ∨ DirectCode_d(q,mt,N,μ) ∨
    (∃ ξ∈i, DirectCode_d(q,mt,ξ,N))⟫

set_predicate CB_ord_five_tags_d / cb_ord_five_tags_m (pos neg mt nt ot) in M using J :=
  ⟪TagsDistinct_d(pos,neg,mt,nt) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(ot,pos) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(ot,neg) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(ot,mt) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(ot,nt)⟫

end Predicates

/-- The ordinary constraints and the infinitary ordinal abbreviations
are disjoint syntactic constructors. -/
theoremₛ cb_ordinary_sat_read_l {ω P c g pos neg mt nt ot q}
    (tags : CB_ord_five_tags_d (M:=M) pos neg mt nt ot)
    (hOrd : Valid_d I ω P pos neg mt nt q) :
    CB_ord_sat_d I ω P c g pos neg mt nt ot q ↔ ConstraintSat_d I ω P c g pos neg mt nt q := by
  constructor
  · intro hs
    rcases hs with hs|⟨β,pair,_⟩
    · exact hs
    · exfalso
      rcases hOrd with ⟨a,b,f,t,read,sign⟩|⟨l,hl,r,hr,code⟩|⟨l,hl,r,hr,code⟩
      · obtain ⟨z,p,n,F,r,cd,_,_,_,_,_,_⟩ := read
        obtain ⟨w,v,hq,_,_⟩ := cd
        have eq := (I.injective pair hq).1
        exact sign.elim (fun h => tags.2.1 (eq.trans h)) (fun h => tags.2.2.1 (eq.trans h))
      · obtain ⟨p,cp,_⟩ := code
        exact tags.2.2.2.1 (I.injective pair cp).1
      · obtain ⟨p,cp,_⟩ := code
        exact tags.2.2.2.2 (I.injective pair cp).1
  · exact Or.inl

/-- A pure ordinal abbreviation forces the upper inclusion, not merely
membership of all named predecessors. -/
theoremₛ cb_ordinal_sat_read_l {ω P c g pos neg mt nt ot q β}
    (tags : CB_ord_five_tags_d (M:=M) pos neg mt nt ot)
    (pair : KPair_d M q ot β) :
    CB_ord_sat_d I ω P c g pos neg mt nt ot q ↔ CB_ord_clause_d I g β := by
  constructor
  · rintro (hs|⟨β',pair',h⟩)
    · exfalso
      rcases hs with ⟨a,b,f,t,v,read,rec,hs⟩|⟨l,r,x,y,code,_,_,_⟩|⟨l,r,x,y,code,_,_,_⟩
      · obtain ⟨z,p,n,F,r,cd,_,_,_,_,_,_⟩ := read
        obtain ⟨w,v,hq,_,_⟩ := cd
        have eq := (I.injective pair hq).1
        exact hs.elim (fun h => tags.2.1 (eq.trans h.1)) (fun h => tags.2.2.1 (eq.trans h.1))
      · obtain ⟨p,cp,_⟩ := code
        exact tags.2.2.2.1 (I.injective pair cp).1
      · obtain ⟨p,cp,_⟩ := code
        exact tags.2.2.2.2 (I.injective pair cp).1
    · exact (kpair_injective_l M pair pair').2.symm ▸ h
  · exact fun h => Or.inr ⟨β,pair,h⟩


/-- Widen the codomain of an assignment into the separate name pool. -/
theoremₛ cb_assignment_widen_l {ω N P f}
    (hf : M.IsSetFunctionFromTo I f ω N) (hNP : M.MemberSubset N P) :
    M.IsSetFunctionFromTo I f ω P := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro i hi
  obtain_dep ⟨x,hx,hix⟩ := hf.2.2 i hi
  exact ⟨x,hNP x hx,hix⟩

/-- Every entry in the ordinary diagram is a legal ordinary constraint. -/
theoremₛ cb_ord_diagram_valid_l {ω P N c pos neg mt nt q}
    (hNP : M.MemberSubset N P) (h : CB_ord_diagram_d I ω P N c pos neg nt q) :
    Valid_d I ω P pos neg mt nt q := by
  rcases h with ⟨a,b,f,t,read,hf,hs⟩|⟨x,hx,y,hy,hn,cd⟩
  · exact Or.inl ⟨a,b,f,t,read,hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · exact Or.inr (Or.inr ⟨x,hNP x hx,y,hNP y hy,cd⟩)

/-- Pure signed constraints are still exact with different domain and
constant-label sets. -/
theoremₛ cb_pure_signed_l {ω P N c R g pos neg mt nt q a b f t v}
    (hω : M.IsOmega ω) (hM : Smdl_d I c N R)
    (hg : M.IsSetFunctionFromTo I g P N) (tm : t≠mt) (tn : t≠nt)
    (read : FormulaRead_d I ω P q a b f t) (rec : Fseq_recode_d I g f v) :
    ConstraintSat_d I ω P c g pos neg mt nt q ↔
      (t=pos ∧ Satisfies_d I ω c a v) ∨ (t=neg ∧ ¬Satisfies_d I ω c a v) := by
  constructor
  · rintro (hs|⟨l,r,x,y,cd,_,_,_⟩|⟨l,r,x,y,cd,_,_,_⟩)
    · exact (cb_signed_sat_l Z hω hM hg read rec).mp hs
    · exact (tm (formula_direct_tag I read cd)).elim
    · exact (tn (formula_direct_tag I read cd)).elim
  · exact fun hs => Or.inl ((cb_signed_sat_l Z hω hM hg read rec).mpr hs)

/-- Every full model of the diagram admits an actual internal elementary
self-map of N. The elementary diagram covers all native formula codes
with every native full assignment, not just externally standard formulas. -/
theoremₛ cb_ord_diagram_embedding_l {ω δ P N c R g pos neg mt nt ot}
    (hω : M.IsOmega ω) (lim : M.IsLimitOrdinal δ) (hV : V_d I δ P)
    (hωP : M.mem ω P) (hNP : M.MemberSubset N P) (hM : Smdl_d I c N R)
    (hg : M.IsSetFunctionFromTo I g P N) (tags : CB_ord_five_tags_d pos neg mt nt ot)
    (hp : M.mem pos P) (hn : M.mem neg P) (hnt : M.mem nt P)
    (hdiag : ∀ q, M.mem q P → CB_ord_diagram_d I ω P N c pos neg nt q →
      CB_ord_sat_d I ω P c g pos neg mt nt ot q) :
    ∃ j, Smap_d I ω c c N N j ∧ M.IsRestrictionOf I j g N := by
  classical
  obtain_dep ⟨j,res⟩ := ZF.exists_restriction Z I g N
  have hj := res.isSetFunctionFromTo hg hNP
  have inj : M.IsSetInjectionFromTo I j N N := by
    refine ⟨hj,?_⟩
    intro x y w hx hy
    apply Classical.byContradiction
    intro hne
    have hgx := (res.2 x w).mp hx
    have hgy := (res.2 y w).mp hy
    obtain_dep ⟨q,hq,cd⟩ := cb_direct_code_exists_l Z lim hV hnt (hNP x hgx.1) (hNP y hgy.1)
    have d : CB_ord_diagram_d I ω P N c pos neg nt q := Or.inr ⟨x,hgx.1,y,hgy.1,hne,cd⟩
    have hs := (cb_ordinary_sat_read_l Z tags (cb_ord_diagram_valid_l Z hNP d)).mp (hdiag q hq d)
    exact ((pure_ne_constraint I tags.1 hg.1 cd hgx.2 hgy.2).mp hs) rfl
  obtain_dep ⟨C,hC⟩ := scode_exists_l I Z hω
  refine ⟨j,⟨inj,C,hC,?_⟩,res⟩
  intro a f v ha hf hv hmap
  obtain_dep ⟨n,F,r,hCode⟩ := (hC a).mp ha
  have hfP := cb_assignment_widen_l Z hf hNP
  have recV : Fseq_recode_d I g f v := by
    refine ⟨hv.1.1,fun i y => ⟨?_,?_⟩⟩
    · intro hy
      have hi := hv.input_mem_of_pairMember hy
      obtain_dep ⟨x,xN,hx⟩ := hf.2.2 i hi
      obtain_dep ⟨z,zN,hxz⟩ := hj.2.2 x xN
      have hz := hmap i hi x z hx hxz
      have eq := hv.1.2 i z y hz hy
      exact ⟨x,hx,eq ▸ ((res.2 x z).mp hxz).2⟩
    · rintro ⟨x,hix,hgx⟩
      exact hmap i (hf.input_mem_of_pairMember hix) x y hix
        ((res.2 x y).mpr ⟨hf.output_mem_of_pairMember hix,hgx⟩)
  constructor
  · intro hs
    obtain_dep ⟨q,b,hq,read⟩ := cb_formula_code_exists_l Z hω lim hV hωP hCode hfP hp
    have d : CB_ord_diagram_d I ω P N c pos neg nt q := Or.inl ⟨a,b,f,pos,read,hf,Or.inl ⟨rfl,hs⟩⟩
    have ht := (cb_ordinary_sat_read_l Z tags (cb_ord_diagram_valid_l Z hNP d)).mp (hdiag q hq d)
    have hh := (cb_pure_signed_l Z hω hM hg tags.1.2.1 tags.1.2.2.1 read recV).mp ht
    exact hh.elim And.right (fun h => (tags.1.1 h.1).elim)
  · intro hs
    apply Classical.byContradiction
    intro hno
    obtain_dep ⟨q,b,hq,read⟩ := cb_formula_code_exists_l Z hω lim hV hωP hCode hfP hn
    have d : CB_ord_diagram_d I ω P N c pos neg nt q := Or.inl ⟨a,b,f,neg,read,hf,Or.inr ⟨rfl,hno⟩⟩
    have ht := (cb_ordinary_sat_read_l Z tags (cb_ord_diagram_valid_l Z hNP d)).mp (hdiag q hq d)
    have hh := (cb_pure_signed_l Z hω hM hg tags.1.2.2.2.1 tags.1.2.2.2.2.1 read recV).mp ht
    exact hh.elim (fun h => tags.1.1 h.1.symm) (fun h => h.2 hs)

/-- An arbitrary model of all the ordinal defining sentences fixes
EVERY ordinal below μ. Minimal moved ordinal is constructed by actual
Separation, so the proof includes all nonstandard internal indices. -/
set_predicate CB_moved_d / cb_moved_m (j β) in M using Z.1 :=
  ⟪∃ y, rd_entry0_sat_l(β,y,j) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(β,y)⟫

theoremₛ cb_diagram_fixes_initial_l {ω N c R j g μ}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N) (hμ : M.IsOrdinal μ)
    (hμN : M.mem μ N) (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (res : M.IsRestrictionOf I j g N)
    (ord : ∀ β, M.mem β μ → CB_ord_clause_d I g β) :
    ∀ β, M.mem β μ → Rd_entry_d β β j := by
  classical
  have Nβ β (hb : M.mem β μ) := hN μ hμN β hb
  have no : ¬∃ β, M.mem β μ ∧ CB_moved_d (M:=M) j β := by
    rintro ⟨β,hb,hmv⟩
    obtainₛ L,hL := ⟪a∈μ | CB_moved_d(j,a)⟫
    obtain_dep ⟨κ,hκ,least⟩ := hμ.least_eq_l Z.1
      (fun a ha => ((hL a).mp ha).1) ⟨β,(hL β).mpr ⟨hb,hmv⟩⟩
    obtain ⟨hκμ,k,hjk,hne⟩ := (hL κ).mp hκ
    have fix α (ha : M.mem α κ) : Rd_entry_d α α j := by
      have haμ := hμ.transitive κ hκμ α ha
      obtain_dep ⟨y,_,hy⟩ := map.1.1.2.2 α (Nβ α haμ)
      have e : α=y := by
        apply Classical.byContradiction
        intro h
        have hαL := (hL α).mpr ⟨haμ,y,hy,h⟩
        rcases least α hαL with he|hh
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (he ▸ ha)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) κ ((hμ.mem hκμ).transitive α ha κ hh)
      exact e.symm ▸ hy
    obtain ⟨x,hgx,upper⟩ := ord κ hκμ
    have kN := map.1.1.output_mem_of_pairMember hjk
    have hxk : x=k := by
      have hgj := (res.2 κ k).mp hjk
      -- The ordinal test and the restriction use the same function graph.
      -- Functionality is inherited on N via restriction.
      have hxj := (res.2 κ x).mpr ⟨Nβ κ hκμ,hgx⟩
      exact map.1.1.1.2 κ x k hxj hjk
    subst x
    have sub1 : M.MemberSubset k κ := by
      intro y hy
      obtain ⟨α,ha,hgy⟩ := upper y hy
      have haμ := hμ.transitive κ hκμ α ha
      have jαy := (res.2 α y).mpr ⟨Nβ α haμ,hgy⟩
      have e := map.1.1.1.2 α y α jαy (fix α ha)
      exact e.symm ▸ ha
    have sub2 : M.MemberSubset κ k := fun α ha =>
      (map.member_l I Z hω hm hm (fix α ha) hjk).mp ha
    exact hne (Z.1.eq_of_same_members κ k (fun y => ⟨sub2 y,sub1 y⟩))
  intro β hβ
  obtain_dep ⟨y,_,hy⟩ := map.1.1.2.2 β (Nβ β hβ)
  have eq : β=y := Classical.byContradiction fun h => no ⟨β,hβ,y,hy,h⟩
  exact eq.symm ▸ hy


set_predicate CB_local_value_d / cb_local_value_m (N i l x) in M using Z.1 :=
  ⟪(l∈N ∧ Formula.satisfies_extensionalEq_iff_eq(x,l)) ∨
    (¬ l∈N ∧ Formula.satisfies_extensionalEq_iff_eq(x,i))⟫

/-- The actual local interpretation is identity on the old names and
assigns i to all other names, in particular the fresh name N. -/
theoremₛ cb_local_model_l {P N i}
    (hNP : M.MemberSubset N P) (hN : M.mem N P) (hi : M.mem i N) :
    ∃ g, M.IsSetFunctionFromTo I g P N ∧
      (∀ x, M.mem x N → Rd_entry_d x x g) ∧ Rd_entry_d N i g := by
  classical
  obtainₛ (point) g,hg,read := ⟪l∈P ↦ x∈N | CB_local_value_d(N,i,l,x)⟫ using I
  case value =>
    intro l hl
    by_cases hn : M.mem l N
    · refine ⟨l,hn,Or.inl ⟨hn,rfl⟩,?_⟩
      rintro y (⟨_,e⟩|⟨h,_⟩)
      · exact e.symm
      · exact (h hn).elim
    · refine ⟨i,hi,Or.inr ⟨hn,rfl⟩,?_⟩
      rintro y (⟨h,_⟩|⟨_,e⟩)
      · exact (hn h).elim
      · exact e.symm
  exact ⟨g,hg,fun x hx => (read x x).mpr ⟨hNP x hx,Or.inl ⟨hx,rfl⟩⟩,
    (read N i).mpr ⟨hN,Or.inr ⟨KP.mem_irrefl_d (ZF.modelsKP Z) N,rfl⟩⟩⟩

/-- Local stages are actually satisfiable in the original set N. -/
theoremₛ cb_ord_stage_local_l {ω P N c R pos neg mt nt ot μ i}
    (hω : M.IsOmega ω) (hNP : M.MemberSubset N P) (hN : M.TransitiveSet N)
    (NP : M.mem N P) (hμN : M.mem μ N) (hm : Smem_d I c N R)
    (tags : CB_ord_five_tags_d pos neg mt nt ot) (hi : M.mem i μ) :
    ∃ g, M.IsSetFunctionFromTo I g P N ∧ ∀ q,
      CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q → CB_ord_sat_d I ω P c g pos neg mt nt ot q := by
  have hiN := hN μ hμN i hi
  obtain_dep ⟨g,hg,fix,cut⟩ := cb_local_model_l Z hNP NP hiN
  refine ⟨g,hg,?_⟩
  intro q h
  rcases h with hd|⟨β,hβ,pair⟩|cd|⟨ξ,hξ,cd⟩
  · apply Or.inl
    rcases hd with ⟨a,b,f,t,read,hf,hs⟩|⟨x,hx,y,hy,hne,cd⟩
    · have rec₀ : Fseq_recode_d I g f f := by
        refine ⟨hf.1.1,fun k y => ⟨?_,?_⟩⟩
        · intro h
          exact ⟨y,h,fix y (hf.output_mem_of_pairMember h)⟩
        · rintro ⟨x,hfx,hgy⟩
          have eq := hg.1.2 x x y (fix x (hf.output_mem_of_pairMember hfx)) hgy
          exact eq ▸ hfx
      exact Or.inl ((cb_signed_sat_l Z hω hm.1 hg read rec₀).mpr hs)
    · exact (pure_ne_constraint I tags.1 hg.1 cd (fix x hx) (fix y hy)).mpr hne
  · have βN := hN μ hμN β hβ
    exact Or.inr ⟨β,pair,β,fix β βN,fun y hy => ⟨y,hy,fix y (hN β βN y hy)⟩⟩
  · exact Or.inl ((pure_mem_constraint I tags.1 hg.1 cd cut (fix μ hμN)).mpr hi)
  · exact Or.inl ((pure_mem_constraint I tags.1 hg.1 cd (fix ξ (hN i hiN ξ hξ)) cut).mpr hξ)

/-- Stages are increasing in the actual internal ordinal μ. -/
theoremₛ cb_ord_stage_increase_l {ω P N c pos neg mt nt ot μ i k q}
    (hk : M.IsOrdinal k) (hi : M.mem i k)
    (h : CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q) :
    CB_ord_stage_d I ω P N c pos neg mt nt ot μ k q := by
  rcases h with h|h|h|⟨ξ,hξ,cd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨ξ,hk.transitive i hi ξ hξ,cd⟩))

/-- Any expansion satisfying the entire ordinal diagram gives a genuine
self-embedding of N with critical point EXACTLY μ. -/
theoremₛ cb_ord_union_critical_l {ω δ P N c R g pos neg mt nt ot μ}
    (hω : M.IsOmega ω) (limP : M.IsLimitOrdinal δ) (hV : V_d I δ P)
    (hωP : M.mem ω P) (NP : M.mem N P) (hN : M.TransitiveSet N)
    (hμN : M.mem μ N) (limμ : M.IsLimitOrdinal μ) (hm : Smem_d I c N R)
    (hg : M.IsSetFunctionFromTo I g P N) (tags : CB_ord_five_tags_d pos neg mt nt ot)
    (hp : M.mem pos P) (hn : M.mem neg P) (hmt : M.mem mt P) (hnt : M.mem nt P) (hot : M.mem ot P)
    (hs : ∀ i, M.mem i μ → ∀ q, M.mem q P → CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q →
      CB_ord_sat_d I ω P c g pos neg mt nt ot q) :
    ∃ j μ', Smap_d I ω c c N N j ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ β, M.mem β μ → Rd_entry_d β β j) := by
  have hNP : M.MemberSubset N P := fun x hx => v_transitive_l I hV N NP x hx
  obtain_dep ⟨i,hi⟩ := limμ.2.1
  have diag q hq hd := hs i hi q hq (Or.inl hd)
  obtain_dep ⟨j,map,res⟩ := cb_ord_diagram_embedding_l Z hω limP hV hωP hNP hm.1 hg tags hp hn hnt diag
  have ord β (hβ : M.mem β μ) : CB_ord_clause_d I g β := by
    obtain_dep ⟨q,cp⟩ := I.total ot β
    have hq := ZF.v_kpair_mem_l Z limP hV hot (hNP β (hN μ hμN β hβ)) cp
    exact (cb_ordinal_sat_read_l Z tags cp).mp (hs i hi q hq (Or.inr (Or.inl ⟨β,hβ,cp⟩)))
  have fixed := cb_diagram_fixes_initial_l Z hω hN limμ.1 hμN hm map res ord
  obtain_dep ⟨μ',hμ'N,jμ⟩ := map.1.1.2.2 μ hμN
  have gμ := ((res.2 μ μ').mp jμ).2
  obtain_dep ⟨u,huN,gu⟩ := hg.2.2 N NP
  obtain_dep ⟨q,hq,cd⟩ := cb_direct_code_exists_l Z limP hV hmt NP (hNP μ hμN)
  have valid : Valid_d I ω P pos neg mt nt q := Or.inr (Or.inl ⟨N,NP,μ,hNP μ hμN,cd⟩)
  have huμ' := (pure_mem_constraint I tags.1 hg.1 cd gu gμ).mp
    ((cb_ordinary_sat_read_l Z tags valid).mp (hs i hi q hq (Or.inr (Or.inr (Or.inl cd)))))
  have ne : μ≠μ' := by
    intro he
    have huμ : M.mem u μ := he.symm ▸ huμ'
    obtain_dep ⟨k,hk,huk⟩ := limμ.2.2 u huμ
    obtain_dep ⟨q',hq',cd'⟩ := cb_direct_code_exists_l Z limP hV hmt (hNP u huN) NP
    have guu := ((res.2 u u).mp (fixed u huμ)).2
    have valid' : Valid_d I ω P pos neg mt nt q' := Or.inr (Or.inl ⟨u,hNP u huN,N,NP,cd'⟩)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) u ((pure_mem_constraint I tags.1 hg.1 cd' guu gu).mp
      ((cb_ordinary_sat_read_l Z tags valid').mp (hs k hk q' hq' (Or.inr (Or.inr (Or.inr ⟨u,huk,cd'⟩))))))
  have oμ' := map.ordinal_l Z hω hN hN hm hm jμ limμ.1
  have sub := map.ordinal_le_l Z hω hN hN hm hm jμ limμ.1
  have move : M.mem μ μ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) limμ.1 oμ' with he|hh|hh
    · exact (ne he).elim
    · exact hh
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) μ' (sub μ' hh)).elim
  exact ⟨j,μ',map,jμ,move,fixed⟩

#print axioms cb_ord_diagram_embedding_l
#print axioms cb_diagram_fixes_initial_l
#print axioms cb_ord_stage_local_l
#print axioms cb_ord_union_critical_l

section StageSets
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate CB_ord_stage_set_d / cb_ord_stage_set_m (ω P N c pos neg mt nt ot μ i B) in M using J :=
  ⟪∀ q, q∈B ↔ q∈P ∧ CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q)⟫
end StageSets

/-- The actual sequence of stage sets exists by Separation and
Replacement, not by selecting a model simultaneously for all i. -/
theoremₛ cb_ord_chain_exists_l {ω P N c pos neg mt nt ot μ}
    (hμ : M.IsOrdinal μ) : ∃ f T, CB_global_increasing_d (M:=M) μ f ∧
    (∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f) ∧
    (∀ i B, Rd_entry_d i B f → CB_ord_stage_set_d I ω P N c pos neg mt nt ot μ i B) ∧
    (∀ q, M.mem q T ↔ M.mem q P ∧ ∃ i, M.mem i μ ∧ CB_ord_stage_d I ω P N c pos neg mt nt ot μ i q) := by
  obtainₛ PP,hPP := ⟪𝒫(P)⟫
  obtainₛ (point) f,hf,read := ⟪i∈μ ↦ B∈PP | CB_ord_stage_set_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,B)⟫ using I
  case value =>
    intro i hi
    obtainₛ B,hB := ⟪q∈P | CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q)⟫ using I
    exact ⟨B,(hPP B).mpr (fun q hq => ((hB q).mp hq).1),hB,fun B' hB' =>
      Z.1.eq_of_same_members B B' (fun q => (hB q).trans (hB' q).symm)⟩
  obtainₛ T,hT := ⟪q∈P | ∃ i∈μ, CB_ord_stage_d(ω,P,N,c,pos,neg,mt,nt,ot,μ,i,q)⟫ using I
  have r i B (edge : Rd_entry_d i B f) := ((read i B).mp edge).2
  refine ⟨f,T,?_,?_,r,hT⟩
  · intro i hi k hk hik B D hB hD q hq
    obtain ⟨hqP,hs⟩ := (r i B hB q).mp hq
    exact (r k D hD q).mpr ⟨hqP,cb_ord_stage_increase_l Z (hμ.mem hk) hik hs⟩
  · intro i hi
    obtain_dep ⟨B,_,edge⟩ := hf.2.2 i hi
    exact ⟨B,edge⟩

section Fragment
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate CB_frag_type_d / cb_frag_type_m (P N τ g) in M using J :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(τ,P) ∧ Formula.satisfies_isFunctionFromTo_iff(g,P,N)⟫
set_predicate CB_frag_legal_d / cb_frag_legal_m (ω P pos neg mt nt ot k q) in M using J :=
  ⟪∃ μ τ, OrderedPairConvention.Interpretation.satisfies_code_iff(k,μ,τ) ∧
    Formula.satisfies_extensionalEq_iff_eq(τ,P) ∧
    (Valid_d(ω,P,pos,neg,mt,nt,q) ∨ ∃ β∈μ, OrderedPairConvention.Interpretation.satisfies_code_iff(q,ot,β))⟫
end Fragment

/-- A precise local ordinary infinitary constant-expansion fragment of
source logic (a separate compactness hypothesis, not a claim that the
complete sort syntax has been instantiated). The two schema arguments
are the vocabulary and model, the model and constraint, or (μ,τ) and
constraint, respectively. Parameters are ω,P,N,c,pos,neg,mt,nt,ot. -/
noncomputable def cbOrdFragmentType : BinarySchema 9 :=
  ⟨closedₛ cb_frag_type_m (𝒞:=kpair_convention_l) (.bound 9) (.bound 8) (.bound 1) .newest⟩
noncomputable def cbOrdFragmentSat : BinarySchema 9 :=
  ⟨closedₛ cb_ord_sat_m (𝒞:=kpair_convention_l) (.bound 10) (.bound 9) (.bound 7)
      (.bound 1) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest⟩
noncomputable def cbOrdFragmentLegal : BinarySchema 9 :=
  ⟨closedₛ cb_frag_legal_m (𝒞:=kpair_convention_l) (.bound 10) (.bound 9) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩

noncomputable def cbOrdFragmentEnv (ω P N c pos neg mt nt ot : M.Domain) : Env M 9 :=
  (((((((((⟨Fin.elim0,fun _ => ω⟩ : Env M 0).push ω).push P).push N).push c).push pos).push neg).push mt).push nt).push ot

theoremₛ cb_ord_frag_type_read_l (ω P N c pos neg mt nt ot τ g : M.Domain) :
    cbOrdFragmentType.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) τ g ↔ CB_frag_type_d I P N τ g := by
  simp only [cbOrdFragmentType,schema_read,cb_frag_type_sat_l I Z.1,cbOrdFragmentEnv,Definitional.Term.eval_newest]
  rfl

theoremₛ cb_ord_frag_sat_read_l (ω P N c pos neg mt nt ot g q : M.Domain) :
    cbOrdFragmentSat.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) g q ↔ CB_ord_sat_d I ω P c g pos neg mt nt ot q := by
  simp only [cbOrdFragmentSat,schema_read,cb_ord_sat_sat_l I Z.1,cbOrdFragmentEnv,Definitional.Term.eval_newest]
  rfl

theoremₛ cb_ord_frag_legal_read_l (ω P N c pos neg mt nt ot k q : M.Domain) :
    cbOrdFragmentLegal.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) k q ↔ CB_frag_legal_d I ω P pos neg mt nt ot k q := by
  simp only [cbOrdFragmentLegal,schema_read,cb_frag_legal_sat_l I Z.1,cbOrdFragmentEnv,Definitional.Term.eval_newest]
  rfl

/-- Instantiating actual chain compactness even on this restricted
ordinary infinitary sublanguage yields the exact critical point. -/
theoremₛ cb_ord_fragment_reverse_l {ω δ P N c R μ pos neg mt nt ot}
    (hω : M.IsOmega ω) (limP : M.IsLimitOrdinal δ) (hV : V_d I δ P)
    (hωP : M.mem ω P) (NP : M.mem N P) (hN : M.TransitiveSet N)
    (hμN : M.mem μ N) (limμ : M.IsLimitOrdinal μ) (hm : Smem_d I c N R)
    (tags : CB_ord_five_tags_d pos neg mt nt ot)
    (hp : M.mem pos P) (hn : M.mem neg P) (hmt : M.mem mt P) (hnt : M.mem nt P) (hot : M.mem ot P)
    (compact : CbChainCompact cbOrdFragmentType cbOrdFragmentSat cbOrdFragmentLegal
      (cbOrdFragmentEnv ω P N c pos neg mt nt ot) μ) :
    ∃ j μ', Smap_d I ω c c N N j ∧ Rd_entry_d μ μ' j ∧ M.mem μ μ' ∧
      (∀ β, M.mem β μ → Rd_entry_d β β j) := by
  have hNP : M.MemberSubset N P := fun x hx => v_transitive_l I hV N NP x hx
  obtain_dep ⟨f,T,inc,total,read,hT⟩ := cb_ord_chain_exists_l Z (ω:=ω) (P:=P) (N:=N) (c:=c)
    (pos:=pos) (neg:=neg) (mt:=mt) (nt:=nt) (ot:=ot) limμ.1
  obtain_dep ⟨k,hk⟩ := I.total μ P
  have covers : ∀ q, M.mem q T → ∃ i, M.mem i μ ∧ ∃ B, Rd_entry_d i B f ∧ M.mem q B := by
    intro q hq
    obtain ⟨hqP,i,hi,hs⟩ := (hT q).mp hq
    obtain_dep ⟨B,edge⟩ := total i hi
    exact ⟨i,hi,B,edge,(read i B edge q).mpr ⟨hqP,hs⟩⟩
  have localModels : ∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧ ∃ g,
      cbOrdFragmentType.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) P g ∧
        ∀ q, M.mem q B → cbOrdFragmentSat.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) g q := by
    intro i hi
    obtain_dep ⟨B,edge⟩ := total i hi
    obtain_dep ⟨g,hg,sat⟩ := cb_ord_stage_local_l Z (ω:=ω) (pos:=pos) (neg:=neg) (mt:=mt) (nt:=nt) (ot:=ot)
      hω hNP hN NP hμN hm tags hi
    exact ⟨B,edge,g,(cb_ord_frag_type_read_l Z ..).mpr ⟨rfl,hg⟩,fun q hq =>
      (cb_ord_frag_sat_read_l Z ..).mpr (sat q ((read i B edge q).mp hq).2)⟩
  have legal : ∀ q, M.mem q T → cbOrdFragmentLegal.denote (cbOrdFragmentEnv ω P N c pos neg mt nt ot) k q := by
    intro q hq
    obtain ⟨_,i,hi,hd⟩ := (hT q).mp hq
    apply (cb_ord_frag_legal_read_l Z ..).mpr
    refine ⟨μ,P,hk,rfl,?_⟩
    rcases hd with hd|⟨β,hβ,pair⟩|cd|⟨ξ,hξ,cd⟩
    · exact Or.inl (cb_ord_diagram_valid_l Z hNP hd)
    · exact Or.inr ⟨β,hβ,pair⟩
    · exact Or.inl (Or.inr (Or.inl ⟨N,NP,μ,hNP μ hμN,cd⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨ξ,hNP ξ (hN i (hN μ hμN i hi) ξ hξ),N,NP,cd⟩))
  obtain_dep ⟨g,hg,sat⟩ := compact P f T k hk inc covers localModels legal
  have fn := ((cb_ord_frag_type_read_l Z ..).mp hg).2
  exact cb_ord_union_critical_l Z hω limP hV hωP NP hN hμN limμ hm fn tags hp hn hmt hnt hot
    (fun i hi q hq hs => (cb_ord_frag_sat_read_l Z ..).mp (sat q ((hT q).mpr ⟨hq,i,hi,hs⟩)))

#print axioms cb_ord_chain_exists_l
#print axioms cb_ord_fragment_reverse_l

/-- A containing pair-closed rank exists in ZF without any use of
regular successor cardinals (which would be problematic without AC).
Use the Hartogs cardinal of a rank containing {N,ω}. -/
theoremₛ cb_ord_pool_exists_l {ω N} (hω : M.IsOmega ω) :
    ∃ δ P, M.IsLimitOrdinal δ ∧ V_d I δ P ∧ M.mem N P ∧ M.mem ω P := by
  obtainₛ a,ha := ⟪{N,ω}⟫
  obtain_dep ⟨α,V,hV,haV⟩ := ZF.v_cover_l I Z a
  have hNV := v_transitive_l I hV a haV N ((ha N).mpr (Or.inl rfl))
  have hωV := v_transitive_l I hV a haV ω ((ha ω).mpr (Or.inr rfl))
  have oα := v_ordinal_l I hV
  have oω := hω.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨δ,hδ⟩ := ZF.exists_hartogsNumber Z I V
  have hαδ := (hδ.2 α oα).mpr (ZF.exists_inclusionInjection Z I (fun i hi => ZF.v_ordinal_mem_l I Z hV hi))
  have hωδ := (hδ.2 ω oω).mpr (ZF.exists_inclusionInjection Z I (fun i hi => v_transitive_l I hV ω hωV i hi))
  have infinite : M.IsInfiniteCardinal I ω δ :=
    ⟨hδ.isCardinal Z I,ZF.exists_inclusionInjection Z I (hδ.1.transitive ω hωδ)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) infinite
  obtain_dep ⟨P,hP⟩ := ZF.v_exists_l I Z hδ.1
  have VP := ZF.v_mem_l I Z hV hP hαδ
  exact ⟨δ,P,lim,hP,v_transitive_l I hP V VP N hNV,v_transitive_l I hP V VP ω hωV⟩

/-- The five distinct finite tags are constructed in the model's ω. -/
theoremₛ cb_ord_tags_exists_l {ω} (hω : M.IsOmega ω) :
    ∃ pos neg mt nt ot, M.mem pos ω ∧ M.mem neg ω ∧ M.mem mt ω ∧ M.mem nt ω ∧ M.mem ot ω ∧
      CB_ord_five_tags_d (M:=M) pos neg mt nt ot := by
  obtain_dep ⟨pos,np⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨neg,nn⟩ := num_exists_l (ZF.modelsKP Z) 1
  obtain_dep ⟨mt,nm⟩ := num_exists_l (ZF.modelsKP Z) 2
  obtain_dep ⟨nt,ntn⟩ := num_exists_l (ZF.modelsKP Z) 3
  obtain_dep ⟨ot,no⟩ := num_exists_l (ZF.modelsKP Z) 4
  have memNat {n x} (h : Num_d n x) : M.mem x ω := num_mem_l Z.1 hω h
  have ne {n m x y} (hx : Num_d n x) (hy : Num_d m y) (hnm : n≠m) : x≠y :=
    fun e => hnm (num_injective_l (ZF.modelsKP Z) hx (e.symm ▸ hy))
  exact ⟨pos,neg,mt,nt,ot,memNat np,memNat nn,memNat nm,memNat ntn,memNat no,
    ⟨⟨ne np nn (by decide),ne np nm (by decide),ne np ntn (by decide),ne nn nm (by decide),ne nn ntn (by decide),ne nm ntn (by decide)⟩,
      ne no np (by decide),ne no nn (by decide),ne no nm (by decide),ne no ntn (by decide)⟩⟩

/-- The ordinary infinitary diagram fragment alone implies club
Berkeleyness. In the source question, full sort-logic compactness must
imply the fragment's compactness by its actual syntax/model translation.
The auxiliary coding rank, tags, and limit property of μ are derived
here, not additional large-cardinal or choice hypotheses. -/
theoremₛ cb_ord_fragment_berkeley_l {ω lam}
    (hω : M.IsOmega ω) (reg : M.IsRegularCardinal I lam)
    (compact : ∀ C N c R P pos neg mt nt ot, CbClub lam C →
      Smem_d I c N R → ∃ μ, M.mem μ C ∧ M.IsInfiniteCardinal I ω μ ∧
      CbChainCompact cbOrdFragmentType cbOrdFragmentSat cbOrdFragmentLegal
        (cbOrdFragmentEnv ω P N c pos neg mt nt ot) μ) :
    CbBerkeley Z ω lam := by
  refine ⟨reg,?_⟩
  intro C hC N hN hlamN
  obtain_dep ⟨c,R,mdl,read⟩ := smdl_membership_l I Z ⟨lam,hlamN⟩
  have hm : Smem_d I c N R := ⟨mdl,read⟩
  obtain_dep ⟨δ,P,limP,hV,NP,hωP⟩ := cb_ord_pool_exists_l Z (N:=N) hω
  obtain_dep ⟨pos,neg,mt,nt,ot,hp,hn,hm',hnt,hot,tags⟩ := cb_ord_tags_exists_l Z hω
  obtain_dep ⟨μ,hμC,inf,hCP⟩ := compact C N c R P pos neg mt nt ot hC hm
  have hμN := hN lam hlamN μ (hC.1 μ hμC)
  have limμ := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) inf
  have inP t ht := v_transitive_l I hV ω hωP t ht
  obtain_dep ⟨j,μ',map,entry,move,fix⟩ := cb_ord_fragment_reverse_l Z hω limP hV hωP NP hN hμN limμ hm tags
    (inP pos hp) (inP neg hn) (inP mt hm') (inP nt hnt) (inP ot hot) hCP
  exact ⟨c,R,j,μ,μ',hm,map,hμC,entry,move,fix⟩

#print axioms cb_ord_pool_exists_l
#print axioms cb_ord_fragment_berkeley_l
end YesMetaZFC.SetTheory.Internal
