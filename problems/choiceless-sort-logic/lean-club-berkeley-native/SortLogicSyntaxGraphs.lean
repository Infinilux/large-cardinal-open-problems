import SortLogicAtomSemantics
import SortLogicWFVariants
import SortLogicRankedSemantics

/-!
Actual tagged-pair syntax parsing. Negation and conjunction codes
carry their genuine child/constituent set. Ordinary and sort
quantifier codes carry the variable label and child; Q_WF carries
a pair of variable labels and its child. These are the
negation/conjunction/existential normalized tags of sort logic,
using Kuratowski pairs as a serialization of finite tuples.
The parser constructs every edge table by native ZF Separation.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_u_code_d / sl_u_code_m (tag p x) in M using Z.1 :=
  ⟪kpair0_sat_l(p,tag,x)⟫
set_predicate SL_b_code_d / sl_b_code_m (tag p v q) in M using Z.1 :=
  ⟪∃ x, kpair0_sat_l(p,tag,x) ∧ kpair0_sat_l(x,v,q)⟫

theoremₛ sl_unary_graph_exists_l {U N tag} (hU : M.TransitiveSet U) (hN : M.MemberSubset N U) :
    ∃ E, ∀ p q, Rd_entry_d p q E ↔ M.mem p N ∧ SL_u_code_d tag p q := by
  obtainₛ E,hE,read := ⟪p,q∈U | p∈N ∧ SL_u_code_d(tag,p,q)⟫ using I
  refine ⟨E,fun p q => (read p q).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨hp,hcode⟩
  exact ⟨hN p hp,(hcode.mem_l M hU (hN p hp)).2,hp,hcode⟩

theoremₛ sl_binary_graphs_exists_l {U N tag} (hU : M.TransitiveSet U) (hN : M.MemberSubset N U) :
    ∃ VMap Child,
      (∀ p v, Rd_entry_d p v VMap ↔ M.mem p N ∧ ∃ q, SL_b_code_d tag p v q) ∧
      (∀ p q, Rd_entry_d p q Child ↔ M.mem p N ∧ ∃ v, SL_b_code_d tag p v q) := by
  obtainₛ VMap,hV,readV := ⟪p,v∈U | p∈N ∧ ∃ q, SL_b_code_d(tag,p,v,q)⟫ using I
  obtainₛ Child,hC,readC := ⟪p,q∈U | p∈N ∧ ∃ v, SL_b_code_d(tag,p,v,q)⟫ using I
  have both (p v q : M.Domain) (hp : M.mem p N) (code : SL_b_code_d tag p v q) :
      M.mem v U ∧ M.mem q U := by
    obtain_dep ⟨x,hx,hvx⟩ := code
    exact hvx.mem_l M hU ((hx.mem_l M hU (hN p hp)).2)
  refine ⟨VMap,Child,fun p v => (readV p v).trans ⟨fun h => h.2.2,?_⟩,
    fun p q => (readC p q).trans ⟨fun h => h.2.2,?_⟩⟩
  · rintro ⟨hp,q,code⟩
    exact ⟨hN p hp,(both p v q hp code).1,hp,q,code⟩
  · rintro ⟨hp,v,code⟩
    exact ⟨hN p hp,(both p v q hp code).2,hp,v,code⟩

/-- Tagged syntax is parsed into exact ordinary rank-decreasing edges.
Sort quantifier nodes are terminal for one level of ranked truth; their
actual child and variable are retained in separate exact maps for the
unbounded expansion semantics. -/
theoremₛ sl_syntax_graphs_exists_l {U N K rk tn tc tx tw ts}
    (hU : M.TransitiveSet U) (hN : M.MemberSubset N U)
    (hrk : M.IsSetFunctionFromTo I rk N K)
    (hNeg : ∀ p q i, M.mem p N → Rd_entry_d p i rk → SL_u_code_d tn p q →
      RankedWFTruth.ChildBelow_d I N rk i q)
    (hCon : ∀ p A i, M.mem p N → Rd_entry_d p i rk → SL_u_code_d tc p A →
      ∀ q, M.mem q A → RankedWFTruth.ChildBelow_d I N rk i q)
    (hEx : ∀ p v q i, M.mem p N → Rd_entry_d p i rk → SL_b_code_d tx p v q →
      RankedWFTruth.ChildBelow_d I N rk i q)
    (hWF : ∀ p w q i, M.mem p N → Rd_entry_d p i rk → SL_b_code_d tw p w q →
      RankedWFTruth.ChildBelow_d I N rk i q) :
    ∃ Neg Con Ex WF VMap WMap SortVar SortChild SortNodes,
      RankedWFTruth.Syntax_d I N K rk Neg Con Ex WF ∧
      (∀ p q, Rd_entry_d p q Neg ↔ M.mem p N ∧ SL_u_code_d tn p q) ∧
      (∀ p A, Rd_entry_d p A Con ↔ M.mem p N ∧ SL_u_code_d tc p A) ∧
      (∀ p q, Rd_entry_d p q Ex ↔ M.mem p N ∧ ∃ v, SL_b_code_d tx p v q) ∧
      (∀ p q, Rd_entry_d p q WF ↔ M.mem p N ∧ ∃ w, SL_b_code_d tw p w q) ∧
      (∀ p v, Rd_entry_d p v VMap ↔ M.mem p N ∧ ∃ q, SL_b_code_d tx p v q) ∧
      (∀ p w, Rd_entry_d p w WMap ↔ M.mem p N ∧ ∃ q, SL_b_code_d tw p w q) ∧
      (∀ p v, Rd_entry_d p v SortVar ↔ M.mem p N ∧ ∃ q, SL_b_code_d ts p v q) ∧
      (∀ p q, Rd_entry_d p q SortChild ↔ M.mem p N ∧ ∃ v, SL_b_code_d ts p v q) ∧
      (∀ p, M.mem p SortNodes ↔ M.mem p N ∧ ∃ v q, SL_b_code_d ts p v q) := by
  obtain_dep ⟨Neg,rNeg⟩ := sl_unary_graph_exists_l Z (tag:=tn) hU hN
  obtain_dep ⟨Con,rCon⟩ := sl_unary_graph_exists_l Z (tag:=tc) hU hN
  obtain_dep ⟨VMap,Ex,rV,rEx⟩ := sl_binary_graphs_exists_l Z (tag:=tx) hU hN
  obtain_dep ⟨WMap,WF,rW,rWF⟩ := sl_binary_graphs_exists_l Z (tag:=tw) hU hN
  obtain_dep ⟨SortVar,SortChild,rSV,rSC⟩ := sl_binary_graphs_exists_l Z (tag:=ts) hU hN
  obtainₛ SortNodes,rSort := ⟪p∈N | ∃ v q, SL_b_code_d(ts,p,v,q)⟫
  refine ⟨Neg,Con,Ex,WF,VMap,WMap,SortVar,SortChild,SortNodes,⟨hrk,?_⟩,
    rNeg,rCon,rEx,rWF,rV,rW,rSV,rSC,rSort⟩
  intro p hp i hpi
  refine ⟨fun q hq => hNeg p q i hp hpi ((rNeg p q).mp hq).2,
    fun A hA q hq => hCon p A i hp hpi ((rCon p A).mp hA).2 q hq,?_,?_⟩
  · intro q hq
    obtain_dep ⟨v,h⟩ := ((rEx p q).mp hq).2
    exact hEx p v q i hp hpi h
  · intro q hq
    obtain_dep ⟨w,h⟩ := ((rWF p q).mp hq).2
    exact hWF p w q i hp hpi h

/- Distinct syntax tags cannot conflict, even when names or tuples
have arbitrary set codes. -/
omit Z in theoremₛ sl_unary_binary_tag_disjoint_l {t s p x v q : M.Domain}
    (h : SL_u_code_d t p x) (g : SL_b_code_d s p v q) : t=s := by
  obtain_dep ⟨y,hy,_⟩ := g
  exact (kpair_injective_l M h hy).1

omit Z in theoremₛ sl_binary_tag_disjoint_l {t s p v w q r : M.Domain}
    (h : SL_b_code_d t p v q) (g : SL_b_code_d s p w r) : t=s := by
  obtain_dep ⟨x,hx,_⟩ := h
  obtain_dep ⟨y,hy,_⟩ := g
  exact (kpair_injective_l M hx hy).1

#print axioms sl_syntax_graphs_exists_l
end YesMetaZFC.SetTheory.Internal
