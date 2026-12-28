import SortLogicSyntaxGraphs
import YesMetaZFC.SetTheory.Rank

/-!
Actual internal subformula support and rank graph for normalized
tagged syntax. The support is the least set closed under ordinary
logical children, with sort transitions terminal at each level.
It is constructed by Separation, and every genuine child has
strictly smaller native set rank.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_child_d / sl_child_m (tn tc tx tw p q) in M using Z.1 :=
  ⟪SL_u_code_d(tn,p,q) ∨ (∃ A, SL_u_code_d(tc,p,A) ∧ q∈A) ∨
    (∃ v, SL_b_code_d(tx,p,v,q)) ∨ (∃ w, SL_b_code_d(tw,p,w,q))⟫

set_predicate SL_closed_d / sl_closed_m (tn tc tx tw N) in M using Z.1 :=
  ⟪∀ p∈N, ∀ q, SL_child_d(tn,tc,tx,tw,p,q) → q∈N⟫

set_predicate SL_reach_d / sl_reach_m (tn tc tx tw U root q) in M using Z.1 :=
  ⟪∀ B, B⊆U → root∈B → SL_closed_d(tn,tc,tx,tw,B) → q∈B⟫

omit Z in theoremₛ sl_child_transitive_l {tn tc tx tw U p q} (hU : M.TransitiveSet U)
    (hp : M.mem p U) (h : SL_child_d tn tc tx tw p q) : M.mem q U := by
  rcases h with h|⟨A,h,hq⟩|⟨v,x,h,hx⟩|⟨w,x,h,hx⟩
  · exact (h.mem_l M hU hp).2
  · exact hU A (h.mem_l M hU hp).2 q hq
  · exact (hx.mem_l M hU (h.mem_l M hU hp).2).2
  · exact (hx.mem_l M hU (h.mem_l M hU hp).2).2

/-- Ordinary subformulas are exactly the least closed support inside
any transitive hull containing the root. This does not accidentally
parse unrelated sets in the transitive closure as formulas. -/
theoremₛ sl_support_exists_l {tn tc tx tw U root} (hU : M.TransitiveSet U) (hr : M.mem root U) :
    ∃ N, M.MemberSubset N U ∧ M.mem root N ∧ SL_closed_d tn tc tx tw N ∧
      (∀ B, M.MemberSubset B U → M.mem root B → SL_closed_d tn tc tx tw B → M.MemberSubset N B) := by
  obtainₛ N,hN := ⟪q∈U | SL_reach_d(tn,tc,tx,tw,U,root,q)⟫
  have sub : M.MemberSubset N U := fun x hx => ((hN x).mp hx).1
  refine ⟨N,sub,(hN root).mpr ⟨hr,fun _ _ h _ => h⟩,?_,?_⟩
  · intro p hp q hq
    have hqU := sl_child_transitive_l hU (sub p hp) hq
    exact (hN q).mpr ⟨hqU,fun B hs hb hc => hc p (((hN p).mp hp).2 B hs hb hc) q hq⟩
  · intro B hb hroot closed q hq
    exact ((hN q).mp hq).2 B hb hroot closed

/-- Each Kuratowski component has strictly smaller internal set rank.
This uses two actual membership steps of the ordered-pair code. -/
theoremₛ sl_kpair_component_rank_l {p a b α β}
    (hp : Rk_d I p α) (hb : Rk_d I b β) (h : KPair_d M p a b) : M.mem β α := by
  obtain_dep ⟨t,ht,htb⟩ := (kpair_union_l M h b).mpr (Or.inr rfl)
  obtain_dep ⟨γ,hγ⟩ := ZF.rk_exists_l I Z t
  exact (hp.ordinal I).transitive γ (ZF.rk_member_l I Z hγ hp ht) β (ZF.rk_member_l I Z hb hγ htb)

theoremₛ sl_child_rank_l {tn tc tx tw p q α β}
    (hp : Rk_d I p α) (hq : Rk_d I q β) (h : SL_child_d tn tc tx tw p q) :
    M.mem β α := by
  rcases h with h|⟨A,h,hqA⟩|⟨v,x,h,hx⟩|⟨w,x,h,hx⟩
  · exact sl_kpair_component_rank_l Z hp hq h
  · obtain_dep ⟨γ,hγ⟩ := ZF.rk_exists_l I Z A
    exact (hp.ordinal I).transitive γ (sl_kpair_component_rank_l Z hp hγ h) β
      (ZF.rk_member_l I Z hq hγ hqA)
  · obtain_dep ⟨γ,hγ⟩ := ZF.rk_exists_l I Z x
    exact (hp.ordinal I).transitive γ (sl_kpair_component_rank_l Z hp hγ h) β
      (sl_kpair_component_rank_l Z hγ hq hx)
  · obtain_dep ⟨γ,hγ⟩ := ZF.rk_exists_l I Z x
    exact (hp.ordinal I).transitive γ (sl_kpair_component_rank_l Z hp hγ h) β
      (sl_kpair_component_rank_l Z hγ hq hx)

/-- The raw support has an actual native rank function witnessing all
rank-decrease premises of the syntax parser, without assuming an
external well-foundedness of the ZF model. -/
theoremₛ sl_support_rank_exists_l {tn tc tx tw U N}
    (hN : M.MemberSubset N U) (closed : SL_closed_d tn tc tx tw N) :
    ∃ K rk, M.IsOrdinal K ∧ M.IsSetFunctionFromTo I rk N K ∧
      ∀ p q i, M.mem p N → Rd_entry_d p i rk → SL_child_d tn tc tx tw p q →
        RankedWFTruth.ChildBelow_d I N rk i q := by
  obtain_dep ⟨K,hK⟩ := ZF.rk_exists_l I Z U
  obtainₛ (point) rk,hrk,read := ⟪p∈N ↦ i∈K | Rk_d(p,i)⟫ using I
  case value =>
    intro p hp
    obtain_dep ⟨i,hi⟩ := ZF.rk_exists_l I Z p
    exact ⟨i,ZF.rk_member_l I Z hi hK (hN p hp),hi,fun j hj => rk_unique_l I Z.1 hi hj⟩
  refine ⟨K,rk,hK.ordinal I,hrk,fun p q i hp hpi hc => ?_⟩
  have hq := closed p hp q hc
  obtain_dep ⟨j,_,hqj⟩ := hrk.2.2 q hq
  exact ⟨hq,j,sl_child_rank_l Z ((read p i).mp hpi).2 ((read q j).mp hqj).2 hc,hqj⟩

/-- A normalized root has an actual support, internal rank and exact
syntax graphs. The only requirement is that the ambient hull contains
the root (a transitive hull always exists). -/
theoremₛ sl_root_syntax_exists_l {tn tc tx tw ts U root}
    (hU : M.TransitiveSet U) (hroot : M.mem root U) :
    ∃ N K rk Neg Con Ex WF VMap WMap SortVar SortChild SortNodes,
      M.MemberSubset N U ∧ M.mem root N ∧ M.IsOrdinal K ∧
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
  obtain_dep ⟨N,hN,hroot,closed,_⟩ := sl_support_exists_l Z (tn:=tn) (tc:=tc) (tx:=tx) (tw:=tw) hU hroot
  obtain_dep ⟨K,rk,hK,hrk,less⟩ := sl_support_rank_exists_l Z hN closed
  obtain_dep ⟨Neg,Con,Ex,WF,VMap,WMap,SortVar,SortChild,SortNodes,syn,rest⟩ :=
    sl_syntax_graphs_exists_l Z (ts:=ts) hU hN hrk
      (fun p q i hp hpi hc => less p q i hp hpi (Or.inl hc))
      (fun p A i hp hpi hc q hq => less p q i hp hpi (Or.inr (Or.inl ⟨A,hc,hq⟩)))
      (fun p v q i hp hpi hc => less p q i hp hpi (Or.inr (Or.inr (Or.inl ⟨v,hc⟩))))
      (fun p w q i hp hpi hc => less p q i hp hpi (Or.inr (Or.inr (Or.inr ⟨w,hc⟩))))
  exact ⟨N,K,rk,Neg,Con,Ex,WF,VMap,WMap,SortVar,SortChild,SortNodes,hN,hroot,hK,syn,rest⟩

#print axioms sl_support_exists_l
#print axioms sl_support_rank_exists_l
#print axioms sl_root_syntax_exists_l
end YesMetaZFC.SetTheory.Internal
