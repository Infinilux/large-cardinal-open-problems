import SortLogicActualExpansion

/-!
A genuine fixed-level, first-order definable sentence satisfaction
predicate for the normalized native source syntax. It invokes the
actual state compiler and the actual unbounded sort transition.
The queried assignment at a sentence root is the native empty set.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

noncomputable def slActualSatSchema (k : Nat) : BinarySchema 10 where
  code := closedₛ .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (sl_compile_m (.bound 16) (.bound 15) (.bound 14) (.bound 13)
      (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 6) (.bound 5) (.bound 4)) <|
    .conj (sl_stateview_m (.bound 4) (.bound 3) (.bound 6) (.bound 5) (.bound 5)
      (.bound 2) (.bound 1) .newest) <|
    .conj (.forallE (.neg (.mem .newest (.bound 3)))) <|
    Formula.related (slSortSatSchema slActualExpandSchema k)
      (TermVector.boundParameters 10 7) (.bound 4) (.bound 3)

def SLActualSat (k : Nat) (te tr tv tn tc tx tw ts AllInd AllRel model root : M.Domain) : Prop :=
  ∃ s q a P As, SL_compile_d Z te tr tv tn tc tx tw ts model root s ∧
    SL_stateview_d s q model root root a P As ∧
    (∀ x, ¬M.mem x a) ∧
    (slSortSatSchema slActualExpandSchema k).denote
      (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) s q

theoremₛ sl_actual_sat_read_l (k : Nat)
    (te tr tv tn tc tx tw ts AllInd AllRel model root : M.Domain) :
    (slActualSatSchema k).denote (slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel) model root ↔
      SLActualSat Z k te tr tv tn tc tx tw ts AllInd AllRel model root := by
  simp only [slActualSatSchema,schema_read,SLActualSat,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,sl_compile_sat_l Z,sl_stateview_sat_l Z Z,
    Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_related_iff,cb_eval_params_seven,slExpandEnv,Term.eval_newest]
  rfl

/-- Sentence query data exist in every actual typed model. All tables
are genuine native sets and the empty assignment is legitimate without
choosing any values from the sort domains. -/
theoremₛ sl_actual_sentence_query_exists_l
    {ω te tr tv tn tc tx tw ts model root S D DomSets J R Vi Vr Vind Vrel Conf}
    (hω : M.IsOmega ω) (hmodel : SL_modelcode_d model D J R Vind Vrel)
    (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    ∃ s q a P As, SL_compile_d Z te tr tv tn tc tx tw ts model root s ∧
      SL_stateview_d s q model root root a P As ∧ ∀ x, ¬M.mem x a := by
  obtain_dep ⟨s,hc⟩ := sl_compile_exists_l Z hω hmodel hD hi hr hConf
  obtainₛ a,ha := ⟪∅[M]⟫
  have fn : M.IsSetFunction I a := ⟨fun x h => False.elim (ha x h),fun _ _ _ h _ =>
    h.elim fun x h => False.elim (ha x h.2)⟩
  obtain_dep ⟨q,P,As,_,view⟩ := sl_compiled_root_query_l Z hc hmodel fn
    (fun v z h => h.elim fun x h => False.elim (ha x h.2))
  exact ⟨s,q,a,P,As,hc,view,ha⟩

#print axioms sl_actual_sat_read_l
#print axioms sl_actual_sentence_query_exists_l
end YesMetaZFC.SetTheory.Internal
