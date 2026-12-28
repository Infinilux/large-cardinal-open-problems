import SortLogicActualSatisfaction

/-!
The global variable registries are part of the model code, not
external fixed parameters of the truth table. Consequently an
elementary map may rename arbitrary variable labels, while the
frozen external truth table uses only fixed finite syntax tags.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_contextmodel_d / sl_contextmodel_m (A model AllInd AllRel) in M using Z.1 :=
  ⟪∃ g, kpair0_sat_l(A,model,g) ∧ kpair0_sat_l(g,AllInd,AllRel)⟫

theoremₛ sl_contextmodel_exists_l (model AllInd AllRel : M.Domain) :
    ∃ A, SL_contextmodel_d A model AllInd AllRel := by
  obtain_dep ⟨g,hg⟩ := I.total AllInd AllRel
  obtain_dep ⟨A,hA⟩ := I.total model g
  exact ⟨A,g,hA,hg⟩

omit Z in theoremₛ sl_contextmodel_unique_l {A model model' AllInd AllRel AllInd' AllRel' : M.Domain}
    (h : SL_contextmodel_d A model AllInd AllRel)
    (h' : SL_contextmodel_d A model' AllInd' AllRel') :
    model=model' ∧ AllInd=AllInd' ∧ AllRel=AllRel' := by
  obtain_dep ⟨g,hA,hg⟩ := h
  obtain_dep ⟨g',hA',hg'⟩ := h'
  obtain ⟨em,eg⟩ := kpair_injective_l M hA hA'
  subst g'
  obtain ⟨ei,er⟩ := kpair_injective_l M hg hg'
  exact ⟨em,ei,er⟩

def slContextEnv (te tr tv tn tc tx tw ts : M.Domain) : Env M 8 :=
  (((((((⟨fun _ => te,fun _ => te⟩ : Env M 1).push tr).push tv).push tn).push tc).push tx).push tw).push ts

def slContextParams : TermVector 10 13 :=
  TermVector.ofFn (Fin.cases .newest (Fin.cases (.bound 1)
    (fun i : Fin 8 => .bound ⟨i.val+5,by omega⟩)))

omit Z in theorem sl_context_params_eval (te tr tv tn tc tx tw ts A p m AllInd AllRel : M.Domain) :
    slContextParams.evalEnv (((((slContextEnv te tr tv tn tc tx tw ts).push A).push p).push m).push AllInd |>.push AllRel) =
      slExpandEnv te tr tv tn tc tx tw ts AllInd AllRel := by
  rw [Env.mk.injEq]
  constructor
  · funext entry
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) entry
    · rfl
    · rfl
    · simp [slContextParams,TermVector.evalEnv,TermVector.eval,TermVector.get_ofFn,
        slContextEnv,slExpandEnv,Env.push,Term.eval]
  · rfl

omit Z in theorem sl_context_params_closed : slContextParams.FreeClosed := by
  intro entry
  change (slContextParams.get entry).freeSupport = []
  simp only [slContextParams,TermVector.get_ofFn]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) entry <;> rfl

noncomputable def slContextSatSchema (k : Nat) : BinarySchema 8 where
  code := ClosedFormula.of_open
    (.existsE <| .existsE <| .existsE <|
      .conj (sl_contextmodel_m (.bound 4) (.bound 2) (.bound 1) .newest)
        (Formula.related (slActualSatSchema k) slContextParams (.bound 2) (.bound 3)))
    (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,sl_context_params_closed])

theoremₛ sl_context_sat_read_l (k : Nat) (te tr tv tn tc tx tw ts A p : M.Domain) :
    (slContextSatSchema k).denote (slContextEnv te tr tv tn tc tx tw ts) A p ↔
      ∃ m AllInd AllRel, SL_contextmodel_d A m AllInd AllRel ∧
        SLActualSat Z k te tr tv tn tc tx tw ts AllInd AllRel m p := by
  simp only [slContextSatSchema,schema_read,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,sl_contextmodel_sat_l Z,Formula.satisfies_related_iff,
    sl_context_params_eval,sl_actual_sat_read_l Z,Term.eval_newest]
  rfl

#print axioms sl_contextmodel_exists_l
#print axioms sl_context_sat_read_l
end YesMetaZFC.SetTheory.Internal
