import ClubBerkeleySmallSyntax

/-! Uniform collection of genuine stage models for any pair of
definable semantic relations on model codes and sentence codes.
All quantifiers and the collected witness set are internal to ZF.
This continues the generic proof ingredient, not a claimed
implementation of the entire sort-logic syntax. -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Parameters from the semantic relations, followed by τ and f.
The two bound arguments are a stage index and a model code. -/
noncomputable def cbStageModelSchema {n : Nat} (typ sat : BinarySchema n) : BinarySchema (n+2) where
  code := closedₛ .conj
    (Formula.related typ (TermVector.boundParameters n 4) (.bound 3) .newest)
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.forallMem .newest
        (Formula.related sat (TermVector.boundParameters n 6) (.bound 2) .newest))))

omit Z in theorem cb_eval_params_six {n : Nat} (ρ : Env M n)
    (a b c d e f : M.Domain) :
    (TermVector.boundParameters n 6).evalEnv ((((((ρ.push a).push b).push c).push d).push e).push f) = ρ := by
  rw [Env.mk.injEq]
  constructor
  · funext entry
    simp [TermVector.evalEnv,TermVector.eval,TermVector.boundParameters,Env.push,Term.eval]
  · rfl

theoremₛ cbStageModel_read_l {n : Nat} (typ sat : BinarySchema n) (ρ : Env M n)
    (τ f i A : M.Domain) :
    (cbStageModelSchema typ sat).denote ((ρ.push τ).push f) i A ↔
      typ.denote ρ τ A ∧ ∃ B, Rd_entry_d i B f ∧
        ∀ ψ, M.mem ψ B → sat.denote ρ A ψ := by
  simp only [cbStageModelSchema,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_related_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1,
    TermVector.evalEnv_boundParameters_four,cb_eval_params_six,Definitional.Term.eval_newest]
  rfl

/-- One set collects stage-model witnesses for all stages, even
without any ordered or chosen sequence of these witnesses. -/
theoremₛ cb_collect_stage_models_l {n : Nat} (typ sat : BinarySchema n) (ρ : Env M n)
    {μ τ f : M.Domain}
    (localModels : ∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
      ∃ A, typ.denote ρ τ A ∧ ∀ ψ, M.mem ψ B → sat.denote ρ A ψ) :
    ∃ W, ∀ i, M.mem i μ → ∃ B, Rd_entry_d i B f ∧
      ∃ A, M.mem A W ∧ typ.denote ρ τ A ∧ ∀ ψ, M.mem ψ B → sat.denote ρ A ψ := by
  have total : ∀ i, M.mem i μ → ∃ A,
      (cbStageModelSchema typ sat).denote ((ρ.push τ).push f) i A := by
    intro i hi
    obtain_dep ⟨B,edge,A,hA,htrue⟩ := localModels i hi
    exact ⟨A,(cbStageModel_read_l Z typ sat ρ τ f i A).mpr ⟨hA,B,edge,htrue⟩⟩
  obtain_dep ⟨W,hW⟩ := ZF.collection_exists_d Z (cbStageModelSchema typ sat)
    ((ρ.push τ).push f) μ total
  refine ⟨W,fun i hi => ?_⟩
  obtain_dep ⟨A,hA,hmodel⟩ := hW i hi
  obtain_dep ⟨ht,B,edge,htrue⟩ := (cbStageModel_read_l Z typ sat ρ τ f i A).mp hmodel
  exact ⟨B,edge,A,hA,ht,htrue⟩

#print axioms cb_collect_stage_models_l
end YesMetaZFC.SetTheory.Internal
