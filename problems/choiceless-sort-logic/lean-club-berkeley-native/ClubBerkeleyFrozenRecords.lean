import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-!
Native ZF bounded-record ingredient for Osinski Q7.3. All the stage
indices, sets of formulas, witnesses, truth records, type records,
and the elementary map are sets in an arbitrary model of ZF.
This module does not yet identify these records with the full recursive
sort-logic semantics or prove the whole compactness characterization.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A frozen type table records pairs (vocabulary, model); a frozen
truth table records pairs (model, sentence). The model code includes
its vocabulary, hence no extra coordinate is necessary. -/
def CbStages (μ U τ f F S : M.Domain) : Prop :=
  ∀ i, M.mem i μ → ∃ T, M.mem T U ∧ Rd_entry_d i T f ∧
    ∃ A, M.mem A U ∧ Rd_entry_d τ A F ∧
      ∀ φ, M.mem φ T → Rd_entry_d A φ S

def CbIncreasing (μ U f : M.Domain) : Prop :=
  ∀ i, M.mem i μ → ∀ j, M.mem j μ → M.mem i j →
    ∀ A, M.mem A U → ∀ B, M.mem B U →
      Rd_entry_d i A f → Rd_entry_d j B f → M.MemberSubset A B

set_predicate Cb_stages_formula_d / cb_stages_m (μ U τ f F S) in M using Z.1 satisfies cb_stages_read_l :=
  ⟪∀ i ∈ μ, ∃ T ∈ U, rd_entry0_sat_l(i,T,f) ∧
    (∃ A ∈ U, rd_entry0_sat_l(τ,A,F) ∧ (∀ ψ ∈ T, rd_entry0_sat_l(A,ψ,S)))⟫

set_predicate Cb_increasing_formula_d / cb_increasing_m (μ U f) in M using Z.1 satisfies cb_increasing_read_l :=
  ⟪∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → ∀ A ∈ U, ∀ B ∈ U,
    rd_entry0_sat_l(i,A,f) → rd_entry0_sat_l(j,B,f) → (∀ ψ ∈ A, ψ ∈ B)⟫

theoremₛ cb_stages_delta_l {n} (μ U τ f F S : Term n) :
    (cb_stages_m μ U τ f F S).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))))))

theoremₛ cb_increasing_delta_l {n} (μ U f : Term n) :
    (cb_increasing_m μ U f).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (.mem _ _) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.forallMem _ (.mem _ _))))))))

include Z

theoremₛ cb_stages_sat_l {n} (ρ : Env M n) (μ U τ f F S : Term n) :
    Formula.satisfies ρ (cb_stages_m μ U τ f F S) ↔
      CbStages (μ.eval ρ) (U.eval ρ) (τ.eval ρ) (f.eval ρ) (F.eval ρ) (S.eval ρ) := by
  simp only [cb_stages_m,CbStages,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

theoremₛ cb_increasing_sat_l {n} (ρ : Env M n) (μ U f : Term n) :
    Formula.satisfies ρ (cb_increasing_m μ U f) ↔
      CbIncreasing (μ.eval ρ) (U.eval ρ) (f.eval ρ) := by
  simp only [cb_increasing_m,CbIncreasing,Formula.satisfies_forallMem_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,Structure.MemberSubset]

/-- Actual internal first-order elementarity transfers the frozen
record assertion, including all stages of a possibly nonstandard
ordinal. No correctness of sort satisfaction in the smaller
transitive structure is assumed. -/
theoremₛ cb_stages_transfer_l {ω c N R j μ μ' U τ τ' f f' F S}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hμ : Rd_entry_d μ μ' j) (hU : Rd_entry_d U U j)
    (hτ : Rd_entry_d τ τ' j) (hf : Rd_entry_d f f' j)
    (hF : Rd_entry_d F F j) (hS : Rd_entry_d S S j) :
    CbStages μ U τ f F S ↔ CbStages μ' U τ' f' F S := by
  let φ : Formula 1 6 := cb_stages_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ (α τ₀ f₀ : M.Domain) : Env M 6 :=
    ⟨Fin.cases S (Fin.cases F (Fin.cases f₀ (Fin.cases τ₀ (Fin.cases U (fun _ => α))))),
      fun _ => S⟩
  have read (α τ₀ f₀ : M.Domain) : Formula.satisfies (ρ α τ₀ f₀) φ ↔
      CbStages α U τ₀ f₀ F S := cb_stages_sat_l Z .. 
  have move := smap_delta_l I Z hω hN hN hm hm map φ
    (by simp -implicitDefEqProofs [φ]) (cb_stages_delta_l ..)
    (ρ μ τ f) (ρ μ' τ' f') (Fin.cases hS (Fin.cases hF (Fin.cases hf (Fin.cases hτ (Fin.cases hU (fun _ => hμ))))))
  exact (read μ τ f).symm.trans (move.trans (read μ' τ' f'))

theoremₛ cb_increasing_transfer_l {ω c N R j μ μ' U f f'}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hμ : Rd_entry_d μ μ' j) (hU : Rd_entry_d U U j)
    (hf : Rd_entry_d f f' j) :
    CbIncreasing μ U f ↔ CbIncreasing μ' U f' := by
  let φ : Formula 1 3 := cb_increasing_m (.bound 2) (.bound 1) .newest
  let ρ (α f₀ : M.Domain) : Env M 3 := ⟨Fin.cases f₀ (Fin.cases U (fun _ => α)),fun _ => f₀⟩
  have read (α f₀ : M.Domain) : Formula.satisfies (ρ α f₀) φ ↔
      CbIncreasing α U f₀ := cb_increasing_sat_l Z ..
  have move := smap_delta_l I Z hω hN hN hm hm map φ
    (by simp -implicitDefEqProofs [φ]) (cb_increasing_delta_l ..)
    (ρ μ f) (ρ μ' f') (Fin.cases hf (Fin.cases hU (fun _ => hμ)))
  exact (read μ f).symm.trans (move.trans (read μ' f'))

/-- The exact frozen-record image-stage lemma of the argument, proved
in the internal model of ZF with its actual elementary graph. -/
theoremₛ cb_image_stage_l {ω c N R j μ μ' U τ τ' f f' F S T}
    (hω : M.IsOmega ω) (hN : M.TransitiveSet N)
    (hm : Smem_d I c N R) (map : Smap_d I ω c c N N j)
    (hμ : Rd_entry_d μ μ' j) (hU : Rd_entry_d U U j)
    (hτ : Rd_entry_d τ τ' j) (hf : Rd_entry_d f f' j)
    (hF : Rd_entry_d F F j) (hS : Rd_entry_d S S j)
    (criticalMoves : M.mem μ μ') (fix : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (stages : CbStages μ U τ f F S) (inc : CbIncreasing μ U f)
    (cover : ∀ φ, M.mem φ T → ∃ i, M.mem i μ ∧ ∃ B, M.mem B U ∧
      Rd_entry_d i B f ∧ M.mem φ B) :
    ∃ A, M.mem A U ∧ Rd_entry_d τ' A F ∧
      ∀ φ, M.mem φ T → ∃ φ', Rd_entry_d φ φ' j ∧ Rd_entry_d A φ' S := by
  have stages' := (cb_stages_transfer_l Z hω hN hm map hμ hU hτ hf hF hS).mp stages
  have inc' := (cb_increasing_transfer_l Z hω hN hm map hμ hU hf).mp inc
  obtain_dep ⟨B₀,hB₀,edge₀,A,hA,type,truth⟩ := stages' μ criticalMoves
  refine ⟨A,hA,type,fun φ hφ => ?_⟩
  obtain_dep ⟨i,hi,B,hB,edge,hφB⟩ := cover φ hφ
  have hBN := hN U (map.1.1.input_mem_of_pairMember hU) B hB
  obtain_dep ⟨B',hB'N,BB'⟩ := map.1.1.2.2 B hBN
  have hB'U := (map.member_l I Z hω hm hm BB' hU).mp hB
  have edge' := (map.entry_l Z hω hN hN hm hm (fix i hi) BB' hf).mp edge
  have hi' := (map.member_l I Z hω hm hm (fix i hi) hμ).mp hi
  have sub := inc' i hi' μ criticalMoves hi B' hB'U B₀ hB₀ edge' edge₀
  obtain_dep ⟨φ',_,φφ'⟩ := map.1.1.2.2 φ (hN B hBN φ hφB)
  have hφ' := (map.member_l I Z hω hm hm φφ' BB').mp hφB
  exact ⟨φ',φφ',truth φ' (sub φ' hφ')⟩

#print axioms cb_stages_transfer_l
#print axioms cb_image_stage_l
end YesMetaZFC.SetTheory.Internal
