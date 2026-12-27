import KY.LiftGeneric
import KY.Construction

/-! Finite-fragment syntactic transfer. A source proof for each finite
list may use a different poset, guard and initial condition. The target
fragment need not contain all ZF schemas. A contradiction is reduced
using its actual finite Hilbert support, not an internal assertion of
soundness in a possibly nonstandard ground. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

open FirstOrderSemantics
variable {M : Structure.{u}}

noncomputable def block (K : Guard) : List Sentence → Formula 1 4
  | [] => .truth
  | s :: rest => .conj (translate K s.formula) (block K rest)

theorem blockClosed (K : Guard) (L : List Sentence) : (block K L).FreeClosed := by
  induction L with
  | nil => exact True.intro
  | cons s l ih => exact And.intro (closed K _ s.freeClosed) ih

theorem blockRead (K : Guard) (P : Order M) (p : M.Domain) (L : List Sentence) :
    Code_d M P.B P.R P.z (block K L) ⟨Fin.elim0,fun _ => P.z⟩ p ↔
      ∀ s ∈ L, forcesSentence K P s p := by
  induction L with
  | nil => simp [Code_d,block,Formula.satisfies_truth_iff]
  | cons s l ih =>
    simp only [Code_d,block,Formula.satisfies_conj_iff,List.forall_mem_cons] at *
    exact and_congr Iff.rfl ih

/-- A single sentence of the pure ground language. Its four existential
variables are the domain, order relation, zero and initial condition. -/
noncomputable def request (K : Guard) (L : List Sentence) : Sentence :=
  ⟨.existsE (.existsE (.existsE (.existsE
    (.conj (cond_order_m (.bound 3) (.bound 2) (.bound 1))
      (.conj (below_m (.bound 3) (.bound 2) (.bound 1) .newest .newest)
        (.conj (.existsE (test K)) (.conj (hereditary K) (block K L)))))))),
    by
      have hc : (hereditary K).FreeClosed := by
        simp -implicitDefEqProofs [hereditary,Definitional.Formula.FreeClosed,testClosed]
      exact And.intro (cond_order_m_freeClosed _ _ _ rfl rfl rfl)
        (And.intro (below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
          (And.intro (testClosed K) (And.intro hc (blockClosed K L))))⟩

theorem decode (Z : M.Models ZF) (K : Guard) (L : List Sentence)
    (h : M.SatisfiesSentence (request K L)) :
    ∃ (P : Order M) (_ : Pool K P) (p : P.Pos),
      ∀ s ∈ L, forcesSentence K P s p.val := by
  obtain ⟨a⟩ := M.nonempty
  have sat : Formula.satisfies (⟨Fin.elim0,fun _ => a⟩ : Env M 0)
      (request K L).formula := h _
  simp only [request,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    cond_order_sat_l Z.1,below_sat_l M Z.1] at sat
  obtain ⟨B,R,z,p,O,below,⟨t,tested⟩,her,proof⟩ := sat
  let P : Order M := ⟨B,R,z,O⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a⟩
  have pool : Pool K P :=
    ⟨⟨t,(testRead K M Z.1 B R z ρ p t).mp tested⟩,fun {_ _ _} ht sb =>
      (hereditaryRead K P Z.1 ρ p).mp her _ ht _ _ sb⟩
  have tr := (Formula.closed_env_l _ (blockClosed K L) (ρ := fenv_l ρ B R z p)
    (η := fenv_l (⟨Fin.elim0,fun _ => z⟩ : Env M 0) B R z p) rfl).mp proof
  exact ⟨P,pool,⟨p,below.1,below.2.1⟩,(blockRead K P p L).mp tr⟩

theorem realizeRequest (Z : M.Models ZF) (e : Nat → M.Domain) (he : Function.Surjective e)
    {K : Guard} {L : List Sentence} (h : M.SatisfiesSentence (request K L)) :
    ∃ W : Structure.{u}, W.Models (fun s => s ∈ L) := by
  obtain ⟨P,A,p,forces⟩ := decode Z K L h
  obtain ⟨G,g,gp⟩ := P.through e he p
  exact ⟨model A G,realizes A Z g gp forces⟩

private theorem pullList (T : SetTheory.Theory) (L : List (Logic.FirstOrder.Sentence ℒ))
    (sub : ∀ s ∈ L, fo_theory T s) :
    ∃ F : List Sentence, (∀ s ∈ F, T s) ∧ L = F.map fo_sentence := by
  induction L with
  | nil => exact ⟨List.nil,by simp,rfl⟩
  | cons s l ih =>
    obtain ⟨a,ha,rfl⟩ := sub s (by simp)
    obtain ⟨F,hF,rfl⟩ := ih fun t ht => sub t (List.mem_cons_of_mem _ ht)
    exact ⟨a::F,List.forall_mem_cons.mpr ⟨ha,hF⟩,rfl⟩

/-- A finite derivation in the native calculus uses finitely many original
Project sentences, even if distinct Project sentences have the same image. -/
theorem finiteConsistency {T : SetTheory.Theory}
    (finite : ∀ F : List Sentence, (∀ s ∈ F, T s) → Consistent (fun s => s ∈ F)) :
    Consistent T := by
  intro bad
  obtain ⟨support⟩ := Logic.FirstOrder.Derives.finiteTheorySupport bad
  obtain ⟨F,hF,eq⟩ := pullList T support.sentences support.subset
  apply finite F hF
  refine Logic.FirstOrder.Derives.theory_weaken ?_ support.derivation
  intro s hs
  change s ∈ support.sentences at hs
  rw [eq] at hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨a,ha,rfl⟩

/-- Syntactic reduction, parameterized only by derivations in the
source calculus. No filter, transitive model or truth lemma is an input. -/
theorem finiteTransfer {T : SetTheory.Theory}
    (proofs : ∀ F : List Sentence, (∀ s ∈ F, T s) →
      ∃ K : Guard, Derives Source (request K F))
    (con : Consistent Source) : Consistent T := by
  obtain ⟨M,C,k,m,e,he⟩ := countableSource con
  have src : M.Models Source := sourceIff.mpr ⟨C,k,m⟩
  apply finiteConsistency
  intro F sub
  obtain ⟨K,pr⟩ := proofs F sub
  obtain ⟨_,model⟩ := realizeRequest (ZFC.models_zf_l C) e he (sound_l src pr)
  exact consistent_l model

/-- The remaining proof obligation concerns the construction inputs.
Nonclosure and the properties of the derived ultrapower are proved in KY. -/
def ConstructionProofs : Prop :=
  ∀ F : List Sentence, (∀ s ∈ F, Plus constructionSentence s) →
    ∃ K : Guard, Derives Source (request K F)

theorem upperReduction (proofs : ConstructionProofs) (con : Consistent Source) :
    Consistent Target :=
  constructionTransfer (finiteTransfer proofs con)

end KY.Guarded
