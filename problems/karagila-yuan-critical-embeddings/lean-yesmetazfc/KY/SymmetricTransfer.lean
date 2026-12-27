import KY.Basis
import KY.Ready

/-! Consistency transfer from a single forced construction sentence
on a support basis. The ZF schemas and existence of generics are proved
here and do not occur among the remaining forcing hypotheses. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

open LargeCardinal FirstOrderSemantics
universe v
variable {D : Type v} {H : M.Domain}

namespace Basis
variable (b : Basis K P H D)

include Z b
theorem forcedModel (e : Nat → M.Domain) (he : Function.Surjective e) (p : P.Pos)
    (σ : Sentence) (force : forcesSentence (hsGuard K) P σ p.val) :
    ∃ G, Generic_d M P.B P.R P.z G ∧ G p.val ∧ (model (b.pool Z) G).Models (Plus σ) := by
  obtain ⟨G,h,hp⟩ := P.through e he p
  refine ⟨G,h,hp,realizes (b.pool Z) Z h hp ?_⟩
  intro τ hτ
  rcases hτ with hτ | rfl
  · exact b.forcesZF Z e he p τ hτ
  · exact force

theorem pair (C : M.Models ZFC) {κ U : M.Domain} (m : Nm_measure_d κ U)
    (e : Nat → M.Domain) (he : Function.Surjective e)
    (cc : P.ChainCondition Z κ) (p : P.Pos) :
    let N := ultrapowerGround C m
    let j := diag C m
    let c := nu_models_zfc_l C m.ultra
    let el : Pe_d (M := M) (N := N) j := diagElementary C m
    let X := b.pool Z
    let Y := imagePool C c j el X
    ∃ G J, Generic_d M P.B P.R P.z G ∧ Generic_d N (j P.B) (j P.R) (j P.z) J ∧
      G p.val ∧ (model X G).Models ZF ∧ (model Y J).Models ZF ∧
      ∃ a : ∀ q, G q → J (j q), Pe_d (M := model X G)
        (N := model Y J) (lift C c j el X a) :=
  symmetricPair (b.pool Z) C m e he cc (b.system Z) p
end Basis

/-- Data to be produced in the chosen prepared model. The name
predicate is specified before taking its hereditary closure. -/
def ForcesOnBasis (M : Structure.{0}) (σ : Sentence) : Prop :=
  ∃ (P : Order M) (K : Guard) (H : M.Domain) (D : Type)
    (_ : Basis K P H D) (p : P.Pos), forcesSentence (hsGuard K) P σ p.val

/-- Generic metatheorem. The additional assertion may be any
closed sentence of the pure language. -/
theorem transferOnBasis {σ : Sentence}
    (instances : ∀ M : Structure.{0}, M.Models Prepared →
      ∀ e : Nat → M.Domain, Function.Surjective e → ForcesOnBasis M σ)
    (con : Consistent Source) : Consistent (Plus σ) := by
  obtain ⟨N,h,e,he⟩ := countablePrepared con
  obtain ⟨C,_⟩ := preparedIff.mp h
  obtain ⟨_,_,_,_,b,p,force⟩ := instances N h e he
  obtain ⟨_,_,_,mdl⟩ := b.forcedModel (ZFC.models_zf_l C) e he p σ force
  exact consistent_l mdl

/-- A sufficient single-sentence reduction for the separation theory.
The concrete Easton system and the displayed forcing assertion still
have to be provided. -/
theorem symmetricUpper
    (instances : ∀ M : Structure.{0}, M.Models Prepared →
      ∀ e : Nat → M.Domain, Function.Surjective e → ForcesOnBasis M constructionSentence)
    (con : Consistent Source) : Consistent Target :=
  constructionTransfer (transferOnBasis instances con)
end KY.Guarded
