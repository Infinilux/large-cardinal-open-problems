import KY.Prepared
import KY.SplitTransfer

namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal Model.Forcing Model.Forcing.Internal
open Guarded FirstOrderSemantics
universe u

/-- From ordinary consistency, obtain the actual internal parameters,
including a bijection in the direction κ⁺ → P(κ). The countability
statement is external. No head filter is supplied by the caller. -/
theorem ready (con : Consistent Source) :
    ∃ (M : Structure.{0}) (C : M.Models ZFC) (ω κ U B θ f : M.Domain)
      (m : Nm_measure_d κ U),
      let Z := ZFC.models_zf_l C
      let I := kp_pair_l (ZF.modelsKP Z)
      (∃ e : Nat → M.Domain, Function.Surjective e) ∧
      M.IsOmega ω ∧ M.mem ω κ ∧ M.IsCardinal I κ ∧
      M.IsPowerSetOf B κ ∧ M.IsHartogsNumber I θ κ ∧ M.IsSetBijectionFromTo I f θ B ∧
      RawCritical Z m.ultra ∧
      (∀ (P : Order M) (p : P.Pos), ∃ F, P.ExternalF F ∧ F p) ∧
      ∀ P : Order M, P.ChainCondition Z κ → ∀ p : P.Pos, JointGeneric C m P p := by
  obtain ⟨M,h,e,he⟩ := countablePrepared con
  obtain ⟨C,ω,κ,U,B,θ,hw,wk,ok,m,pow,succ,card⟩ := preparedIff.mp h
  have z := ZFC.models_zf_l C
  let i := kp_pair_l (ZF.modelsKP z)
  obtain ⟨f,hf⟩ := (show M.Equinumerous i B θ from card).symm z i
  exact ⟨M,C,ω,κ,U,B,θ,f,m,⟨e,he⟩,hw,wk,
    ed_cardinal_l i z ok m.ultra m.nonprincipal m.complete,pow,succ,hf,
    critical z m.ultra ok m.nonprincipal m.complete m.normal,
    fun P => P.externalThrough e he,fun _ cc => measuredGeneric C m e he cc⟩

/-- Only the pure forcing requests over the prepared theory remain
on this route. Neither a consistency implication nor a model of the
target theory is a field of the request. -/
def PreparedRequests : Prop :=
  ∀ F : List Sentence, (∀ s ∈ F, Plus constructionSentence s) →
    ∃ K : Guard, Derives Prepared (request K F)

theorem preparedUpper (force : PreparedRequests) (con : Consistent Source) :
    Consistent Target := by
  obtain ⟨M,h,e,he⟩ := countablePrepared con
  obtain ⟨C,_⟩ := preparedIff.mp h
  apply constructionTransfer
  apply finiteConsistency
  intro F sub
  obtain ⟨K,pr⟩ := force F sub
  obtain ⟨_,model⟩ := realizeRequest (ZFC.models_zf_l C) e he (sound_l h pr)
  exact consistent_l model

/-- A second route, allowing a different guard in each countable
prepared ground, with finitely many target instances at a time. -/
theorem semanticUpper
    (tests : ∀ M : Structure.{0}, M.Models Prepared → ∀ e : Nat → M.Domain,
      Function.Surjective e → ∀ F : List Sentence, (∀ s ∈ F, Plus constructionSentence s) →
        ∃ (P : Order M) (K : Guard) (A : Pool K P) (p : P.Pos), DenseModels A p F)
    (con : Consistent Source) : Consistent Target := by
  obtain ⟨M,h,e,he⟩ := countablePrepared con
  apply constructionTransfer
  apply finiteConsistency
  intro F sub
  obtain ⟨P,_,_,p,hp⟩ := tests M h e he F sub
  obtain ⟨_,_,_,mdl⟩ := hp p (P.pre.le_refl _)
  exact consistent_l mdl
end KY
