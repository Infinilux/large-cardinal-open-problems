import KYForcingContextTransport

/-! Reindex a factored target forcing by its exact order isomorphism
without changing the ground parameter codes used by the forcing
compiler. -/

namespace KYGroundModel.ForcingTransfer

open KYForcingNames GroundDischarge GroundForcing GroundNameAction
open KaragilaYuan.InternalLos
open scoped Classical

noncomputable section
universe u v w
variable {P Q Q' : Type u} {G : Type v} {K : Type w}
variable [Preorder P] [Preorder Q] [Preorder Q'] [Group G] [Group K]
variable [MulAction G P] [MulAction K Q] [MulAction K Q']


section PullbackAction

omit [MulAction K Q'] in
/-- A factored carrier can always use the pulled-back actual action; the
equivariance needed by reindexing is then a theorem rather than another
transport premise. This does not assert an independent formula for that
action in a separately chosen coordinate group. -/
@[instance_reducible] def pullbackAction (e : Q' ≃o Q) : MulAction K Q' where
  smul g q := e.symm (g • e q)
  one_smul q := by
    change e.symm ((1 : K) • e q) = q
    rw [one_smul,e.symm_apply_apply]
  mul_smul g h q := by
    change e.symm ((g*h) • e q) = e.symm (g • e (e.symm (h • e q)))
    rw [e.apply_symm_apply,mul_smul]

omit [MulAction K Q'] in
theorem pullbackAction_equivariant (e : Q' ≃o Q) (g : K) (q : Q') :
    letI := pullbackAction (K:=K) e
    e (g • q) = g • e q := by
  change e (e.symm (g • e q)) = _
  exact e.apply_symm_apply _

end PullbackAction

namespace Presentation

/-- An exact change of condition coordinates leaves the entire ground
carrier and every literal forcing-context parameter unchanged.
Reindexing changes only the encoders/decoders and semantic
interpretation of their entries. -/
def reindex (B : Presentation Q K) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q) : Presentation Q' K := by
  let enc : Q' → ZFSet.{u} := B.enc ∘ e
  let inj : Function.Injective enc := B.injective.comp e.injective
  let C := CanonicalDecoder.codedGround enc inj B.carrier B.transitive
  let D := B.context.poset
  let S := B.context.supports
  let A := B.context.actions
  let S' : GroundHS.SupportCodes C B.chain :=
    ⟨S.groupCode,S.indexCode,S.groups,S.indices,S.incidence,S.group_mem,S.group_exact,
      S.index_mem,S.index_exact,S.incidence_correct⟩
  let A' : UniformActionCodes C enc B.chain S' := {
    conditions := A.conditions
    actions := A.actions
    complete q := A.complete (e q)
    exactCode := by
      intro c hc
      obtain ⟨q,hq⟩ := A.exactCode c hc
      exact ⟨e.symm q,by simpa [enc] using hq⟩
    actionCorrect g q r := by
      change ZFSet.pair (S.groupCode g).val (ZFSet.pair (B.enc (e q)) (B.enc (e r)))∈
        A.actions.val ↔ g • q = r
      rw [A.actionCorrect,← action]
      exact e.injective.eq_iff }
  let D' : GroundAtomic.PosetCodes C enc := {
    conditions := D.conditions
    order := D.order
    complete q := D.complete (e q)
    exactCode := by
      intro c hc
      obtain ⟨q,hq⟩ := D.exactCode c hc
      exact ⟨e.symm q,by simpa [enc] using hq⟩
    correct p q := (D.correct (e p) (e q)).trans e.le_iff_le }
  exact ⟨enc,inj,B.carrier,(fun ha hb => B.transitive ha hb),B.model,B.chain,
    ⟨D',S',A',B.context.conditions_agree⟩⟩

@[simp] theorem reindex_enc (B : Presentation Q K) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q) (q : Q') :
    (B.reindex e action).enc q = B.enc (e q) := rfl

/-- All eleven compiler parameters, including supports, actions and
finite tags, are identically the same ground objects. -/
theorem reindex_parameters (B : Presentation Q K) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q) (i : Fin 11) :
    ((B.reindex e action).parameters i).val = (B.parameters i).val := by
  fin_cases i <;> rfl

end Presentation

namespace Transport

variable {A : Presentation P G} {B : Presentation Q K}

/-- Transport the existing ground embedding to the exact reindexed
presentation, preserving the given parameter identities by definition. -/
def reindexTarget (T : Transport A B) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q) : Transport A (B.reindex e action) where
  map := T.map
  elementary := T.elementary
  parameters i := Subtype.ext ((congrArg Subtype.val (T.parameters i)).trans
    (B.reindex_parameters e action i).symm)

/-- An exact factor equality for decoded conditions is enough: no new
equality of context parameter codes is needed after factorization. -/
theorem reindexTarget_factorCode (T : Transport A B) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q)
    (includeHead : P → Q') (h : ∀ p, e (includeHead p) = T.conditionImage p)
    (p : P) :
    ((T.reindexTarget e action).map (A.condition p)).val =
      (B.reindex e action).enc (includeHead p) := by
  change (T.map (A.condition p)).val = B.enc (e (includeHead p))
  rw [h,T.conditionImage_code]


/-- Literal fixed head codes and literal absence of tail bits suffice
directly; this version avoids comparing any arbitrary ambient name
representatives across the product reindexing. -/
theorem reindexTarget_factorCode_of_fixed (T : Transport A B) (e : Q' ≃o Q)
    (action : ∀ (g : K) (q : Q'), e (g • q) = g • e q)
    (includeHead : P → Q')
    (fixed : ∀ p, (T.map (A.condition p)).val = A.enc p)
    (emptyTail : ∀ p, B.enc (e (includeHead p)) = A.enc p) (p : P) :
    ((T.reindexTarget e action).map (A.condition p)).val =
      (B.reindex e action).enc (includeHead p) := by
  change (T.map (A.condition p)).val = B.enc (e (includeHead p))
  exact (fixed p).trans (emptyTail p).symm

end Transport

#print axioms KYGroundModel.ForcingTransfer.pullbackAction_equivariant
#print axioms KYGroundModel.ForcingTransfer.Presentation.reindex_parameters
#print axioms KYGroundModel.ForcingTransfer.Transport.reindexTarget
#print axioms KYGroundModel.ForcingTransfer.Transport.reindexTarget_factorCode
#print axioms KYGroundModel.ForcingTransfer.Transport.reindexTarget_factorCode_of_fixed

end
end KYGroundModel.ForcingTransfer

