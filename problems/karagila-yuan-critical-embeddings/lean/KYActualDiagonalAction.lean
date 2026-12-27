import KYActualTypedFactor
import KYActualRowActionFactor
import KYForcingContextReindex

/-! A bounded ground row permutation has no high action in the literal
measurable ultrapower split. The induced product action is exactly the old
head action, with no relabeling of the high component. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Ordinal Filter Set KYGroundModel.ForcingTransfer
open KaragilaYuan.GroundUltrapower GroundConditions GroundRows LiftedFactorization
open RowActionTables RowActionFactor NormalMeasureMahlo
open scoped SetLike Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ)
variable (hc : CompleteBelow U κ)
variable (tails : ContainsTails U) (normal : PressingDown U)
variable (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
variable (i₀ : κ.ord.ToType)

include hκ hc tails nonnull in
/-- Below the variable critical seed a ground automorphism is already
eventually the whole ground automorphism, because its Easton support
is bounded at the original κ cutoff. -/
theorem rowCut_diagonal_below (g : Rows κ) :
    rowCut U BelowSide (diagonal U g) = diagonal U g := by
  have hI := inaccessible_of_complete_nonprincipal U hκ hc nonnull
  have hcut : κ.ord ∈ KYEastonCohen.regularCutoffsThrough κ := ⟨κ,hI.isRegular,le_rfl,rfl⟩
  obtain ⟨β,hβ,hbd⟩ := g.property.2 κ.ord hcut
  let b : κ.ord.ToType := Ordinal.ToType.mk ⟨β,hβ⟩
  have hb : b.toOrd.val = β := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
  apply Germ.coe_eq.mpr
  filter_upwards [tails b] with a ha
  have ha' : β < a.toOrd.val := by
    rw [← hb]
    exact Ordinal.ToType.mk.symm.strictMono ha
  change restrictRows (BelowSide a) g = g
  apply Subtype.ext
  funext j n
  by_cases hj : BelowSide a j
  · simp [hj]
  · have hg : (g : FullRows κ) j n = 1 := by
      by_contra! hh
      have hl := hbd (a := j) ⟨n,hh⟩ (Cardinal.ord_lt_ord.mpr (stageCard_mem j).1)
      exact hj (hl.trans_lt ha')
    simp [hj,hg]

include hκ hc tails nonnull in
theorem rowCut_diagonal_high (g : Rows κ) :
    rowCut U HighSide (diagonal U g) = 1 := by
  have h := rowCuts_mul U (diagonal U g)
  rw [rowCut_diagonal_below U hκ hc tails nonnull] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

include tails in
theorem headProjection_diagonal (g : Rows κ) :
    headProjection U hκ hc nonnull normal (diagonal U g) = g := by
  apply (Germ.const_inj (l := (U : Filter κ.ord.ToType))).mp
  change diagonal U (headProjection U hκ hc nonnull normal (diagonal U g)) = diagonal U g
  rw [← headProjection_exact,rowCut_diagonal_below U hκ hc tails nonnull]

local notation "P" => GroundCondition κ
local notation "R" => TypedHigh U
local notation "E" => typedFactor U hκ hc tails normal nonnull i₀
local notation "I" => germOrderIso U hκ hc
local notation "S" => splitOrderIso U hκ hc tails normal nonnull i₀

private theorem split_typedFactor (p : P × R) :
    S (I (E p)) = (p.1,germHighOrderIso U hκ hc tails normal i₀ p.2) :=
  calc
    S (I (E p)) = S ((S).symm (p.1,germHighOrderIso U hκ hc tails normal i₀ p.2)) :=
      congrArg (⇑S) ((I).apply_symm_apply _)
    _ = _ := (S).apply_symm_apply _

/-- The exact pulled-back actual action of the diagonal fixes every
tail condition, not only the empty one. -/
theorem diagonal_product_action (g : Rows κ) (p : P × R) :
    (pullbackAction (K := GroupGerm U) E).smul (diagonal U g) p = (g • p.1,p.2) := by
  change (E).symm (diagonal U g • E p) = (g • p.1,p.2)
  apply (E).injective
  rw [(E).apply_symm_apply]
  apply (I).injective
  rw [germAction_natural]
  apply (S).injective
  rw [split_typedFactor]
  apply Prod.ext
  · rw [split_low_action U hκ hc tails normal nonnull i₀,
      headProjection_diagonal U hκ hc tails normal nonnull,split_typedFactor]
  · apply Subtype.ext
    rw [split_high_action U hκ hc tails normal nonnull i₀,
      rowCut_diagonal_high U hκ hc tails nonnull]
    let q : LiftedOrder U hκ hc := ⟨(S (I (E p))).2.val,(S (I (E p))).2.property.1⟩
    have hh := (actualAction U hκ hc).one_smul q
    have htail : q.val = (germHighOrderIso U hκ hc tails normal i₀ p.2).val := by
      exact congrArg (fun x : P × LiftedHighOrder U hκ hc => x.2.val)
        (split_typedFactor U hκ hc tails normal nonnull i₀ p)
    exact (congrArg (fun x : LiftedOrder U hκ hc => x.val) hh).trans htail

#print axioms rowCut_diagonal_high
#print axioms diagonal_product_action

end
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
