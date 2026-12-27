import KYActualForcingTransport
import KYActualTypedFactor
import KYForcingContextReindex

/-! Fully typed product presentation of the actual lifted Easton forcing:
actual group action pulled back by the exact factorization, literal
fixed empty-tail head and the existing first-order lift data interface. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set KYGroundModel KYGroundModel.GroundDischarge
open KYGroundModel.ForcingTransfer KYForcingNames KYForcingNames.Atomic
open KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables
open scoped Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
  (tails : ContainsTails U) (normal : PressingDown U)
  (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
  (i₀ : κ.ord.ToType)

local notation "Head" => GroundCondition κ
local notation "Tail" => TypedHigh U
local notation "factorIso" => typedFactor U hκ hc tails normal nonnull i₀

@[instance_reducible] noncomputable def productActualAction : MulAction (GroupGerm U) (Head × Tail) :=
  pullbackAction (K := GroupGerm U) factorIso

noncomputable def actualProduct :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    Presentation (Head × Tail) (GroupGerm U) := by
  letI := productActualAction U hκ hc tails normal nonnull i₀
  exact (actualLifted U hκ hc).reindex factorIso (pullbackAction_equivariant factorIso)

noncomputable def actualProductTransport :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    Transport (actualSource (κ := κ)) (actualProduct U hκ hc tails normal nonnull i₀) := by
  letI := productActualAction U hκ hc tails normal nonnull i₀
  exact (actualForcingTransport U hκ hc nonnull).reindexTarget factorIso (pullbackAction_equivariant factorIso)

/-- Reindexing does not invent a new code for a factored condition:
the literal code is the union of actual head and high-tail bits. -/
theorem actualProduct_enc (p : Head) (t : Tail) :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    (actualProduct U hκ hc tails normal nonnull i₀).enc (p,t) =
      conditionCode p ∪ liftedConditionCode U hκ hc t.1 :=
  typedFactor_code U hκ hc tails normal nonnull i₀ p t

/-- Literal condition code identity at the fixed actual empty tail. -/
theorem actualProduct_factorCode (p : Head) :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    ((actualProductTransport U hκ hc tails normal nonnull i₀).map
      ((actualSource (κ := κ)).condition p)).1 =
      (actualProduct U hκ hc tails normal nonnull i₀).enc (p,typedHighTop U) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  exact (actualForcingTransport U hκ hc nonnull).reindexTarget_factorCode factorIso
    (pullbackAction_equivariant factorIso) (fun q ↦ (q,typedHighTop U))
    (fun q ↦ (typedFactor_ground_top U hκ hc tails normal nonnull i₀ q).trans
      (actual_conditionImage_eq_const U hκ hc nonnull q).symm) p

/-- The exact product-target forcing transfer, with the original
condition passed unchanged at the fixed empty high-tail condition. -/
theorem actual_product_forcing_transfer
    {n : ℕ} (φ : FirstOrder.Formula n) (p : Head) (ρ : Fin n → Name Head)
    (hρ : FirstOrder.EnvIn (actualSource (κ := κ)).Pool ρ) :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    FirstOrder.Forces (actualSource (κ := κ)).Pool φ p ρ ↔
      FirstOrder.Forces (actualProduct U hκ hc tails normal nonnull i₀).Pool φ
        (p,typedHighTop U) ((actualProductTransport U hκ hc tails normal nonnull i₀).nameImage ∘ ρ) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  let T := actualProductTransport U hκ hc tails normal nonnull i₀
  have h := T.conditionImage_eq_head_tail (typedHighTop U)
    (actualProduct_factorCode U hκ hc tails normal nonnull i₀) p
  simpa only [h] using T.forcing_iff φ p ρ hρ

/-- Actual factorized lift data with mapsPool and mapsForcing proved for
the real measured ground and lifted forcing systems. The two generic
filters and their matching product genericity are still inputs. -/
noncomputable def actualProductLiftData (F : Set Head) (H : Set Tail)
    (hr : typedHighTop U ∈ H)
    (hF : GenericOver (FirstOrder.obligations (actualSource (κ := κ)).Pool
      (actualSource (κ := κ)).Pool) F)
    (hFH : letI := productActualAction U hκ hc tails normal nonnull i₀
      GenericOver (FirstOrder.obligations
      (actualProduct U hκ hc tails normal nonnull i₀).Pool
      (actualProduct U hκ hc tails normal nonnull i₀).Pool) (F ×ˢ H)) :
    FirstOrder.LiftData (P := Head) (R := Tail) := by
  letI := productActualAction U hκ hc tails normal nonnull i₀
  exact (actualProductTransport U hκ hc tails normal nonnull i₀).productLiftData (typedHighTop U)
    (actualProduct_factorCode U hκ hc tails normal nonnull i₀) F H hr hF hFH

#print axioms actualProduct_factorCode
#print axioms actual_product_forcing_transfer
#print axioms actualProductLiftData

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
