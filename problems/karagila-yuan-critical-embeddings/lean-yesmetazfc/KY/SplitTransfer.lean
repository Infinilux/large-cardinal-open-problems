import KY.DenseTransfer
import KY.Traces

/-! Applying the transfer with one fixed high filter. The product
generic is constructed here. The residual hypotheses concern the
interpretation of the lift and the action on the actual quotient. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel LargeCardinal Guarded
universe u v w

/-- A source ZF proof, an inclusion and the geometric data for a
specific map. This does not ask for target ZF or elementarity. -/
def Interprets {A : Structure.{u}} {B : Structure.{v}} (f : A.Domain → B.Domain) : Prop :=
  ∃ (z : A.Models ZF) (i : B.Domain → A.Domain) (inj : Function.Injective i)
      (full : ∀ a y, A.mem y (i a) ↔ ∃ x, B.mem x a ∧ i x = y),
    ∀ (w : B.Models ZF) (el : Pe_d (M := A) (N := B) f),
      Nonempty (Realization z w ⟨f,el,i,inj,full⟩)

variable {M : Structure.{u}} (C : M.Models ZFC) {κ U : M.Domain}
  (m : Nm_measure_d κ U) {P : Order M} {T : Type w} {R : PO_pre T}
local_alias "N" => ultrapowerGround C m
local_alias "D" => nu_models_zfc_l C (Nm_measure_d.ultra m)
local_alias "j" => diag C m
local_alias "el" => diagElementary C m
local_alias "Q" => imageOrder C D j el P

variable (s : Split P Q R) {top : T}
  (greatest : ∀ t, R.le t top)
  (embed : ∀ p, (s.join p top).val = j p.val)
  (e : Nat → M.Domain) (he : Function.Surjective e)
  (J : PO_filter R) (ok : s.MeetsSections J)
  {K : Guard} (A : Pool K P) (p : P.Pos)

include greatest embed he ok in
theorem splitForcingIff (σ : Sentence) :
    forcesSentence K P σ p.val ↔
      ∀ F : PO_filter P.pre, F.mem p → GoodHead C m s J F →
        (model A (P.raw F)).SatisfiesSentence σ := by
  constructor
  · intro h F hp g
    exact (truth A (ZFC.models_zf_l C) g.1 σ).2.mp ⟨_,⟨p,hp,rfl⟩,h⟩
  intro valid
  apply forceOfDense A (ZFC.models_zf_l C) p [σ] _ σ (by simp)
  intro q qp
  obtain ⟨F,hq,g⟩ := liftAfterTail C m s greatest embed e he J ok q
  refine ⟨_,g.1,⟨q,hq,rfl⟩,ext A (ZFC.models_zf_l C) g.1,fun t ht => ?_⟩
  obtain rfl := List.mem_singleton.mp ht
  exact valid F (F.upward hq qp) g

/-- Interpreting the actual lifted map yields the construction
sentence in the same source model in which ZF is verified. -/
theorem constructionOfHead (F : PO_filter P.pre) (g : GoodHead C m s J F)
    (real : Interprets (A := model A (P.raw F))
      (B := model (imagePool C D j el A) ((Q).raw (s.product F J)))
      (lift C D j el A (s.accepts greatest embed F J))) :
    (model A (P.raw F)).Models (Plus constructionSentence) := by
  obtain ⟨z,i,inj,full,data⟩ := real
  obtain ⟨_,h,_,all⟩ := g
  have w := elementaryZF (all K A) z (ext _ (ZFC.models_zf_l D) h)
  let L : RealLift z w := ⟨_,all K A,i,inj,full⟩
  obtain ⟨d⟩ := data w (all K A)
  exact constructionIff.mpr ⟨z,
    L.construct d.crit d.hw d.wk d.rank d.pow d.sub d.cof d.s d.r d.c d.ground⟩

include he ok in
theorem splitTransfer
    (real : ∀ F : PO_filter P.pre, F.mem p → GoodHead C m s J F →
      Interprets (A := model A (P.raw F))
        (B := model (imagePool C D j el A) ((Q).raw (s.product F J)))
        (lift C D j el A (s.accepts greatest embed F J))) :
    Consistent Target := by
  obtain ⟨F,hp,g⟩ := liftAfterTail C m s greatest embed e he J ok p
  have h := constructionOfHead C m s greatest embed J A F g (real F hp g)
  exact constructionTransfer (FirstOrderSemantics.consistent_l h)
end KY
