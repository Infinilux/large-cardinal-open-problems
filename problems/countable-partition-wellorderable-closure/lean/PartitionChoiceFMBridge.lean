import PartitionChoiceThreshold

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- Unlabelled partition support for an object, as in the original paper. -/
def ActualSymmetric (θ : Cardinal.{u}) (x : X) : Prop :=
  ∃ P : ActualPartition α θ, ∀ g : Perm α, ActualFix P g → g • x=x

theorem actualSymmetric_iff (θ : Cardinal.{u}) (x : X) :
    ActualSymmetric (α:=α) θ x ↔ SymmetricObject (α:=α) θ x := by
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨P.toSupport,fun g hg => hP g ((P.fix_iff g).mpr hg)⟩
  · rintro ⟨P,hP⟩
    exact ⟨P.toActual,fun g hg => hP g ((P.fix_iff g).mp hg)⟩

def FMChoice (θ : Cardinal.{u}) (W : Set (Set X)) : Prop :=
  ∃ c : W→X, (∀ S,c S∈S.val) ∧ ActualSymmetric (α:=α) θ (ChoiceGraph W c)

theorem fmChoice_iff (θ : Cardinal.{u}) (W : Set (Set X)) :
    FMChoice (α:=α) θ W ↔ SupportedChoice (α:=α) θ W := by
  constructor
  · rintro ⟨c,hc,hG⟩; exact ⟨c,hc,(actualSymmetric_iff _ _).mp hG⟩
  · rintro ⟨c,hc,hG⟩; exact ⟨c,hc,(actualSymmetric_iff _ _).mpr hG⟩

/-- AC_WO in the original block-family/ordinal-enumeration support
semantics. On hereditarily symmetric objects this is the paper's
permutation-model AC_WO assertion. -/
def FMACWO (α : Type u) (θ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) [MulAction (Perm α) X] (W : Set (Set X)), FMOrdinalWO (α:=α) θ W →
    (∀ S∈W, S.Nonempty ∧ ∀x∈S, ActualSymmetric (α:=α) θ x) → FMChoice (α:=α) θ W

theorem fmACWO_iff (α : Type u) (θ : Cardinal.{u}) : FMACWO α θ ↔ PartitionACWO α θ := by
  constructor
  · intro h X _ W hW hEach
    exact (fmChoice_iff θ W).mp (h X W hW (fun S hS => ⟨(hEach S hS).1,fun x hx =>
      (actualSymmetric_iff _ _).mpr ((hEach S hS).2 x hx)⟩))
  · intro h X _ W hW hEach
    exact (fmChoice_iff θ W).mpr (h X W hW (fun S hS => ⟨(hEach S hS).1,fun x hx =>
      (actualSymmetric_iff _ _).mp ((hEach S hS).2 x hx)⟩))

/-- Every ordered pair belonging to an obtained choice graph is
symmetric. In the source model the pair's entries are hereditary
symmetric objects, so ordinary hereditary-symmetry closure applies. -/
theorem choice_graph_members (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (W : Set (Set X))
    (hW : FMOrdinalWO (α:=α) θ W) (hEach : ∀ S∈W, ∀ x∈S, ActualSymmetric (α:=α) θ x)
    (hC : FMChoice (α:=α) θ W) :
    ∃ c : W→X, (∀ S,c S∈S.val) ∧ ActualSymmetric (α:=α) θ (ChoiceGraph W c) ∧
      ∀ p∈ChoiceGraph W c, ActualSymmetric (α:=α) θ p := by
  obtain ⟨P,hP⟩ := (ordinalWO_iff_pointwise θ W).mp hW
  obtain ⟨c,hc,hG⟩ := hC
  refine ⟨c,hc,hG,?_⟩
  rintro p ⟨S,rfl⟩
  apply (actualSymmetric_iff _ _).mpr
  exact symmetric_pair hθ ⟨P,fun g hg => hP g hg S S.property⟩
    ((actualSymmetric_iff _ _).mp (hEach S S.property (c S) (hc S)))

/-- Precise first clause of Q10.3 using actual nonempty block families,
actual supported ordinal enumerations and actual choice-function graphs. -/
theorem question10_3_first_actual (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hα : θ<#α) :
    FMACWO α θ ↔ #α<ℵ_ (Order.succ θ).ord :=
  (fmACWO_iff α θ).trans (question10_3_first θ hθ hα)

end Venkataramani

#print axioms Venkataramani.question10_3_first_actual
