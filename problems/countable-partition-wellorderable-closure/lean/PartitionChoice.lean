import PartitionNormalFilter

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- Actual graph of a choice function, with the family member as first
coordinate and a selected element as second. -/
def ChoiceGraph (W : Set (Set X)) (c : W→X) : Set ((Set X)×X) :=
  Set.range (fun S => (S.val,c S))

def SupportedChoice (θ : Cardinal.{u}) (W : Set (Set X)) : Prop :=
  ∃ c : W→X, (∀ S, c S∈S.val) ∧ SymmetricObject (α:=α) θ (ChoiceGraph W c)

/-- The AC_WO assertion in support semantics on arbitrary object sets.
Membership in the FM universe supplies the hereditary symmetry of the
objects, so in particular their symmetry; the choice graph must have an
actual partition support. -/
def PartitionACWO (α : Type u) (θ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u) [MulAction (Perm α) X] (W : Set (Set X)), FMOrdinalWO (α:=α) θ W →
    (∀ S∈W, S.Nonempty ∧ ∀x∈S, SymmetricObject (α:=α) θ x) → SupportedChoice (α:=α) θ W

/-- A supported choice graph on a pointwise fixed family fixes each of
its selected values, because the function graph is single-valued. -/
theorem chosen_fixed {θ : Cardinal.{u}} {W : Set (Set X)} {c : W→X}
    (P : Support α θ) (hP : ∀ g : Perm α, Preserves P.lab g → g • ChoiceGraph W c=ChoiceGraph W c)
    {S : W} {g : Perm α} (hg : Preserves P.lab g) (hS : g•S.val=S.val) : g•c S=c S := by
  have hmem0 : (S.val,c S)∈ ChoiceGraph W c := ⟨S,rfl⟩
  have hmem : (g•S.val,g•c S) ∈ g • ChoiceGraph W c := Set.smul_mem_smul_set hmem0
  rw [hP g hg,hS] at hmem
  obtain ⟨T,hT⟩ := hmem
  have h : T=S := Subtype.ext (congrArg Prod.fst hT)
  subst T
  exact (congrArg Prod.snd hT).symm

end Venkataramani
