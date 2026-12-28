import PartitionSourceSemantics
import Mathlib.SetTheory.Ordinal.Basic

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- The graph of an actual ambient bijection from an ordinal onto S.
Ordinal indices are pure and are never moved by atom permutations. -/
def EnumGraph {ν : Ordinal.{v}} {S : Set X} (e : ν.ToType ≃ S) : Set (ν.ToType × X) :=
  Set.range (fun i => (i,(e i).val))

def EnumGraphSupport {θ : Cardinal.{u}} (P : ActualPartition α θ) {ν : Ordinal.{v}}
    {S : Set X} (e : ν.ToType ≃ S) : Prop :=
  ∀ g : Perm α, ActualFix P g → (fun p : ν.ToType × X => (p.1,g•p.2)) '' EnumGraph e = EnumGraph e

/-- Literal ordinal-to-set enumeration supported in the countable
partition model, using the actual graph and the source block stabilizers. -/
def FMOrdinalWO (θ : Cardinal.{u}) (S : Set X) : Prop :=
  ∃ (P : ActualPartition α θ) (ν : Ordinal.{v}) (e : ν.ToType ≃ S), EnumGraphSupport P e

theorem enumGraphSupport_iff {θ : Cardinal.{u}} (P : ActualPartition α θ) {ν : Ordinal.{v}}
    {S : Set X} (e : ν.ToType ≃ S) : EnumGraphSupport P e ↔
      ∀ g : Perm α, ActualFix P g → ∀ i, g • (e i).val=(e i).val := by
  constructor
  · intro h g hg i
    have hmem : (i,g•(e i).val)∈ (fun p : ν.ToType×X => (p.1,g•p.2)) '' EnumGraph e :=
      ⟨(i,(e i).val),⟨i,rfl⟩,rfl⟩
    rw [h g hg] at hmem
    obtain ⟨j,hj⟩ := hmem
    have he : j=i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  · intro h g hg
    ext p
    constructor
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩
      exact ⟨i,congrArg (Prod.mk i) (h g hg i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(i,(e i).val),⟨i,rfl⟩,congrArg (Prod.mk i) (h g hg i)⟩

theorem ordinalWO_iff_pointwise (θ : Cardinal.{u}) (S : Set X) :
    FMOrdinalWO (α:=α) θ S ↔ PointwiseSupported (α:=α) θ S := by
  constructor
  · rintro ⟨P,ν,e,he⟩
    refine ⟨P.toSupport,?_⟩
    intro g hg x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have h := (enumGraphSupport_iff P e).mp he g ((P.fix_iff g).mpr hg) i
    rwa [hi] at h
  · rintro ⟨P,hP⟩
    let ν := Cardinal.ord #S
    have he : #ν.ToType = #S := by rw [Cardinal.mk_toType,Cardinal.card_ord]
    let e := (Cardinal.eq.mp he).some
    refine ⟨P.toActual,ν,e,(enumGraphSupport_iff _ _).mpr ?_⟩
    intro g hg i
    exact hP g ((P.fix_iff g).mp hg) _ (e i).property

/-- The explicit supported well-order relations and supported ordinal
bijections give the same notion on every actual set. -/
theorem fmOrdinalWO_iff_fmWO (θ : Cardinal.{u}) (S : Set X) :
    FMOrdinalWO (α:=α) θ S ↔ FMWellOrderable (α:=α) θ S :=
  (ordinalWO_iff_pointwise θ S).trans (((fmWO_iff_labelled θ S).trans (supportedWO_iff_pointwise θ S)).symm)

/-- Source Question 10.2 in its well-orderability-as-ordinal-enumeration
form. All indexing ordinals are actual ambient ordinals and pure.
It does not assert the stronger choice principle for arbitrary families
of nonempty sets or a pure-ZF forcing transfer. -/
theorem question10_2_ordinal (W : Set (Set X)) (hW : FMOrdinalWO (α:=α) ℵ₀ W)
    (hEach : ∀ S∈W, FMOrdinalWO (α:=α) ℵ₀ S) : FMOrdinalWO (α:=α) ℵ₀ (⋃₀ W) :=
  (fmOrdinalWO_iff_fmWO _ _).mpr (question10_2_actual_partitions W ((fmOrdinalWO_iff_fmWO _ _).mp hW)
    (fun S hS => (fmOrdinalWO_iff_fmWO _ _).mp (hEach S hS)))

end Venkataramani

#print axioms Venkataramani.question10_2_ordinal
