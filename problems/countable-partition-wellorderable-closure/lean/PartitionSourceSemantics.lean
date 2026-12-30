import PartitionWellOrder

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- Partition as a collection of nonempty blocks, in the exact source sense. -/
structure ActualPartition (α : Type u) (θ : Cardinal.{u}) where
  blocks : Set (Set α)
  bound : #blocks≤θ
  nonempty : ∀ B∈blocks, B.Nonempty
  unique : ∀ x : α, ∃! B : Set α, B∈blocks ∧ x∈B

variable {θ : Cardinal.{u}}

def ActualFix (P : ActualPartition α θ) (g : Perm α) : Prop :=
  ∀ B∈P.blocks, g '' B=B

noncomputable def ActualPartition.toSupport (P : ActualPartition α θ) : Support α θ where
  Labels := P.blocks
  lab := fun x => ⟨(P.unique x).exists.choose,(P.unique x).exists.choose_spec.1⟩
  bound := P.bound

theorem ActualPartition.lab_mem (P : ActualPartition α θ) (x : α) : x∈(P.toSupport.lab x).val :=
  (P.unique x).exists.choose_spec.2

theorem ActualPartition.lab_eq (P : ActualPartition α θ) {B : Set α} (hB : B∈P.blocks) {x : α} (hx : x∈B) :
    (P.toSupport.lab x).val=B := (P.unique x).unique ⟨(P.toSupport.lab x).property,P.lab_mem x⟩ ⟨hB,hx⟩

theorem ActualPartition.fix_iff (P : ActualPartition α θ) (g : Perm α) :
    ActualFix P g ↔ Preserves P.toSupport.lab g := by
  constructor
  · intro hg x
    have hx := P.lab_mem x
    have hm : g x∈(P.toSupport.lab x).val := by
      rw [← hg _ (P.toSupport.lab x).property]
      exact ⟨x,hx,rfl⟩
    exact Subtype.ext (P.lab_eq (P.toSupport.lab x).property hm)
  · intro hg B hB
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [← P.lab_eq hB hy,← hg y]
      exact P.lab_mem (g y)
    · intro hx
      refine ⟨g.symm x,?_,g.apply_symm_apply x⟩
      rw [← P.lab_eq hB hx,← preserves_inv hg x]
      exact P.lab_mem (g.symm x)

noncomputable def Support.toActual (P : Support α θ) : ActualPartition α θ where
  blocks := {B | ∃ i : P.Labels, B = {x | P.lab x=i} ∧ B.Nonempty}
  bound := by
    let B : Set (Set α) := {B | ∃ i : P.Labels, B = {x | P.lab x=i} ∧ B.Nonempty}
    change #B≤θ
    let f : B→P.Labels := fun C => C.property.choose
    have hf : Injective f := by
      intro C D h
      apply Subtype.ext
      have hc := C.property.choose_spec.1
      have hd := D.property.choose_spec.1
      change C.property.choose=D.property.choose at h
      rw [hc,hd,h]
    exact (mk_le_of_injective hf).trans P.bound
  nonempty := fun _ hB => hB.choose_spec.2
  unique := by
    intro x
    let B : Set α := {y | P.lab y=P.lab x}
    refine ⟨B,⟨⟨P.lab x,rfl,⟨x,rfl⟩⟩,rfl⟩,?_⟩
    rintro C ⟨⟨i,hi,_⟩,hx⟩
    rw [hi] at hx ⊢
    change P.lab x=i at hx
    subst i
    rfl

theorem Support.fix_iff (P : Support α θ) (g : Perm α) :
    ActualFix P.toActual g ↔ Preserves P.lab g := by
  constructor
  · intro h x
    let B : Set α := {y | P.lab y=P.lab x}
    have hB : B∈P.toActual.blocks := ⟨P.lab x,rfl,⟨x,rfl⟩⟩
    have hm : g x∈ B := by rw [← h B hB]; exact ⟨x,rfl,rfl⟩
    exact hm
  · intro hg B hB
    obtain ⟨i,rfl,_⟩ := hB
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hg y).trans hy
    · intro hx
      refine ⟨g.symm x,?_,g.apply_symm_apply x⟩
      exact (preserves_inv hg x).trans hx

/-- Literal source support semantics: a well-order relation on a set is a
model object if both the set and the relation have a partition support.
Elements of the sets in the permutation model are already hereditary
symmetric; this predicate tests precisely the remaining support condition. -/
def FMWellOrderable (θ : Cardinal.{u}) (S : Set X) : Prop :=
  ∃ P : ActualPartition α θ, ∃ R : Set (X×X), R⊆S×ˢS ∧
    IsWellOrder S (fun x y => (x.val,y.val)∈R) ∧
    ∀ g : Perm α, ActualFix P g → g • S=S ∧ g • R=R

theorem fmWO_iff_labelled (θ : Cardinal.{u}) (S : Set X) :
    FMWellOrderable (α:=α) θ S ↔ SupportedWO (α:=α) θ S := by
  constructor
  · rintro ⟨P,R,hRS,hR,hg⟩
    exact ⟨P.toSupport,R,hRS,hR,fun g h => hg g ((P.fix_iff g).mpr h)⟩
  · rintro ⟨P,R,hRS,hR,hg⟩
    exact ⟨P.toActual,R,hRS,hR,fun g h => hg g ((P.fix_iff g).mp h)⟩

/-- For the source's original unlabelled countable partitions, the
well-orderable union conclusion holds with no bound on the atom cardinal. -/
theorem question10_2_actual_partitions (W : Set (Set X)) (hW : FMWellOrderable (α:=α) ℵ₀ W)
    (hEach : ∀ S∈W, FMWellOrderable (α:=α) ℵ₀ S) : FMWellOrderable (α:=α) ℵ₀ (⋃₀ W) :=
  (fmWO_iff_labelled _ _).mpr (question10_2 W ((fmWO_iff_labelled _ _).mp hW)
    (fun S hS => (fmWO_iff_labelled _ _).mp (hEach S hS)))

end Venkataramani

#print axioms Venkataramani.question10_2_actual_partitions
