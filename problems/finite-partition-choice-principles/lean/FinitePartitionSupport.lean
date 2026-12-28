import PartitionNormalFilter

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u v w
variable {α : Type u} {X : Type v} {Y : Type w}

/-- Actual finite block support, without imposing a single finite bound
on all supports or using the stronger countable-partition model. -/
structure FinSupport (α : Type u) where
  Labels : Type u
  lab : α→Labels
  finite : Finite Labels

noncomputable def FinSupport.common (P Q : FinSupport α) : FinSupport α where
  Labels := P.Labels × Q.Labels
  lab := fun x => (P.lab x,Q.lab x)
  finite := by let _ := P.finite; let _ := Q.finite; infer_instance

theorem FinSupport.common_left (P Q : FinSupport α) {g : Perm α} (h : Preserves (P.common Q).lab g) :
    Preserves P.lab g := fun x => congrArg Prod.fst (h x)

theorem FinSupport.common_right (P Q : FinSupport α) {g : Perm α} (h : Preserves (P.common Q).lab g) :
    Preserves Q.lab g := fun x => congrArg Prod.snd (h x)

noncomputable def FinSupport.conjugate (P : FinSupport α) (g : Perm α) : FinSupport α :=
  ⟨P.Labels,P.lab ∘ g.symm,P.finite⟩

theorem FinSupport.conjugate_iff (P : FinSupport α) (a g : Perm α) :
    Preserves (P.conjugate a).lab g ↔ Preserves P.lab (a⁻¹*g*a) := by
  constructor
  · intro h x; simpa [FinSupport.conjugate,Perm.mul_apply] using h (a x)
  · intro h x; simpa [FinSupport.conjugate,Perm.mul_apply] using h (a.symm x)

/-- Bridge to the source's actual unlabelled finite block families. -/
def ActualFinSupport (α : Type u) := {P : ActualPartition α ℵ₀ // P.blocks.Finite}

noncomputable def FinSupport.toActual (P : FinSupport α) : ActualFinSupport α := by
  letI := P.finite
  let P' : Support α (#P.Labels) := ⟨P.Labels,P.lab,le_rfl⟩
  let A := P'.toActual
  have hfin : Finite A.blocks := (Cardinal.mk_lt_aleph0_iff).mp (A.bound.trans_lt (Cardinal.mk_lt_aleph0_iff.mpr P.finite))
  exact ⟨⟨A.blocks,A.bound.trans (Cardinal.mk_lt_aleph0_iff.mpr P.finite).le,A.nonempty,A.unique⟩,Set.finite_coe_iff.mp hfin⟩

noncomputable def ActualFinSupport.toLabelled (P : ActualFinSupport α) : FinSupport α :=
  ⟨P.val.blocks,P.val.toSupport.lab,Set.finite_coe_iff.mpr P.property⟩

theorem FinSupport.fix_iff (P : FinSupport α) (g : Perm α) :
    ActualFix P.toActual.val g ↔ Preserves P.lab g :=
  (Support.fix_iff (⟨P.Labels,P.lab,le_rfl⟩ : Support α (#P.Labels)) g)

theorem ActualFinSupport.fix_iff (P : ActualFinSupport α) (g : Perm α) :
    ActualFix P.val g ↔ Preserves P.toLabelled.lab g := P.val.fix_iff g

variable [MulAction (Perm α) X] [MulAction (Perm α) Y]

def FinSymmetric (x : X) : Prop := ∃ P : FinSupport α, ∀g : Perm α, Preserves P.lab g → g•x=x

def ActualFinSymmetric (x : X) : Prop := ∃ P : ActualFinSupport α, ∀g : Perm α, ActualFix P.val g → g•x=x

theorem finite_symm_iff_actual (x : X) : FinSymmetric (α:=α) x ↔ ActualFinSymmetric (α:=α) x := by
  constructor
  · rintro ⟨P,hP⟩; exact ⟨P.toActual,fun g hg => hP g ((P.fix_iff g).mp hg)⟩
  · rintro ⟨P,hP⟩; exact ⟨P.toLabelled,fun g hg => hP g ((P.fix_iff g).mpr hg)⟩

theorem FinSymmetric.pair {x : X} {y : Y} (hx : FinSymmetric (α:=α) x) (hy : FinSymmetric (α:=α) y) :
    FinSymmetric (α:=α) (x,y) := by
  obtain ⟨P,hP⟩ := hx
  obtain ⟨Q,hQ⟩ := hy
  refine ⟨P.common Q,fun g hg => ?_⟩
  exact Prod.ext (hP g (P.common_left Q hg)) (hQ g (P.common_right Q hg))

noncomputable def trivialFinSupport (α : Type u) : FinSupport α := ⟨PUnit,fun _ => PUnit.unit,inferInstance⟩

theorem invariant_finSymmetric {x : X} (h : ∀ g : Perm α,g•x=x) : FinSymmetric (α:=α) x :=
  ⟨trivialFinSupport α,fun g _ => h g⟩

/-- Every block-preserving permutation factors into two *block-preserving*
involutions, including across arbitrarily many orbit lengths. -/
theorem block_two_involutions (P : FinSupport α) (g : Perm α) (hg : Preserves P.lab g) :
    ∃ a b : Perm α, Preserves P.lab a ∧ Preserves P.lab b ∧ Involutive a ∧ Involutive b ∧ g=a*b := by
  have h (j : P.Labels) := two_involutions (restrictFiber P.lab hg j)
  choose a b ha hb he using h
  refine ⟨assemble P.lab a,assemble P.lab b,assemble_preserves _ _,assemble_preserves _ _,
    assemble_involutive _ _ ha,assemble_involutive _ _ hb,?_⟩
  rw [← assemble_mul,← assemble_restrict P.lab hg]
  congr 1
  funext j
  exact he j

end Banerjee
