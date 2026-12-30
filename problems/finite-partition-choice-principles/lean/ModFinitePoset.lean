import FinitePartitionSupport
import Mathlib.Algebra.Group.Action.End

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

def AlmostSubset (S T : Set α) : Prop := (S\T).Finite

theorem almost_refl (S : Set α) : AlmostSubset S S := by simp [AlmostSubset]

theorem almost_trans {S T U : Set α} (h : AlmostSubset S T) (k : AlmostSubset T U) : AlmostSubset S U := by
  apply (h.union k).subset
  intro x hx
  by_cases ht : x∈T
  · exact Or.inr ⟨ht,hx.2⟩
  · exact Or.inl ⟨hx.1,ht⟩

def ModSetoid (α : Type u) : Setoid (Set α) where
  r S T := AlmostSubset S T ∧ AlmostSubset T S
  iseqv := ⟨fun _S => ⟨almost_refl _,almost_refl _⟩, fun h => h.symm,
    fun h k => ⟨almost_trans h.1 k.1,almost_trans k.2 h.2⟩⟩

def ModFin (α : Type u) := Quotient (ModSetoid α)

def cls (S : Set α) : ModFin α := Quotient.mk (ModSetoid α) S

theorem cls_eq (S T : Set α) : cls S=cls T ↔ AlmostSubset S T ∧ AlmostSubset T S := Quotient.eq

noncomputable instance : LE (ModFin α) where
  le a b := Quotient.liftOn₂ a b AlmostSubset (fun _ _ _ _ hs ht => propext ⟨
    fun h => almost_trans hs.2 (almost_trans h ht.1),
    fun h => almost_trans hs.1 (almost_trans h ht.2)⟩)

theorem cls_le (S T : Set α) : cls S≤cls T ↔ AlmostSubset S T := Iff.rfl

noncomputable instance : PartialOrder (ModFin α) where
  le_refl := by rintro ⟨S⟩; exact almost_refl S
  le_trans := by rintro ⟨S⟩ ⟨T⟩ ⟨U⟩ h k; exact almost_trans h k
  le_antisymm := by rintro ⟨S⟩ ⟨T⟩ h k; exact Quotient.sound ⟨h,k⟩

theorem almost_image_iff (g : Perm α) (S T : Set α) : AlmostSubset (g '' S) (g '' T) ↔ AlmostSubset S T := by
  unfold AlmostSubset
  rw [← Set.image_sdiff g.injective]
  exact Set.finite_image_iff g.injective.injOn

noncomputable def modSmul (g : Perm α) : ModFin α→ModFin α :=
  Quotient.map (g '' ·) fun S T h => ⟨(almost_image_iff g S T).mpr h.1,(almost_image_iff g T S).mpr h.2⟩

theorem modSmul_cls (g : Perm α) (S : Set α) : modSmul g (cls S)=cls (g '' S) := rfl

noncomputable instance : MulAction (Perm α) (ModFin α) where
  smul := modSmul
  one_smul := by
    rintro ⟨S⟩
    change cls ((1:Perm α) '' S)=cls S
    simp
  mul_smul := by
    intro g h
    rintro ⟨S⟩
    change cls ((g*h) '' S)=cls (g '' (h '' S))
    rw [Set.image_image]
    rfl

theorem smul_cls (g : Perm α) (S : Set α) : g • cls S=cls (g '' S) := rfl

theorem smul_le_iff (g : Perm α) (a b : ModFin α) : g•a≤g•b ↔ a≤b := by
  obtain ⟨S,rfl⟩ := Quotient.exists_rep a
  obtain ⟨T,rfl⟩ := Quotient.exists_rep b
  change AlmostSubset (g '' S) (g '' T) ↔ AlmostSubset S T
  exact almost_image_iff g S T

/-- Every actual subset of atoms is symmetric in the finite-partition
model by its two-block partition. -/
theorem atom_subset_symmetric (A : Set α) : FinSymmetric (α:=α) A := by
  classical
  let P : FinSupport α := ⟨ULift.{u} Bool,fun x => ULift.up (decide (x∈A)),inferInstance⟩
  refine ⟨P,?_⟩
  intro g hg
  change g '' A=A
  have hinv (x : α) : g x∈A ↔ x∈A := by
    have h := congrArg ULift.down (hg x)
    change decide (g x∈A)=decide (x∈A) at h
    exact decide_eq_decide.mp h
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (hinv y).mpr hy
  · intro hx
    refine ⟨g.symm x,(hinv (g.symm x)).mp ?_,g.apply_symm_apply x⟩
    simpa using hx

theorem cls_finSymmetric (S : Set α) : FinSymmetric (α:=α) (cls S) := by
  obtain ⟨P,hP⟩ := atom_subset_symmetric S
  exact ⟨P,fun g hg => congrArg cls (hP g hg)⟩

/-- The actual quotient is infinite: distinct disjoint infinite fibres
of an ambient countable partition produce distinct quotient classes. -/
theorem modFin_infinite [Countable α] [Infinite α] : Infinite (ModFin α) := by
  let e : α ≃ ULift.{u} (ℕ×ℕ) := (Cardinal.eq.mp (by rw [Cardinal.mk_eq_aleph0 α,Cardinal.mk_uLift,Cardinal.mk_eq_aleph0]; simp)).some
  let A : ℕ→Set α := fun n => {x | (e x).down.1=n}
  have hInf (n : ℕ) : (A n).Infinite := by
    let f : ℕ→ A n := fun i => ⟨e.symm (ULift.up (n,i)),by simp [A]⟩
    have hf : Injective f := by
      intro i j h
      exact congrArg (fun x : ULift.{u} (ℕ×ℕ) => x.down.2) (e.symm.injective (congrArg Subtype.val h))
    exact Set.infinite_coe_iff.mp (Infinite.of_injective f hf)
  have hf : Injective (fun n => cls (A n)) := by
    intro n m h
    by_contra hnm
    have hh := (cls_eq _ _).mp h
    have he : A n \ A m = A n := by
      ext x
      simp only [mem_sdiff,A,mem_ofPred_eq]
      exact ⟨fun h => h.1,fun h => ⟨h,fun h' => hnm (h.symm.trans h')⟩⟩
    exact (hInf n) (he ▸ hh.1)
  exact Infinite.of_injective _ hf

end Banerjee
