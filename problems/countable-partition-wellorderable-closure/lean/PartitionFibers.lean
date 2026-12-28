import PartitionBalanced

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α β : Type u}

abbrev Fiber (p : α→β) (i : β) := {x : α // p x=i}

def Preserves (p : α→β) (g : Perm α) : Prop := ∀ x, p (g x)=p x

theorem preserves_inv {p : α→β} {g : Perm α} (h : Preserves p g) : Preserves p g⁻¹ := by
  intro x
  simpa using (h (g⁻¹ x)).symm

def BlockFix (p : α→β) : Subgroup (Perm α) where
  carrier := {g | Preserves p g}
  mul_mem' ha hb _x := (ha _).trans (hb _)
  one_mem' _ := rfl
  inv_mem' := preserves_inv

noncomputable def restrictFiber (p : α→β) {g : Perm α} (h : Preserves p g) (i : β) : Perm (Fiber p i) where
  toFun x := ⟨g x,(h x).trans x.property⟩
  invFun x := ⟨g⁻¹ x,(preserves_inv h x).trans x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x)
  right_inv x := Subtype.ext (g.apply_symm_apply x)

@[simp] theorem restrictFiber_apply (p : α→β) {g : Perm α} (h : Preserves p g) (i : β) (x : Fiber p i) :
    (restrictFiber p h i x).val=g x := rfl

/-- Assemble a permutation on every block simultaneously; no finite
number of blocks is required. -/
noncomputable def assemble (p : α→β) (g : ∀ i, Perm (Fiber p i)) : Perm α :=
  (Equiv.sigmaFiberEquiv p).symm.trans ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv p))

theorem assemble_apply (p : α→β) (g : ∀ i, Perm (Fiber p i)) (x : α) :
    assemble p g x = (g (p x) ⟨x,rfl⟩).val := rfl

theorem assemble_preserves (p : α→β) (g : ∀ i, Perm (Fiber p i)) : Preserves p (assemble p g) := by
  intro x
  rw [assemble_apply]
  exact (g (p x) ⟨x,rfl⟩).property

theorem assemble_on_fiber (p : α→β) (g : ∀ i, Perm (Fiber p i)) (i : β) (x : Fiber p i) :
    assemble p g x.val=(g i x).val := by
  obtain ⟨a,ha⟩ := x
  subst i
  rfl

theorem restrict_assemble (p : α→β) (g : ∀ i, Perm (Fiber p i)) (i : β) :
    restrictFiber p (assemble_preserves p g) i = g i := by
  ext x
  rw [restrictFiber_apply,assemble_on_fiber]

theorem assemble_restrict (p : α→β) {g : Perm α} (hg : Preserves p g) :
    assemble p (restrictFiber p hg)=g := by ext x; rfl

theorem assemble_mul (p : α→β) (g h : ∀i, Perm (Fiber p i)) :
    assemble p (g*h)=assemble p g * assemble p h := by
  ext x
  change (g (p x) (h (p x) ⟨x,rfl⟩)).val=assemble p g (assemble p h x)
  rw [assemble_apply p h,assemble_on_fiber p g]

theorem assemble_one (p : α→β) : assemble p 1=1 := by ext x; rfl

theorem assemble_inv (p : α→β) (g : ∀i, Perm (Fiber p i)) :
    assemble p g⁻¹=(assemble p g)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← assemble_mul,inv_mul_cancel,assemble_one]

theorem assemble_involutive (p : α→β) (g : ∀i, Perm (Fiber p i)) (hg : ∀i, Involutive (g i)) :
    Involutive (assemble p g) := by
  intro x
  rw [assemble_apply p g x,assemble_on_fiber p g]
  exact congrArg Subtype.val (hg (p x) ⟨x,rfl⟩)

def SmallPart (p : α→β) (θ : Cardinal.{u}) : Set α := {x | #(Fiber p (p x))≤θ}

/-- At most θ many blocks each of size at most θ together have size at
most θ, even for singular θ. -/
theorem smallPart_card (p : α→β) (θ : Cardinal.{u}) (hb : #β≤θ) (hinf : ℵ₀≤θ) : #(SmallPart p θ)≤θ := by
  let S (i : β) := {x : Fiber p i // #(Fiber p i)≤θ}
  let f : SmallPart p θ → Σ i : β, S i := fun x => ⟨p x, ⟨⟨x,rfl⟩,x.property⟩⟩
  have hf : Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : Σ i : β, S i => z.2.val.val) he)
  have hS (i : β) : #(S i)≤θ := by
    by_cases h : #(Fiber p i)≤θ
    · exact (mk_subtype_le _).trans h
    · have : IsEmpty (S i) := ⟨fun x => h x.property⟩
      rw [mk_eq_zero]
      exact zero_le
  calc
    #(SmallPart p θ) ≤ #(Σ i : β, S i) := mk_le_of_injective hf
    _ = Cardinal.sum (fun i : β => #(S i)) := mk_sigma _
    _ ≤ #β * (⨆ i, #(S i)) := sum_le_mk_mul_iSup _
    _ ≤ θ*θ := mul_le_mul' hb (ciSup_le' hS)
    _ = θ := mul_eq_self hinf

theorem largePart_card (p : α→β) (θ : Cardinal.{u}) (hb : #β≤θ) (hinf : ℵ₀≤θ) (hα : θ<#α) :
    #((SmallPart p θ)ᶜ : Set α)=#α := by
  apply le_antisymm (mk_subtype_le _)
  by_contra! h
  have hl := Cardinal.add_lt_of_lt (hinf.trans hα.le) ((smallPart_card p θ hb hinf).trans_lt hα) h
  rw [Cardinal.mk_sum_compl] at hl
  exact lt_irrefl _ hl

end Venkataramani
