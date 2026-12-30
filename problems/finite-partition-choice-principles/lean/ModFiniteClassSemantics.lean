import FinitePartitionCACRT

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

/-- The extensional equivalence class of actual subsets of atoms, as
opposed to a choice of representatives. -/
def classSet (q : ModFin α) : Set (Set α) := {S | cls S=q}

theorem cls_classSet (S : Set α) : classSet (cls S)={T | AlmostSubset T S ∧ AlmostSubset S T} := by
  ext T
  exact cls_eq T S

theorem classSet_injective : Injective (classSet (α:=α)) := by
  intro q r h
  obtain ⟨S,rfl⟩ := Quotient.exists_rep q
  have hS : S∈classSet (cls S) := rfl
  change classSet (cls S)=classSet r at h
  rw [h] at hS
  exact hS

theorem cls_smul (g : Perm α) (S : Set α) : cls (g•S)=g • cls S := rfl

theorem classSet_smul (g : Perm α) (q : ModFin α) : g • classSet q=classSet (g•q) := by
  ext S
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩ := Set.mem_smul_set.mp h
    change cls (g•T)=g•q
    rw [cls_smul,show cls T=q from hT]
  · intro h
    refine Set.mem_smul_set.mpr ⟨g⁻¹•S,?_,smul_inv_smul g S⟩
    change cls (g⁻¹•S)=q
    rw [cls_smul,show cls S=g•q from h,inv_smul_smul]

theorem classSet_symm (q : ModFin α) : ActualFinSymmetric (α:=α) (classSet q) := by
  obtain ⟨S,rfl⟩ := Quotient.exists_rep q
  obtain ⟨P,hP⟩ := cls_finSymmetric S
  exact ⟨P.toActual,fun g hg => (classSet_smul g _).trans (congrArg classSet (hP g ((P.fix_iff g).mp hg)))⟩

theorem classSet_members (q : ModFin α) : ∀ S∈classSet q, ActualFinSymmetric (α:=α) S := by
  intro S _
  exact (finite_symm_iff_actual _).mp (atom_subset_symmetric S)

/-- This is an equivariant bijection with the actual family of equivalence
classes of atom subsets in the paper. -/
noncomputable def classSetEquiv : ModFin α≃Set.range (classSet (α:=α)) := Equiv.ofInjective classSet classSet_injective

def ActualModFin (α : Type u) : Set (Set (Set α)) := Set.range classSet

theorem actualModFin_invariant (g : Perm α) : g • ActualModFin α=ActualModFin α := by
  ext Q
  constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨g•q,(classSet_smul g q).symm⟩
  · rintro ⟨q,rfl⟩
    refine Set.mem_smul_set.mpr ⟨classSet (g⁻¹•q),⟨_,rfl⟩,?_⟩
    rw [classSet_smul,smul_inv_smul]

def ActualLe (A B : Set (Set α)) : Prop :=
  ∃ a b : ModFin α, classSet a=A ∧ classSet b=B ∧ a≤b

theorem actualLe_of_classSet (a b : ModFin α) : ActualLe (classSet a) (classSet b) ↔ a≤b := by
  constructor
  · rintro ⟨q,r,hq,hr,h⟩
    have hq' := classSet_injective hq
    have hr' := classSet_injective hr
    rwa [hq',hr'] at h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

theorem actualLe_image (g : Perm α) {A B : Set (Set α)} (hA : A∈ActualModFin α) (hB : B∈ActualModFin α) :
    ActualLe (g•A) (g•B) ↔ ActualLe A B := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  rw [classSet_smul,classSet_smul,actualLe_of_classSet,actualLe_of_classSet,smul_le_iff]

/-- Any infinite subfamily of actual classes with finite partition
support pulls back to an infinite supported subset of the Lean quotient. -/
theorem actual_family_pullback {Y : Set (Set (Set α))} (hsub : Y⊆ActualModFin α)
    (hY : Y.Infinite) (hSym : ActualFinSymmetric (α:=α) Y) :
    (classSet ⁻¹' Y).Infinite ∧ FinSymmetric (α:=α) (classSet ⁻¹' Y) := by
  refine ⟨?_,?_⟩
  · intro h
    exact hY ((Set.image_preimage_eq_of_subset hsub : classSet '' (classSet ⁻¹' Y)=Y) ▸ h.image classSet)
  · obtain ⟨P,hP⟩ := hSym
    refine ⟨P.toLabelled,?_⟩
    intro g hg
    have hga : ActualFix P.val g := (P.fix_iff g).mpr hg
    have hgi : ActualFix P.val g⁻¹ := (P.fix_iff g⁻¹).mpr (preserves_inv hg)
    ext q
    constructor
    · rintro ⟨r,hr,rfl⟩
      change classSet (g•r)∈Y
      rw [←classSet_smul,←hP g hga]
      exact Set.smul_mem_smul_set hr
    · intro hq
      refine Set.mem_smul_set.mpr ⟨g⁻¹•q,?_,smul_inv_smul g q⟩
      change classSet (g⁻¹•q)∈Y
      rw [←classSet_smul,←hP g⁻¹ hgi]
      exact Set.smul_mem_smul_set hq

theorem actual_class_mixed [Countable α] (Y : Set (Set (Set α)))
    (hsub : Y⊆ActualModFin α) (hY : Y.Infinite) (hSym : ActualFinSymmetric (α:=α) Y) :
    (∃ A∈Y, ∃ B∈Y, ActualLe A B ∧ ¬ ActualLe B A) ∧
    (∃ A∈Y, ∃ B∈Y, ¬ActualLe A B ∧ ¬ActualLe B A) := by
  obtain ⟨hI,hS⟩ := actual_family_pullback hsub hY hSym
  obtain ⟨⟨a,ha,b,hb,hab,hba⟩,⟨c,hc,d,hd,hcd,hdc⟩⟩ := mixed_pairs _ hI hS
  exact ⟨⟨classSet a,ha,classSet b,hb,(actualLe_of_classSet _ _).mpr hab,fun h => hba ((actualLe_of_classSet _ _).mp h)⟩,
    ⟨classSet c,hc,classSet d,hd,fun h => hcd ((actualLe_of_classSet _ _).mp h),fun h => hdc ((actualLe_of_classSet _ _).mp h)⟩⟩

/-- Literal extensional classes, with membership and support closure,
contain no infinite supported chain or antichain. -/
theorem question7_1_CAC_actual [Countable α] [Infinite α] :
    (ActualModFin α).Infinite ∧ ActualFinSymmetric (α:=α) (ActualModFin α) ∧
    (∀ Q∈ActualModFin α,ActualFinSymmetric (α:=α) Q) ∧
    ∀ Y⊆ActualModFin α, Y.Infinite → ActualFinSymmetric (α:=α) Y →
      ¬ IsChain ActualLe Y ∧ ¬ IsAntichain ActualLe Y := by
  let _ : Infinite (ModFin α) := modFin_infinite
  refine ⟨Set.infinite_range_of_injective classSet_injective,(finite_symm_iff_actual _).mp (invariant_finSymmetric actualModFin_invariant),?_,?_⟩
  · rintro _ ⟨q,rfl⟩; exact classSet_symm q
  · intro Y hsub hY hSym
    obtain ⟨⟨a,ha,b,hb,hab,hba⟩,⟨c,hc,d,hd,hcd,hdc⟩⟩ := actual_class_mixed Y hsub hY hSym
    have habne : a≠b := fun he => hba (he ▸ hab)
    have hcdne : c≠d := by
      intro he
      obtain ⟨q,hq⟩ := hsub hc
      apply hcd
      exact ⟨q,q,hq,hq.trans he,le_rfl⟩
    exact ⟨fun h => (h hc hd hcdne).elim hcd hdc,fun h => h ha hb habne hab⟩

/-- A literal colouring of unordered pairs of extensional classes. -/
noncomputable def actualColor (U : Set (Set (Set α))) : Bool :=
  decide (∀ a∈U, ∀ b∈U, ActualLe a b ∨ ActualLe b a)

theorem actualColor_pair {a b : Set (Set α)} (ha : a∈ActualModFin α) (hb : b∈ActualModFin α) :
    actualColor {a,b}=true ↔ ActualLe a b ∨ ActualLe b a := by
  unfold actualColor
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h x hx y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · obtain ⟨q,hq⟩ := ha; exact Or.inl ⟨q,q,hq,hq,le_rfl⟩
    · exact h
    · exact h.symm
    · obtain ⟨q,hq⟩ := hb; exact Or.inl ⟨q,q,hq,hq,le_rfl⟩

theorem actualColor_invariant (g : Perm α) (U : Set (Set (Set α))) (hU : U⊆ActualModFin α) :
    actualColor (g•U)=actualColor U := by
  unfold actualColor
  apply decide_eq_decide.mpr
  constructor
  · intro h a ha b hb
    exact (h _ (Set.smul_mem_smul_set ha) _ (Set.smul_mem_smul_set hb)).imp
      (actualLe_image g (hU ha) (hU hb)).mp (actualLe_image g (hU hb) (hU ha)).mp
  · intro h a ha b hb
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hb
    exact (h x hx y hy).imp (actualLe_image g (hU hx) (hU hy)).mpr (actualLe_image g (hU hy) (hU hx)).mpr

theorem question7_1_RT_actual [Countable α] [Infinite α] :
    (ActualModFin α).Infinite ∧
    (∀ g : Perm α,∀ U⊆ActualModFin α, actualColor (g•U)=actualColor U) ∧
    ∀ Y⊆ActualModFin α, Y.Infinite → ActualFinSymmetric (α:=α) Y →
      ¬∃ k : Bool, ∀ a∈Y,∀ b∈Y, a≠b → actualColor {a,b}=k := by
  let _ : Infinite (ModFin α) := modFin_infinite
  refine ⟨Set.infinite_range_of_injective classSet_injective,actualColor_invariant,?_⟩
  intro Y hsub hY hSym
  obtain ⟨⟨a,ha,b,hb,hab,hba⟩,⟨c,hc,d,hd,hcd,hdc⟩⟩ := actual_class_mixed Y hsub hY hSym
  have habne : a≠b := fun he => hba (he ▸ hab)
  have hcdne : c≠d := by
    intro he
    obtain ⟨q,hq⟩ := hsub hc
    exact hcd ⟨q,q,hq,hq.trans he,le_rfl⟩
  rintro ⟨k,hk⟩
  have h1 := hk a ha b hb habne
  have h2 := hk c hc d hd hcdne
  have ht := (actualColor_pair (hsub ha) (hsub hb)).mpr (Or.inl hab)
  exact ((actualColor_pair (hsub hc) (hsub hd)).mp (h2.trans (h1.symm.trans ht))).elim hcd hdc

end Banerjee

#print axioms Banerjee.question7_1_CAC_actual
#print axioms Banerjee.question7_1_RT_actual
