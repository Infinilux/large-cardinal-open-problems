import KYActualLiftedFactorization
import KYCohenNames

/-! The concrete Easton row group and its moved-row graph codes. -/
namespace KaragilaYuan.GroundUltrapower.Actual.GroundRows
open Cardinal Ordinal Order Filter Set
open GroundConditions GroundConditionCut LiftedFactorization
open KaragilaYuan.GroundUltrapower
open scoped ZFSet Classical

noncomputable section
universe u
variable {κ : Cardinal.{u}}

theorem local_infinite (a : Active κ) : ℵ₀ ≤ Order.succ (stageCard a) :=
  (stageCard_mem a).2.1.aleph0_lt.le.trans (le_succ _)

theorem cutoff_positive (δ : Ordinal.{u}) (hδ : δ ∈ KYEastonCohen.regularCutoffsThrough κ) :
    ∃ b : Ordinal.{u}, b < δ := by
  obtain ⟨ν,hν,_,rfl⟩ := hδ
  exact ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hν.aleph0_le)⟩

abbrev Allowed (κ : Cardinal.{u}) :=
  KYCohenNames.allowedRows (A := Active κ) (fun a => LocalIx a)
    (fun a => Order.succ (stageCard a)) (fun a => (stageCard a).ord)
    (KYEastonCohen.regularCutoffsThrough κ) local_infinite cutoff_positive

abbrev Rows (κ : Cardinal.{u}) := ↥(Allowed κ)
abbrev FullRows (κ : Cardinal.{u}) := KYCohenNames.Rows (fun a : Active κ => LocalIx a)

abbrev Blocks (n : ℕ) : Subgroup (Rows κ) :=
  UniformSupportChoice.blockFix (fun a => LocalIx a) (Allowed κ) n

instance : MulAction (Rows κ) (GroundCondition κ) :=
  MulAction.compHom (GroundCondition κ) (Allowed κ).subtype

noncomputable def rowBits (g : Rows κ) (a : Active κ) :
    KYLocalCohen.Bits (LocalIx a) (LocalIx a) :=
  fun ⟨n,i,d⟩ => if d = (g : FullRows κ) a n i ∧ d ≠ i then some false else none

private theorem rowBits_support (g : Rows κ) (a : Active κ) :
    KYLocalCohen.support (rowBits g a) =
      ⋃ n : ULift.{u} ℕ, (fun i : LocalIx a => (n.down,i,(g : FullRows κ) a n.down i)) ''
        KYCohenNames.moved ((g : FullRows κ) a n.down) := by
  ext x
  obtain ⟨n,i,d⟩ := x
  rw [Set.mem_iUnion]
  change (if d = (g : FullRows κ) a n i ∧ d ≠ i then some false else none) ≠ none ↔ _
  constructor
  · intro h
    by_cases hh : d = (g : FullRows κ) a n i ∧ d ≠ i
    · refine ⟨⟨n⟩,i,?_,by rw [hh.1]⟩
      change (g : FullRows κ) a n i ≠ i
      exact hh.1 ▸ hh.2
    · simp [hh] at h
  · rintro ⟨j,i',hi',hh⟩
    injection hh with e₁ e₂
    injection e₂ with e₃ e₄
    subst n
    subst i
    subst d
    simp [show ((g : FullRows κ) a j.down i') ≠ i' from hi']

private theorem rowBits_small (g : Rows κ) (a : Active κ) :
    KYLocalCohen.Small (Order.succ (stageCard a)) (rowBits g a) := by
  rw [KYLocalCohen.Small,rowBits_support]
  apply (Cardinal.card_iUnion_lt_iff_forall_of_isRegular
    (Cardinal.isRegular_succ ((stageCard_mem a).2.1.aleph0_lt.le))
    (ι := ULift.{u} ℕ) ?_).mpr
  · intro n
    exact Cardinal.mk_image_le.trans_lt (g.property.1 a n.down)
  · simpa using ((stageCard_mem a).2.1.aleph0_lt.trans (lt_succ (stageCard a)))

/-- The moved-row graph is a genuine condition-shaped code.
The only defined bits are false markers on moved input-output rows. -/
noncomputable def rowGraph (g : Rows κ) : GroundCondition κ where
  localCondition a := ⟨rowBits g a,rowBits_small g a⟩
  bounded := g.property.2.mono (by
    rintro a ⟨⟨n,i,d⟩,b,hb⟩
    change (if d = (g : FullRows κ) a n i ∧ d ≠ i then some false else none) = some b at hb
    have h : d = (g : FullRows κ) a n i ∧ d ≠ i := by
      by_contra hh
      simp [hh] at hb
    exact ⟨n,fun he => h.2 (by rw [h.1,he]; rfl)⟩)

theorem graph_active_iff (g : Rows κ) (a : Active κ) :
    a ∈ KYEastonCohen.activeSupport (rowGraph g).localCondition ↔
      a ∈ KYCohenNames.activeRows (g : FullRows κ) := by
  constructor
  · rintro ⟨⟨n,i,d⟩,b,hb⟩
    change (if d = (g : FullRows κ) a n i ∧ d ≠ i then some false else none) = some b at hb
    have h : d = (g : FullRows κ) a n i ∧ d ≠ i := by
      by_contra hh
      simp [hh] at hb
    exact ⟨n,fun he => h.2 (by rw [h.1,he]; rfl)⟩
  · rintro ⟨n,hn⟩
    have hm : ∃ i, (g : FullRows κ) a n i ≠ i := by
      by_contra! hh
      exact hn (Equiv.ext hh)
    obtain ⟨i,hi⟩ := hm
    refine ⟨(n,i,(g : FullRows κ) a n i),false,?_⟩
    simp [rowGraph,rowBits,hi]

theorem rowGraph_injective : Function.Injective (rowGraph (κ := κ)) := by
  intro g h he
  apply Subtype.ext
  funext a n
  apply Equiv.ext
  intro i
  have hh (x : LocalIx a) :
      rowBits g a (n,i,x) = rowBits h a (n,i,x) :=
    congrArg (fun p : GroundCondition κ => (p.localCondition a).val (n,i,x)) he
  by_cases hg : (g : FullRows κ) a n i = i
  · by_contra! hc
    have hne : (h : FullRows κ) a n i ≠ i := fun ih => hc (hg.trans ih.symm)
    specialize hh ((h : FullRows κ) a n i)
    simp [rowBits,hg,hne] at hh
  · specialize hh ((g : FullRows κ) a n i)
    by_contra! hc
    simp [rowBits,hg,hc] at hh

noncomputable def rowCode (g : Rows κ) : ZFSet.{u} := conditionCode (rowGraph g)

theorem rowCode_injective : Function.Injective (rowCode (κ := κ)) :=
  conditionCode_injective.comp rowGraph_injective

/-- Physically restrict a row permutation to the given coordinate side. -/
noncomputable def restrictRows (keep : Active κ → Prop) : Rows κ →* Rows κ where
  toFun g :=
    ⟨fun a n => if keep a then (g : FullRows κ) a n else 1,by
      refine ⟨?_,g.property.2.mono ?_⟩
      · intro a n
        by_cases h : keep a
        · simpa [h] using g.property.1 a n
        · simp [h,KYCohenNames.moved]
      · rintro a ⟨n,hn⟩
        by_cases ha : keep a
        · exact ⟨n,by simpa [ha] using hn⟩
        · simp [ha] at hn⟩
  map_one' := by
    apply Subtype.ext
    funext a n
    simp
  map_mul' g h := by
    apply Subtype.ext
    funext a n
    by_cases ha : keep a <;> simp [ha]

@[simp] theorem restrictRows_eval (keep : Active κ → Prop) (g : Rows κ) (a : Active κ) (n : ℕ) :
    ((restrictRows keep g : Rows κ) : FullRows κ) a n =
      if keep a then (g : FullRows κ) a n else 1 := rfl

theorem restrict_rowGraph (keep : Active κ → Prop) (g : Rows κ) :
    rowGraph (restrictRows keep g) = restrictWhere keep (rowGraph g) := by
  apply KYEastonCohen.EastonCondition.ext
  funext a
  apply Subtype.ext
  funext x
  obtain ⟨n,i,d⟩ := x
  by_cases ha : keep a
  · rw [restrict_local_true _ _ ha]
    simp [rowGraph,rowBits,ha]
  · rw [restrict_local_false _ _ ha]
    simp [rowGraph,rowBits,ha]

theorem restrict_action (keep : Active κ → Prop) (g : Rows κ) (p : GroundCondition κ) :
    restrictWhere keep (g • p) = restrictRows keep g • restrictWhere keep p := by
  apply KYEastonCohen.EastonCondition.ext
  funext a
  apply Subtype.ext
  funext x
  obtain ⟨n,i,d⟩ := x
  by_cases ha : keep a
  · rw [restrict_local_true _ _ ha]
    change (p.localCondition a).val (n,((g : FullRows κ) a n)⁻¹ i,d) =
      ((restrictWhere keep p).localCondition a).val
        (n,(((restrictRows keep g : Rows κ) : FullRows κ) a n)⁻¹ i,d)
    rw [restrict_local_true _ _ ha,restrictRows_eval,ite_eq_left ha]
  · rw [restrict_local_false _ _ ha]
    change none = ((restrictWhere keep p).localCondition a).val
      (n,(((restrictRows keep g : Rows κ) : FullRows κ) a n)⁻¹ i,d)
    rw [restrict_local_false _ _ ha]

theorem restrict_blocks (keep : Active κ → Prop) {g : Rows κ} {n : ℕ} (hg : g ∈ Blocks n) :
    restrictRows keep g ∈ Blocks n := by
  apply (UniformSupportChoice.blockFix_mem _ _).mpr
  intro a b hb
  by_cases h : keep a
  · simpa [h] using (UniformSupportChoice.blockFix_mem _ _).mp hg a b hb
  · simp [h]

theorem complement_restrict_mul (keep : Active κ → Prop) (g : Rows κ) :
    restrictRows keep g * restrictRows (fun a => ¬ keep a) g = g := by
  apply Subtype.ext
  funext a n
  by_cases h : keep a <;> simp [h]

#print axioms rowGraph_injective
#print axioms restrict_rowGraph
#print axioms restrict_action
#print axioms restrict_blocks

end

end KaragilaYuan.GroundUltrapower.Actual.GroundRows
