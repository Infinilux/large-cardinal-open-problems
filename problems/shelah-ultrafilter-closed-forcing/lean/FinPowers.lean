import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-! The actual iterated-Fin ideal family in Definition 11 of
Balderas–Chodounský–Guzmán, using countable ordinal carriers.
At limit α the index set is literally a small copy of all β<α,
not an arbitrary choice of a cofinal sequence. -/
open Set Ordinal
namespace ShelahFilters

structure Data where
  X : Type
  small : Set X → Prop

def IsIdeal (D : Data) : Prop :=
  D.small ∅ ∧ (∀ A B, A ⊆ B → D.small B → D.small A) ∧
  (∀ A B, D.small A → D.small B → D.small (A∪B)) ∧ ¬D.small Set.univ

def FinSmall (D : Data) : Prop := ∀ A : Set D.X, A.Finite → D.small A

def DenseSmall (D : Data) : Prop :=
  ∀ A : Set D.X, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ D.small B

abbrev finNat : Data := ⟨ℕ, Set.Finite⟩
abbrev zero : Data := ⟨Unit, fun A => A=∅⟩
noncomputable abbrev boundedOrd (α : Ordinal.{0}) : Data :=
  ⟨α.ToType, fun A => ∃ b : α.ToType, ∀ i∈A, i < b⟩

abbrev Sum (D : Data) (F : D.X → Data) : Data :=
  ⟨Σ i : D.X, (F i).X, fun A => D.small {i | ¬(F i).small {x | Sigma.mk i x∈A}}⟩

abbrev sec {D : Data} {F : D.X → Data} (A : Set (Sum D F).X) (i : D.X) : Set (F i).X :=
  {x | Sigma.mk i x∈A}

theorem sum_read {D : Data} {F : D.X → Data} (A : Set (Sum D F).X) :
    (Sum D F).small A ↔ D.small {i | ¬(F i).small (sec A i)} := Iff.rfl

noncomputable def pow (α : Ordinal.{0}) : Data :=
  Ordinal.limitRecOn α zero (fun _ D => Sum finNat (fun _ => D))
    (fun α _ rec => Sum (boundedOrd α) (fun i => rec i.toOrd.val i.toOrd.prop))

@[simp] theorem pow_zero : pow 0 = zero := by simp [pow]
@[simp] theorem pow_succ (α : Ordinal.{0}) : pow (α+1) = Sum finNat (fun _ => pow α) := by simp [pow]
theorem pow_limit {α : Ordinal.{0}} (h : Order.IsSuccLimit α) :
    pow α = Sum (boundedOrd α) (fun i => pow i.toOrd.val) := by
  simp [pow,Ordinal.limitRecOn_limit _ _ _ _ h]

theorem zero_ideal : IsIdeal zero := by
  change ∅=(∅ : Set Unit) ∧ (∀ A B : Set Unit, A⊆B → B=∅ → A=∅) ∧
    (∀ A B : Set Unit, A=∅ → B=∅ → A∪B=∅) ∧ (Set.univ : Set Unit)≠∅
  simp
  exact fun A B h e => Set.subset_empty_iff.mp (e ▸ h)

theorem finNat_ideal : IsIdeal finNat := by
  change (∅ : Set ℕ).Finite ∧ (∀ A B : Set ℕ, A⊆B → B.Finite → A.Finite) ∧
    (∀ A B : Set ℕ, A.Finite → B.Finite → (A∪B).Finite) ∧ ¬(Set.univ : Set ℕ).Finite
  exact ⟨Set.finite_empty, fun A B hab hb => hb.subset hab, fun A B ha hb => ha.union hb, Set.infinite_univ⟩

theorem finNat_fin : FinSmall finNat := fun _ h => h

theorem ord_index_nonempty {α : Ordinal.{0}} (h : Order.IsSuccLimit α) :
    Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr (ne_of_gt h.pos)

theorem ord_index_later {α : Ordinal.{0}} (h : Order.IsSuccLimit α) (i : α.ToType) :
    ∃ j : α.ToType, i<j := by
  refine ⟨Ordinal.ToType.mk ⟨i.toOrd.val+1,h.add_one_lt i.toOrd.prop⟩,?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
  change i.toOrd < Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨i.toOrd.val+1,_⟩)
  rw [OrderIso.symm_apply_apply]
  change i.toOrd.val < i.toOrd.val+1
  simp

theorem boundedOrd_ideal {α : Ordinal.{0}} (h : Order.IsSuccLimit α) :
    IsIdeal (boundedOrd α) := by
  obtain ⟨i⟩ := ord_index_nonempty h
  refine ⟨⟨i,by simp⟩,?_,?_,?_⟩
  · rintro A B hab ⟨b,hb⟩
    exact ⟨b,fun i hi => hb i (hab hi)⟩
  · rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun i hi => hi.elim (fun hi => (ha i hi).trans_le (le_max_left _ _))
      (fun hi => (hb i hi).trans_le (le_max_right _ _))⟩
  · rintro ⟨b,hb⟩
    exact lt_irrefl b (hb b (Set.mem_univ b))

theorem boundedOrd_fin {α : Ordinal.{0}} (h : Order.IsSuccLimit α) :
    FinSmall (boundedOrd α) := by
  classical
  intro A hA
  induction A,hA using Set.Finite.induction_on with
  | empty => exact (boundedOrd_ideal h).1
  | @insert i A hi hA ih =>
    obtain ⟨j,hj⟩ := ord_index_later h i
    have hi' : (boundedOrd α).small {i} := ⟨j,by
      intro k hk
      exact (Set.mem_singleton_iff.mp hk).symm ▸ hj⟩
    rw [←Set.singleton_union]
    exact (boundedOrd_ideal h).2.2.1 _ _ hi' ih

theorem sum_ideal {D : Data} {F : D.X → Data} (hD : IsIdeal D) (hF : ∀ i, IsIdeal (F i)) :
    IsIdeal (Sum D F) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · apply hD.2.1 _ _ _ hD.1
    intro i hi
    exact (hi (hF i).1).elim
  · intro A B hab hb
    apply hD.2.1 _ _ _ hb
    intro i hi hi'
    exact hi ((hF i).2.1 _ _ (fun x hx => hab hx) hi')
  · intro A B ha hb
    apply hD.2.1 _ _ _ (hD.2.2.1 _ _ ha hb)
    intro i hi
    by_cases hsa : (F i).small (sec A i)
    · by_cases hsb : (F i).small (sec B i)
      · exact (hi ((hF i).2.2.1 _ _ hsa hsb)).elim
      · exact Or.inr hsb
    · exact Or.inl hsa
  · intro h
    apply hD.2.2.2
    refine hD.2.1 Set.univ _ ?_ h
    intro i _
    exact (hF i).2.2.2

theorem sum_fin {D : Data} {F : D.X → Data} (hD : IsIdeal D) (hFs : ∀ i, IsIdeal (F i))
    (hfin : FinSmall D) : FinSmall (Sum D F) := by
  intro A hA
  have proj : (Sigma.fst '' A).Finite := hA.image _
  apply hD.2.1 _ _ _ (hfin _ proj)
  intro i hi
  by_contra hn
  apply hi
  have e : sec A i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn ⟨⟨i,x⟩,hx,rfl⟩
  change (F i).small (sec A i)
  rw [e]
  exact (hFs i).1

theorem pow_ideal (α : Ordinal.{0}) : IsIdeal (pow α) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa using zero_ideal
  | add_one α ih => rw [pow_succ]; exact sum_ideal finNat_ideal fun _ => ih
  | limit α h ih =>
    rw [pow_limit h]
    exact sum_ideal (boundedOrd_ideal h) (fun i => ih i.toOrd.val i.toOrd.prop)

theorem pow_fin {α : Ordinal.{0}} (h : 0<α) : FinSmall (pow α) := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ h).elim
  | add_one α ih =>
    rw [pow_succ]
    exact sum_fin finNat_ideal (fun _ => pow_ideal α) finNat_fin
  | limit α hl ih =>
    rw [pow_limit hl]
    exact sum_fin (boundedOrd_ideal hl) (fun i => pow_ideal i.toOrd.val) (boundedOrd_fin hl)

theorem pow_countable {α : Ordinal.{0}} (h : α<ω₁) : Countable (pow α).X := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [pow_zero]; exact inferInstanceAs (Countable Unit)
  | add_one α ih =>
    rw [pow_succ]
    let _ : Countable (pow α).X := ih (lt_trans (by simp) h)
    change Countable (Σ _ : ℕ, (pow α).X)
    infer_instance
  | limit α hl ih =>
    rw [pow_limit hl]
    let _ : Countable α.ToType := Cardinal.countable_toType_of_lt_omega_one h
    let _ (i : α.ToType) : Countable (pow i.toOrd.val).X := ih i.toOrd.val i.toOrd.prop (i.toOrd.prop.trans h)
    change Countable (Σ i : α.ToType, (pow i.toOrd.val).X)
    infer_instance

theorem pow_nonempty (α : Ordinal.{0}) : Nonempty (pow α).X := by
  by_contra h
  have e : (Set.univ : Set (pow α).X)=∅ := by
    ext x; exact (h ⟨x⟩).elim
  exact (pow_ideal α).2.2.2 (e.symm ▸ (pow_ideal α).1)

theorem pow_infinite {α : Ordinal.{0}} (h : 0<α) : Infinite (pow α).X := by
  by_contra h'
  have _ : Finite (pow α).X := not_infinite_iff_finite.mp h'
  exact (pow_ideal α).2.2.2 (pow_fin h _ Set.finite_univ)

/-- A Fubini sum is dense when all but a small collection of its
sections contain the finite sets. If a set has an infinite section,
that single section is small for the outer ideal; otherwise it is
already small. -/
theorem sum_dense {D : Data} {F : D.X → Data} (hD : IsIdeal D)
    (hFs : ∀ i, IsIdeal (F i)) (hfin : FinSmall D)
    (bad : Set D.X) (hb : D.small bad)
    (hf : ∀ i∉bad, FinSmall (F i)) : DenseSmall (Sum D F) := by
  classical
  intro A hinf
  by_cases h : ∃ i, (sec A i).Infinite
  · obtain ⟨i,hi⟩ := h
    let B : Set (Sum D F).X := Sigma.mk i '' sec A i
    refine ⟨B,?_,hi.image (fun a _ b _ h => by injection h),?_⟩
    · rintro x ⟨y,hy,rfl⟩
      exact hy
    · apply hD.2.1 _ _ _ (hfin {i} (Set.finite_singleton _))
      intro j hj
      by_contra hji
      apply hj
      have e : sec B j = ∅ := by
        ext y
        constructor
        · rintro ⟨x,hx,eq⟩
          exact (hji (congrArg Sigma.fst eq).symm).elim
        · simp
      change (F j).small (sec B j)
      rw [e]
      exact (hFs j).1
  · push Not at h
    refine ⟨A,subset_rfl,hinf,hD.2.1 _ _ ?_ hb⟩
    intro i hi
    by_contra hn
    exact hi (hf i hn _ (h i))

theorem pow_dense {α : Ordinal.{0}} (h : 1<α) : DenseSmall (pow α) := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (not_lt_zero h).elim
  | add_one α ih =>
    rw [pow_succ]
    have hp : 0<α := by
      by_contra hn
      have e : α=0 := le_antisymm (le_of_not_gt hn) zero_le
      subst α
      simp at h
    exact sum_dense finNat_ideal (fun _ => pow_ideal α) finNat_fin ∅ Set.finite_empty (fun _ _ => pow_fin hp)
  | limit α hl ih =>
    rw [pow_limit hl]
    let i0 : α.ToType := Ordinal.ToType.mk ⟨0,hl.pos⟩
    refine sum_dense (boundedOrd_ideal hl) (fun i => pow_ideal i.toOrd.val) (boundedOrd_fin hl)
      {i0} (boundedOrd_fin hl _ (Set.finite_singleton _)) ?_
    intro i hi
    have hp : 0 < i.toOrd.val := by
      by_contra hn
      have e : i.toOrd.val=0 := le_antisymm (le_of_not_gt hn) zero_le
      apply hi
      apply Ordinal.ToType.mk.symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext e
    exact pow_fin hp

#print axioms pow_ideal
#print axioms pow_dense
end ShelahFilters
