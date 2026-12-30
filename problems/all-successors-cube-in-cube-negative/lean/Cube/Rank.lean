module

public import Cube.Descent
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Small transitive closures at arbitrary successors

A direct construction of the first-kind rank. We index by the initial
ordinal of κ. At each fixed index the bound is uniform over all vertices,
including when κ is singular. The countable case uses finite branching
and well-founded induction separately.
-/
@[expose] public section

namespace Cube
open Set Cardinal Ordinal Relation
universe u

abbrev Points (κ : Cardinal.{u}) := (Order.succ κ).ord.ToType
abbrev Labels (κ : Cardinal.{u}) := κ.ord.ToType

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

def above (r : X → X → Prop) (z : X) := {x | r x z}

omit [LinearOrder X] [WellFoundedLT X] in
theorem ball_cover (r : X → X → Prop) (z : X) :
    above (TransGen r) z ⊆ ⋃ y : above r z, insert y.val (above (TransGen r) y.val) := by
  intro x h
  change TransGen r x z at h
  cases h with
  | single h => exact mem_iUnion.mpr ⟨⟨x,h⟩, .inl rfl⟩
  | tail h e => exact mem_iUnion.mpr ⟨⟨_,e⟩, .inr h⟩

theorem ball_finite {r : X → X → Prop} (lt : ∀ ⦃x y⦄, r x y → x < y)
    (size : ∀ z, (above r z).Finite) (z : X) : (above (TransGen r) z).Finite := by
  induction z using (wellFounded_lt (α := X)).induction with
  | h z ih =>
    let : Finite (above r z) := (size z).to_subtype
    apply Set.Finite.subset _ (ball_cover r z)
    exact Set.finite_iUnion fun y => (ih y.val (lt y.property)).insert y.val

theorem ball_bound {r : X → X → Prop} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (lt : ∀ ⦃x y⦄, r x y → x < y) (size : ∀ z, #(above r z) ≤ μ) (z : X) :
    #(above (TransGen r) z) ≤ μ := by
  induction z using (wellFounded_lt (α := X)).induction with
  | h z ih =>
    refine (mk_le_mk_of_subset (ball_cover r z)).trans ((mk_iUnion_le _).trans ?_)
    refine (mul_le_mul' (size z) (ciSup_le' (a := μ) ?_)).trans_eq (mul_eq_self hμ)
    intro y
    exact mk_insert_le.trans ((add_le_add_left (ih y.val (lt y.property)) _).trans_eq (add_one_eq hμ))

variable {κ : Cardinal.{u}}

theorem pred_size (z : Points κ) : #(Iio z) ≤ κ := by
  have h := mk_Iio_lt z (by simp [Points])
  rw [mk_ord_toType] at h
  exact Order.lt_succ_iff.mp h

noncomputable def label (z : Points κ) : Iio z ↪ Labels κ :=
  Classical.choice ((Cardinal.le_def _ _).mp (by rw [mk_ord_toType]; exact pred_size z))

def step (i : Labels κ) (x z : Points κ) : Prop :=
  ∃ h : x < z, label z ⟨x,h⟩ ≤ i

theorem step_size (i : Labels κ) (z : Points κ) :
    #(above (step i) z) ≤ #(Iic i) := by
  let f : above (step i) z → Iic i := fun x =>
    ⟨label z ⟨x.val,x.property.choose⟩,x.property.choose_spec⟩
  apply mk_le_of_injective (f := f)
  intro x y e
  exact Subtype.ext (congrArg (fun v : Iio z => v.val) ((label z).injective (congrArg Subtype.val e)))

theorem small (hκ : ℵ₀ ≤ κ) (i : Labels κ) (z : Points κ) :
    #(above (TransGen (step i)) z) < κ := by
  have hi : #(Iic i) < κ := by
    have h := mk_Iic_lt i (by simp [Labels]) (by rw [mk_ord_toType]; exact hκ)
    rwa [mk_ord_toType] at h
  have ht : ∀ ⦃x y⦄, step i x y → x < y := fun _ _ e => e.choose
  rcases hκ.eq_or_lt with e|h
  · have hf : ∀ y, (above (step i) y).Finite := fun y =>
      finite_coe_iff.mp (mk_lt_aleph0_iff.mp ((step_size i y).trans_lt (hi.trans_eq e.symm)))
    exact (mk_lt_aleph0_iff.mpr (ball_finite ht hf z).to_subtype).trans_eq e
  · exact (ball_bound (le_max_left ℵ₀ #(Iic i)) ht
      (fun y => (step_size i y).trans (le_max_right _ _)) z).trans_lt (max_lt h hi)

theorem possible (x z : Points κ) (h : x < z) :
    {i : Labels κ | TransGen (step i) x z}.Nonempty :=
  ⟨label z ⟨x,h⟩,.single ⟨h,le_rfl⟩⟩

noncomputable def rank (hκ : ℵ₀ ≤ κ) (x z : Points κ) : Labels κ :=
  if h : x < z then WellFoundedLT.min _ (possible x z h)
  else Classical.choice (Cardinal.nonempty_ord_toType ((aleph0_pos.trans_le hκ).ne'))

theorem rank_iff (hκ : ℵ₀ ≤ κ) {x z : Points κ} (h : x < z) (i : Labels κ) :
    rank hκ x z ≤ i ↔ TransGen (step i) x z := by
  rw [rank,dite_eq_left h]
  constructor
  · intro hi
    have mono : step (WellFoundedLT.min _ (possible x z h)) ≤ step i :=
      fun _ _ e => ⟨e.choose,e.choose_spec.trans hi⟩
    exact TransGen.mono mono x z (wellFounded_lt.min_mem _ (possible x z h))
  · exact fun e => WellFoundedLT.min_le (s := {k | TransGen (step k) x z}) e

theorem rank_subadditive (hκ : ℵ₀ ≤ κ) : Subadditive (rank hκ) := by
  intro x y z hxy hyz
  rw [rank_iff hκ (lt_trans hxy hyz)]
  exact ((rank_iff hκ hxy _).mp (le_max_left _ _)).trans
    ((rank_iff hκ hyz _).mp (le_max_right _ _))

theorem large_set (hκ : ℵ₀ ≤ κ) {A : Set (Points κ)} (ha : κ ≤ #A) :
    Large (rank hκ) A := by
  intro z i h
  by_contra hn
  have sub : A ⊆ insert z (above (TransGen (step i)) z) := by
    intro x hx
    rcases (h x hx).eq_or_lt with e|e
    · exact .inl e
    · exact .inr ((rank_iff hκ e i).mp (le_of_not_gt (fun he => hn ⟨x,hx,e,he⟩)))
  exact (ha.trans (mk_le_mk_of_subset sub)).not_gt
    (mk_insert_le.trans_lt (add_one_lt_of_lt hκ (small hκ i z)))

end Cube
