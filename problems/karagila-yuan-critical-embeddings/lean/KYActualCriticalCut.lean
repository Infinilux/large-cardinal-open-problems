import KYGroundGermClosure
import KYMahloReflection

/-! The literal κ-split of the active-coordinate set in the collapsed
normal-measure ultrapower of ZFSet, independent of any coding of forcing
conditions or of their order relation. -/
namespace KaragilaYuan.GroundUltrapower.Actual.CriticalCut
open Filter Cardinal Ordinal Set
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower
open KaragilaYuan.MahloStages KaragilaYuan.MahloReflection
open scoped ZFSet Classical

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
variable (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

noncomputable def image (A : ZFSet.{u}) : ZFSet.{u} :=
  groundCollapse U hκ hc (Germ.const A)

theorem image_mem_image (x y : ZFSet.{u}) :
    image U hκ hc x ∈ image U hκ hc y ↔ x ∈ y :=
  (groundCollapse_mem U hκ hc _ _).trans
    ((rel_repr U (fun _ => x) (fun _ => y)).trans Filter.eventually_const)

theorem image_mono {X Y : ZFSet.{u}} (h : X ⊆ Y) :
    image U hκ hc X ⊆ image U hκ hc Y := by
  intro z hz
  obtain ⟨g,hg,rfl⟩ := (mem_groundCollapse U hκ hc _ _).mp hz
  obtain ⟨f,rfl⟩ := rep U g
  apply (groundCollapse_mem U hκ hc _ _).mpr
  exact (rel_repr U f (fun _ => Y)).mpr (((rel_repr U f (fun _ => X)).mp hg).mono
    (fun _ ha => h ha))

theorem image_isOrdinal {γ : Ordinal.{u}} :
    (image U hκ hc γ.toZFSet).IsOrdinal := by
  apply isOrdinal_in_transitive_target
    (T := Set.range (groundCollapse U hκ hc))
    (fun hb ha => groundCollapse_transitive U hκ hc ha hb)
    (germInModel U hκ hc (Germ.const γ.toZFSet))
  apply (groundCollapse_elementary U hκ hc vonNeumannOneFormula (fun _ => γ.toZFSet)).mpr
  let ho := ZFSet.isOrdinal_toZFSet γ
  exact (realize_vonNeumannOne _ _).mpr
    ⟨fun _ _ hy hz => ho.isTransitive.mem_trans hz hy,
     fun _ _ _ hx hy hz => ho.mem_trans' hz hy hx⟩

/-- The portion of j(A) below the literal critical ordinal is exactly A,
not just the image of a type with the same cardinality. -/
theorem lower_part_eq {A : ZFSet.{u}} (hA : A ⊆ κ.ord.toZFSet) :
    ZFSet.sep (fun x => x ∈ κ.ord.toZFSet) (image U hκ hc A) = A := by
  ext x
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
    have hfix := groundCollapse_below_ord U hκ hc hγ
    change image U hκ hc γ.toZFSet = γ.toZFSet at hfix
    rw [← hfix] at hx
    exact (image_mem_image U hκ hc _ _).mp hx
  · intro hx
    have hs := hA hx
    obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
    have hfix := groundCollapse_below_ord U hκ hc hγ
    change image U hκ hc γ.toZFSet = γ.toZFSet at hfix
    exact ⟨hfix ▸ (image_mem_image U hκ hc _ _).mpr hx, hs⟩

noncomputable def activeStageOrdinals (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ μ ∈ activeStages κ, x = μ.ord.toZFSet) κ.ord.toZFSet

theorem mem_activeStageOrdinals {x : ZFSet.{u}} :
    x ∈ activeStageOrdinals κ ↔ ∃ μ ∈ activeStages κ, x = μ.ord.toZFSet := by
  rw [activeStageOrdinals,ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨μ,hμ,rfl⟩
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.ord_lt_ord.mpr hμ.1), μ,hμ,rfl⟩

/-- Normality really removes the literal κ coordinate from j(A).
It is the nonconstant seed, not the constant germ for κ. -/
theorem literal_critical_absent (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) :
    κ.ord.toZFSet ∉ image U hκ hc (activeStageOrdinals κ) := by
  rw [← groundCollapse_seed U hκ hc tails normal i₀, image, groundCollapse_mem]
  intro h
  have hw := (rel_repr U _ _).mp h
  have hn := eventually_avoids_active_ord U hκ hc nonnull normal
  have hfalse : ∀ᶠ a in (U : Filter (κ.ord.ToType)), False := by
    filter_upwards [hw,hn] with a ha hna
    obtain ⟨μ,hμ,he⟩ := mem_activeStageOrdinals.mp ha
    exact hna μ hμ (Ordinal.toZFSet_injective he)
  exact hfalse.exists.choose_spec

noncomputable def upperPart (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => κ.ord.toZFSet ∈ x) (image U hκ hc A)

/-- Complete literal split of the two sides of the active-coordinate boundary. -/
theorem image_active_split (tails : ContainsTails U) (normal : PressingDown U)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (i₀ : κ.ord.ToType) :
    image U hκ hc (activeStageOrdinals κ) =
      activeStageOrdinals κ ∪ upperPart U hκ hc (activeStageOrdinals κ) := by
  let A := activeStageOrdinals κ
  have hA : A ⊆ κ.ord.toZFSet := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have hlower := lower_part_eq U hκ hc hA
  have hboundary := literal_critical_absent U hκ hc tails normal nonnull i₀
  ext x
  rw [ZFSet.mem_union]
  constructor
  · intro hx
    have ho := (image_isOrdinal U hκ hc (γ := κ.ord)).mem (image_mono U hκ hc hA hx)
    rcases ZFSet.IsOrdinal.mem_trichotomous ho (ZFSet.isOrdinal_toZFSet κ.ord) with h | h | h
    · have hp : x ∈ ZFSet.sep (fun x => x ∈ κ.ord.toZFSet) (image U hκ hc A) :=
        ZFSet.mem_sep.mpr ⟨hx,h⟩
      rw [hlower] at hp
      exact Or.inl hp
    · exact (hboundary (h ▸ hx)).elim
    · exact Or.inr (ZFSet.mem_sep.mpr ⟨hx,h⟩)
  · rintro (hx|hx)
    · have hp : x ∈ ZFSet.sep (fun x => x ∈ κ.ord.toZFSet) (image U hκ hc A) := hlower.symm ▸ hx
      exact (ZFSet.mem_sep.mp hp).1
    · exact (ZFSet.mem_sep.mp hx).1

abbrev UpperGerm (A : ZFSet.{u}) :=
  {g : G U // Rel U g (Germ.const A) ∧ Rel U (ordinalSeed U) g}

/-- The tail coordinate germ carrier and actual tail-coordinate set coincide
via the same Mostowski collapse, with no choice of an external comparison map. -/
noncomputable def upperGermEquiv (tails : ContainsTails U) (normal : PressingDown U)
    (i₀ : κ.ord.ToType) (A : ZFSet.{u}) :
    UpperGerm U A ≃ (upperPart U hκ hc A : Type (u+1)) :=
  Equiv.ofBijective (fun g => ⟨groundCollapse U hκ hc g.val, ZFSet.mem_sep.mpr
      ⟨(groundCollapse_mem U hκ hc _ _).mpr g.property.1, by
        rw [← groundCollapse_seed U hκ hc tails normal i₀,groundCollapse_mem]
        exact g.property.2⟩⟩)
    ⟨fun x y he => Subtype.ext (groundCollapse_injective U hκ hc (congrArg Subtype.val he)),
     fun y => by
       obtain ⟨hy,hs⟩ := ZFSet.mem_sep.mp y.property
       obtain ⟨g,hg,hgy⟩ := (mem_groundCollapse U hκ hc _ _).mp hy
       have hsg : Rel U (ordinalSeed U) g := by
         rw [← groundCollapse_mem U hκ hc,groundCollapse_seed U hκ hc tails normal i₀,hgy]
         exact hs
       exact ⟨⟨g,hg,hsg⟩,Subtype.ext hgy⟩⟩

/-- The transported strict order is literally membership on collapsed ordinals. -/
theorem upperGermEquiv_rel (tails : ContainsTails U) (normal : PressingDown U)
    (i₀ : κ.ord.ToType) (A : ZFSet.{u}) (x y : UpperGerm U A) :
    (upperGermEquiv U hκ hc tails normal i₀ A x).val ∈
      (upperGermEquiv U hκ hc tails normal i₀ A y).val ↔ Rel U x.val y.val :=
  groundCollapse_mem U hκ hc _ _

theorem upperPart_ordinal_above {A : ZFSet.{u}} (hA : A ⊆ κ.ord.toZFSet)
    {x : ZFSet.{u}} (hx : x ∈ upperPart U hκ hc A) :
    x.IsOrdinal ∧ κ.ord < x.rank := by
  obtain ⟨hx',habove⟩ := ZFSet.mem_sep.mp hx
  have ho := (image_isOrdinal U hκ hc (γ := κ.ord)).mem (image_mono U hκ hc hA hx')
  refine ⟨ho,Ordinal.toZFSet_mem_toZFSet_iff.mp ?_⟩
  rw [ho.toZFSet_rank_eq]
  exact habove

/-- The literal ordinal indices of the high factor carry exactly the germ order. -/
theorem upperGermEquiv_rank_lt (tails : ContainsTails U) (normal : PressingDown U)
    (i₀ : κ.ord.ToType) {A : ZFSet.{u}} (hA : A ⊆ κ.ord.toZFSet) (x y : UpperGerm U A) :
    (upperGermEquiv U hκ hc tails normal i₀ A x).val.rank <
      (upperGermEquiv U hκ hc tails normal i₀ A y).val.rank ↔ Rel U x.val y.val := by
  let x' := upperGermEquiv U hκ hc tails normal i₀ A x
  let y' := upperGermEquiv U hκ hc tails normal i₀ A y
  have hx := (upperPart_ordinal_above U hκ hc hA x'.property).1
  have hy := (upperPart_ordinal_above U hκ hc hA y'.property).1
  rw [← upperGermEquiv_rel U hκ hc tails normal i₀ A x y]
  change x'.val.rank < y'.val.rank ↔ x'.val ∈ y'.val
  rw [← hx.toZFSet_rank_eq,← hy.toZFSet_rank_eq,Ordinal.toZFSet_mem_toZFSet_iff]
  simp

#print axioms upperGermEquiv_rank_lt
#print axioms lower_part_eq
#print axioms literal_critical_absent
#print axioms image_active_split
#print axioms upperGermEquiv_rel

end KaragilaYuan.GroundUltrapower.Actual.CriticalCut
