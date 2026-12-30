import PositiveClosures
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph

/-! The genuine CH-sized transfinite recursion. All avoided sets are
closed null, so the previous Baire theorem supplies each choice. -/
namespace ELuzin
open Set Function Filter MeasureTheory Cardinal Ordinal
open scoped ENNReal Topology
noncomputable section

abbrev NullClosed := {K : Set Grid // IsClosed K ∧ ν K=0}

def emptyClosed : NullClosed := ⟨∅,isClosed_empty,measure_empty⟩
def singletonClosed (x : Grid) : NullClosed := ⟨{x},isClosed_singleton,ν_singleton_null x⟩
instance : Nonempty NullClosed := ⟨emptyClosed⟩

lemma avoid_countable_family (g : ℕ→ℕ) {E : Set NullClosed} (hE : E.Countable) :
    ∃ x∈cone g,∀ K∈E,x∉K.val := by
  classical
  let E' := insert emptyClosed E
  have : Countable E' := (hE.insert _).to_subtype
  have : Nonempty E' := ⟨⟨emptyClosed,by simp [E']⟩⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat E'
  obtain ⟨x,hx,hxK⟩ := cone_avoids_closed_null g (fun n => (s n).val.val)
    (fun n => (s n).val.property)
  refine ⟨x,hx,?_⟩
  intro K hk
  obtain ⟨n,hn⟩ := hs ⟨K,mem_insert_of_mem _ hk⟩
  exact (congrArg (fun k : E' => k.val.val) hn) ▸ hxK n

abbrev Index := (ω₁ : Ordinal.{0}).ToType

lemma index_card : Cardinal.mk Index = ℵ₁ := by
  rw [Cardinal.mk_toType,Ordinal.card_omega]

lemma index_uncountable : Uncountable Index := by
  rw [← Cardinal.aleph0_lt_mk_iff,index_card]
  exact Cardinal.aleph0_lt_aleph_one

lemma index_small (i : Index) : (Set.Iio i).Countable := by
  let o := (Ordinal.ToType.toOrd i).val
  have ho : o < ω₁ := (Ordinal.ToType.toOrd i).property
  have hc := Cardinal.countable_Iio_of_lt_omega_one ho
  let f : Index→Ordinal := fun j => (Ordinal.ToType.toOrd j).val
  have hf : Injective f := fun _ _ h =>
    Ordinal.ToType.mk.symm.injective (Subtype.ext h)
  exact (show MapsTo f (Set.Iio i) (Set.Iio o) from fun j hj =>
    Ordinal.ToType.mk.symm.strictMono hj).countable_of_injOn hf.injOn hc

lemma index_le_small (i : Index) : (Set.Iic i).Countable := by
  have he : Set.Iic i=insert i (Set.Iio i) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [he]
  exact (index_small i).insert _

/-- Closed subsets of the countably based product are encoded by
the basic opens contained in their complements. -/
def closedCode (K : NullClosed) : Set (TopologicalSpace.countableBasis Grid) :=
  {U | U.val⊆K.valᶜ}

lemma closedCode_injective : Injective closedCode := by
  intro K L he
  apply Subtype.ext
  apply compl_injective
  apply Subset.antisymm
  · intro x hx
    obtain ⟨U,hU,hxU,hu⟩ := (TopologicalSpace.isBasis_countableBasis Grid).exists_subset_of_mem_open
      hx K.property.1.isOpen_compl
    have hh : (⟨U,hU⟩ : TopologicalSpace.countableBasis Grid) ∈ closedCode K := hu
    rw [he] at hh
    exact hh hxU
  · intro x hx
    obtain ⟨U,hU,hxU,hu⟩ := (TopologicalSpace.isBasis_countableBasis Grid).exists_subset_of_mem_open
      hx L.property.1.isOpen_compl
    have hh : (⟨U,hU⟩ : TopologicalSpace.countableBasis Grid) ∈ closedCode L := hu
    rw [← he] at hh
    exact hh hxU

lemma closed_card_le : Cardinal.mk NullClosed ≤ (𝔠 : Cardinal.{0}) := by
  calc
    _ ≤ Cardinal.mk (Set (TopologicalSpace.countableBasis Grid)) :=
      Cardinal.mk_le_of_injective closedCode_injective
    _ = 2 ^ Cardinal.mk (TopologicalSpace.countableBasis Grid) := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by simp) (Cardinal.mk_le_aleph0_iff.2 inferInstance)
    _ = _ := rfl

lemma functions_card : Cardinal.mk (ℕ→ℕ) = (𝔠 : Cardinal.{0}) := by
  rw [Cardinal.mk_arrow,Cardinal.mk_nat]
  simp [Cardinal.aleph0_power_aleph0]

theorem enumerate_CH (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (fs : Index→NullClosed) (gs : Index→ℕ→ℕ), Surjective fs ∧ Surjective gs := by
  have hF : Cardinal.mk NullClosed≤Cardinal.mk Index := closed_card_le.trans (by rw [CH,index_card])
  have hG : Cardinal.mk (ℕ→ℕ)≤Cardinal.mk Index := by rw [functions_card,CH,index_card]
  obtain ⟨eF⟩ := (Cardinal.le_def _ _).1 hF
  obtain ⟨eG⟩ := (Cardinal.le_def _ _).1 hG
  exact ⟨invFun eF,invFun eG,invFun_surjective eF.injective,invFun_surjective eG.injective⟩

def forbidden (fs : Index→NullClosed) (i : Index) (r : ∀ j : Index,(j < i) → Grid) : Set NullClosed :=
  range (fun j : Set.Iic i => fs j.val) ∪
    range (fun j : Set.Iio i => singletonClosed (r j.val j.property))

lemma forbidden_countable (fs : Index→NullClosed) (i : Index) (r : ∀ j : Index,(j < i) → Grid) :
    (forbidden fs i r).Countable := by
  have : Countable (Set.Iic i) := (index_le_small i).to_subtype
  have : Countable (Set.Iio i) := (index_small i).to_subtype
  exact (countable_range _).union (countable_range _)

def stage (fs : Index→NullClosed) (gs : Index→ℕ→ℕ)
    (i : Index) (r : ∀ j : Index,(j < i) → Grid) : Grid :=
  (avoid_countable_family (gs i) (forbidden_countable fs i r)).choose

lemma stage_spec (fs : Index→NullClosed) (gs : Index→ℕ→ℕ)
    (i : Index) (r : ∀ j : Index,(j < i) → Grid) :
    stage fs gs i r∈cone (gs i) ∧
      ∀ K∈forbidden fs i r,stage fs gs i r∉K.val :=
  (avoid_countable_family (gs i) (forbidden_countable fs i r)).choose_spec

def points (fs : Index→NullClosed) (gs : Index→ℕ→ℕ) : Index→Grid :=
  wellFounded_lt.fix (stage fs gs)

lemma points_eq (fs : Index→NullClosed) (gs : Index→ℕ→ℕ) (i : Index) :
    points fs gs i=stage fs gs i (fun j _ => points fs gs j) := by
  unfold points
  rw [WellFounded.fix_eq]

lemma points_spec (fs : Index→NullClosed) (gs : Index→ℕ→ℕ) (i : Index) :
    points fs gs i∈cone (gs i) ∧
      ∀ K∈forbidden fs i (fun j _ => points fs gs j),points fs gs i∉K.val := by
  have h := stage_spec fs gs i (fun j _ => points fs gs j)
  simpa only [← points_eq] using h

lemma points_avoid (fs : Index→NullClosed) (gs : Index→ℕ→ℕ) {i j : Index} (hij : i≤j) :
    points fs gs j∉(fs i).val :=
  (points_spec fs gs j).2 (fs i) (Or.inl ⟨⟨i,hij⟩,rfl⟩)

lemma points_injective (fs : Index→NullClosed) (gs : Index→ℕ→ℕ) :
    Injective (points fs gs) := by
  have hne : ∀ i j : Index,i<j → points fs gs j≠points fs gs i := by
    intro i j hij
    exact (points_spec fs gs j).2 (singletonClosed (points fs gs i))
      (Or.inr ⟨⟨i,hij⟩,rfl⟩)
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hne i j h he.symm)
  · exact h
  · exact False.elim (hne j i h he)

def ClosedNullGenerated {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (A : Set X) : Prop :=
  ∃ K : ℕ→Set X, (∀ i,IsClosed (K i) ∧ m (K i)=0) ∧ A⊆⋃ i,K i

def ELuzinSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (A : Set X) : Prop :=
  ¬A.Countable ∧ ∀ B, ClosedNullGenerated m B → (A∩B).Countable

theorem grid_construct_CH (CH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ X : Set Grid, ELuzinSet ν X ∧ X⊆goodDomain ∧
      ∀ g : ℕ→ℕ,∃ x∈X,∀ n,g n≤domMap x n := by
  classical
  obtain ⟨fs,gs,hfs,hgs⟩ := enumerate_CH CH
  let X := range (points fs gs)
  have hCount : ∀ K : NullClosed, (X∩K.val).Countable := by
    intro K
    obtain ⟨i,rfl⟩ := hfs K
    apply ((index_small i).image (points fs gs)).mono
    rintro y ⟨⟨j,rfl⟩,hy⟩
    refine ⟨j,lt_of_not_ge (fun h => points_avoid fs gs h hy),rfl⟩
  refine ⟨X,⟨?_,?_⟩,?_,?_⟩
  · intro hX
    have : Countable X := hX
    have hf : Injective (fun i : Index => (⟨points fs gs i,mem_range_self i⟩ : X)) :=
      fun _ _ h => points_injective fs gs (congrArg Subtype.val h)
    have hI : Countable Index := hf.countable
    exact index_uncountable.not_countable hI
  · intro B hB
    obtain ⟨K,hK,hsub⟩ := hB
    have hc := countable_iUnion (fun i => hCount ⟨K i,hK i⟩)
    exact hc.mono (by
      rintro y ⟨hy,hyB⟩
      obtain ⟨i,hi⟩ := mem_iUnion.1 (hsub hyB)
      exact mem_iUnion.2 ⟨i,hy,hi⟩)
  · rintro _ ⟨i,rfl⟩
    exact cone_sub_good _ (points_spec fs gs i).1
  · intro g
    obtain ⟨i,rfl⟩ := hgs g
    exact ⟨points fs gs i,mem_range_self i,cone_dominates (points_spec fs gs i).1⟩

#print axioms points_injective
#print axioms grid_construct_CH
end
end ELuzin
