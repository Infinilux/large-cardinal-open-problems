import SuslinIntervalFamilies

namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace
open scoped Cardinal Topology
noncomputable section

variable {A : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
  [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]

def DenseIntervals (K : Set A) (D : Set (Set A)) : Prop :=
  ∀ U,Inside K U → ∃ V∈D,Inside U V

def DownwardIntervals (K : Set A) (D : Set (Set A)) : Prop :=
  ∀ U∈D,∀ V,Inside K V → V⊆U → V∈D

omit [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] in
lemma interval_inside_of_hit_avoids {V U : Set A} (hV : BasicInterval V)
    {a b : A} (hU : U=Ioo a b) (hhit : (V∩U).Nonempty)
    (ha : a∉V) (hb : b∉V) : V⊆U := by
  obtain ⟨x,hxV,hxU⟩ := hhit
  rw [hU] at hxU ⊢
  intro y hyV
  refine ⟨?_,?_⟩
  · by_contra h
    exact ha (basic_convex hV hyV hxV (le_of_not_gt h) hxU.1.le)
  · by_contra h
    exact hb (basic_convex hV hxV hyV hxU.2.le (le_of_not_gt h))

omit [NoMinOrder A] [NoMaxOrder A] in
/-- The countable dense-open distributivity of nonempty subintervals
inside any nowhere-separable interval of a ccc line. -/
theorem countable_distributivity (hccc : CountableChainCondition A)
    {K : Set A} (hK : NowhereSeparable K) {J : Type} [Countable J]
    (D : J→Set (Set A))
    (hD : ∀ j,DenseIntervals K (D j))
    (hInside : ∀ j U,U∈D j → Inside K U)
    (hDown : ∀ j,DownwardIntervals K (D j))
    {U : Set A} (hU : Inside K U) :
    ∃ V : Set A,Inside U V ∧ ∀ j,V∈D j := by
  classical
  have hm : ∀ j, ∃ F : Set (Set A),F⊆D j ∧ DisjointFamily F ∧
      ∀ V∈D j,(∀ W∈F,Disjoint V W) → V∈F :=
    fun j => maximalDisjoint (D j)
  choose F hF using hm
  have hFc : ∀ j, (F j).Countable := fun j => hccc _
    (fun V hV => ⟨basic_open (hInside j V ((hF j).1 hV)).1,
      basic_nonempty (hInside j V ((hF j).1 hV)).1⟩)
    (hF j).2.1
  have hend : ∀ j (V : F j), ∃ a b : A,a<b ∧ V.1=Ioo a b :=
    fun j V=>(hInside j V.1 ((hF j).1 V.2)).1
  choose l r hr using hend
  let E : Set A := ⋃ j, ⋃ V : F j, {l j V,r j V}
  have hEc : E.Countable := by
    apply countable_iUnion
    intro j
    have : Countable (F j) := (hFc j).to_subtype
    exact countable_iUnion fun V => (finite_singleton (r j V)).insert (l j V) |>.countable
  have hnot : ¬Hits (E∩U) U :=
    fun h => hK U hU ⟨E∩U,hEc.mono inter_subset_left,inter_subset_right,h⟩
  unfold Hits at hnot
  push Not at hnot
  obtain ⟨V,hVU,hVnot⟩ := hnot
  have hVnoE : ∀ x∈V,x∉E :=
    fun x hx he => by
      have hx' : x∈E∩U∩V := ⟨⟨he,hVU.2 hx⟩,hx⟩
      rw [hVnot] at hx'
      exact hx'.elim
  refine ⟨V,hVU,?_⟩
  intro j
  have hVK : Inside K V := ⟨hVU.1,hVU.2.trans hU.2⟩
  obtain ⟨W,hW,hVW⟩ := maximal_hits (hD j) (hF j).2.2 V hVK
  let W' : F j := ⟨W,hW⟩
  have hl : l j W'∉V :=
    fun hh => hVnoE _ hh (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨W',by simp⟩⟩)
  have hr' : r j W'∉V :=
    fun hh => hVnoE _ hh (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨W',by simp⟩⟩)
  exact hDown j W ((hF j).1 hW) V hVK
    (interval_inside_of_hit_avoids hVU.1 (hr j W').2 hVW hl hr')

end
end SuslinGames
