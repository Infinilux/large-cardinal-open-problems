import UltrafilterTreeTraces
import Mathlib.Order.WithBot

/-! The entire punctured-root interval, exactly in ascending source order. -/
namespace AscendingOpenFilters
open Set Filter
open scoped Topology

def RootInterval {X : Type*} [TopologicalSpace X] (r : X) (F : Filter X) : Prop :=
  ProperOpen F ∧ F≤𝓝 r ∧ ({r}:Set X)ᶜ∈F

abbrev RootIntervalPoset {X : Type*} [TopologicalSpace X] (r : X) :=
  OrderDual {F : Filter X // RootInterval r F}

namespace TreeSpace
variable {α : Type*} (U : Ultrafilter α)

def levelFilter (m : ℕ) : Filter (TreeSpace U) :=
  withSet (𝓝 (root U)) (tail U m)

theorem mem_levelFilter {m : ℕ} {A : Set (TreeSpace U)} :
    A∈levelFilter U m ↔ ∃ G : Set (TreeSpace U), IsOpen G ∧ root U∈G ∧ G∩tail U m⊆A := by
  rw [levelFilter,mem_withSet]
  constructor
  · rintro ⟨B,hB,hsub⟩
    obtain ⟨G,hGB,hG,hr⟩ := mem_nhds_iff.mp hB
    exact ⟨G,hG,hr,(Set.inter_subset_inter_left _ hGB).trans hsub⟩
  · rintro ⟨G,hG,hr,hsub⟩
    exact ⟨G,hG.mem_nhds hr,hsub⟩

theorem levelFilter_proper (m : ℕ) : Proper (levelFilter U m) := by
  intro h0
  obtain ⟨G,hG,hr,hsub⟩ := (mem_levelFilter U).mp h0
  obtain ⟨t,ht,hlen⟩ := root_neighborhood_level U hG hr (m+1)
  exact hsub ⟨ht,by change m+1≤len U t;omega⟩

theorem levelFilter_open (m : ℕ) : OpenBased (levelFilter U m) := by
  intro A hA
  obtain ⟨G,hG,hr,hsub⟩ := (mem_levelFilter U).mp hA
  exact ⟨G∩tail U m,hG.inter (tail_open U m),(mem_levelFilter U).mpr ⟨G,hG,hr,subset_rfl⟩,hsub⟩

theorem levelFilter_tail (m n : ℕ) : tail U n ∈ levelFilter U m ↔ n≤m := by
  constructor
  · intro h
    obtain ⟨G,hG,hr,hsub⟩ := (mem_levelFilter U).mp h
    obtain ⟨t,ht,hlen⟩ := root_neighborhood_level U hG hr (m+1)
    have hn := hsub ⟨ht,by change m+1≤len U t;omega⟩
    change n+1≤len U t at hn
    omega
  · intro h
    exact (mem_levelFilter U).mpr ⟨univ,isOpen_univ,mem_univ _,fun x hx => tail_antitone U h hx.2⟩

theorem levelFilter_root (m : ℕ) : RootInterval (root U) (levelFilter U m) := by
  refine ⟨⟨levelFilter_proper U m,levelFilter_open U m⟩,withSet_le _ _,?_⟩
  rw [←tail_zero U,levelFilter_tail]
  omega

theorem levelFilter_antitone : Antitone (levelFilter U) := by
  intro m n hmn A hA
  obtain ⟨G,hG,hr,hsub⟩ := (mem_levelFilter U).mp hA
  exact (mem_levelFilter U).mpr ⟨G,hG,hr,(Set.inter_subset_inter_right _ (tail_antitone U hmn)).trans hsub⟩

theorem levelFilter_le_iff (m n : ℕ) :
    levelFilter U n ≤ levelFilter U m ↔ m≤n := by
  constructor
  · intro h
    exact (levelFilter_tail U n m).mp (h ((levelFilter_tail U m m).mpr le_rfl))
  · exact fun h => levelFilter_antitone U h

noncomputable def infinityFilter : Filter (TreeSpace U) := ⨅ m : ℕ, levelFilter U m

theorem mem_infinityFilter {A : Set (TreeSpace U)} :
    A∈infinityFilter U ↔ ∃ m : ℕ, A∈levelFilter U m := by
  unfold infinityFilter
  exact Filter.mem_iInf_of_directed (fun m n => ⟨max m n,
    levelFilter_antitone U (le_max_left _ _),levelFilter_antitone U (le_max_right _ _)⟩) A

theorem infinityFilter_root : RootInterval (root U) (infinityFilter U) := by
  refine ⟨⟨?_,?_⟩,?_ ,?_⟩
  · intro h
    obtain ⟨m,hm⟩ := (mem_infinityFilter U).mp h
    exact levelFilter_proper U m hm
  · intro A hA
    obtain ⟨m,hm⟩ := (mem_infinityFilter U).mp hA
    obtain ⟨G,hG,hGm,hsub⟩ := levelFilter_open U m A hm
    exact ⟨G,hG,(mem_infinityFilter U).mpr ⟨m,hGm⟩,hsub⟩
  · exact (iInf_le (levelFilter U) 0).trans (levelFilter_root U 0).2.1
  · exact (mem_infinityFilter U).mpr ⟨0,(levelFilter_root U 0).2.2⟩

theorem infinityFilter_tail (m : ℕ) : tail U m ∈ infinityFilter U :=
  (mem_infinityFilter U).mpr ⟨m,(levelFilter_tail U m m).mpr le_rfl⟩

theorem not_levelFilter_le_infinity (m : ℕ) : ¬ levelFilter U m≤infinityFilter U := by
  intro h
  have hh := (levelFilter_tail U m (m+1)).mp (h (infinityFilter_tail U (m+1)))
  omega

theorem open_member_from_level [CountableInterFilter (U : Filter α)]
    {F : Filter (TreeSpace U)} (hF : RootInterval (root U) F) {A : Set (TreeSpace U)} (hA : A∈F) :
    ∃ m, tail U m∈F ∧ A∈levelFilter U m := by
  obtain ⟨O,hO,hOF,hOA⟩ := hF.1.2 A hA
  obtain ⟨G,hG,hr,hgerm⟩ := open_germ U hO
  have ht0 : tail U 0∈F := by rw [tail_zero]; exact hF.2.2
  have hGF : G∈F := hF.2.1 (hG.mem_nhds hr)
  have hbase : G∩tail U 0∩O∈F := inter_mem (inter_mem hGF ht0) hOF
  rcases hgerm with he|⟨m,he⟩
  · rw [he] at hbase
    exact False.elim (hF.1.1 hbase)
  · refine ⟨m,mem_of_superset (show G∩tail U m∈F by rwa [←he]) inter_subset_right,?_⟩
    refine (mem_levelFilter U).mpr ⟨G,hG,hr,?_⟩
    rw [←he]
    exact inter_subset_right.trans hOA

theorem levelFilter_refined {F : Filter (TreeSpace U)} (hF : RootInterval (root U) F)
    {m : ℕ} (hm : tail U m∈F) : F≤levelFilter U m := by
  intro A hA
  obtain ⟨G,hG,hr,hsub⟩ := (mem_levelFilter U).mp hA
  exact mem_of_superset (inter_mem (hF.2.1 (hG.mem_nhds hr)) hm) hsub

theorem interval_classification [CountableInterFilter (U : Filter α)]
    {F : Filter (TreeSpace U)} (hF : RootInterval (root U) F) :
    (∃ m : ℕ, F=levelFilter U m) ∨ F=infinityFilter U := by
  classical
  by_cases hfull : ∀ m : ℕ, tail U m∈F
  · right
    apply le_antisymm
    · exact le_iInf fun m => levelFilter_refined U hF (hfull m)
    · intro A hA
      obtain ⟨m,_,hm⟩ := open_member_from_level U hF hA
      exact (mem_infinityFilter U).mpr ⟨m,hm⟩
  · left
    have hmissing : ∃ n : ℕ, tail U n∉F := not_forall.mp hfull
    let n := Nat.find hmissing
    have hn : tail U n∉F := Nat.find_spec hmissing
    have hnpos : 0<n := by
      by_contra! hzero
      have he : n=0 := by omega
      apply hn
      rw [he,tail_zero]
      exact hF.2.2
    let m := n-1
    have hmn : m<n := by dsimp [m];omega
    have hm : tail U m∈F := by
      by_contra hnot
      exact (Nat.not_le_of_lt hmn) (Nat.find_min' hmissing hnot)
    have hj : ∀ j : ℕ, tail U j∈F → j≤m := by
      intro j hj
      by_contra! hlt
      exact hn (mem_of_superset hj (tail_antitone U (by dsimp [m] at hlt;omega)))
    refine ⟨m,le_antisymm (levelFilter_refined U hF hm) ?_⟩
    intro A hA
    obtain ⟨j,hjF,hAj⟩ := open_member_from_level U hF hA
    exact levelFilter_antitone U (hj j hjF) hAj

noncomputable def chainMap : WithTop ℕ → RootIntervalPoset (root U) :=
  WithTop.recTopCoe ⟨infinityFilter U,infinityFilter_root U⟩
    (fun m => ⟨levelFilter U m,levelFilter_root U m⟩)

theorem chainMap_order (i j : WithTop ℕ) :
    chainMap U i≤chainMap U j ↔ i≤j := by
  rcases i with (_|i) <;> rcases j with (_|j)
  · change infinityFilter U ≤ infinityFilter U ↔ (⊤:WithTop ℕ)≤⊤
    simp
  · change levelFilter U j ≤ infinityFilter U ↔ (⊤:WithTop ℕ)≤(j:WithTop ℕ)
    exact iff_of_false (not_levelFilter_le_infinity U j) (by simp)
  · change infinityFilter U ≤ levelFilter U i ↔ (i:WithTop ℕ)≤⊤
    exact iff_of_true (iInf_le _ _) (by simp)
  · change levelFilter U j ≤ levelFilter U i ↔ (i:WithTop ℕ)≤(j:WithTop ℕ)
    exact (levelFilter_le_iff U i j).trans WithTop.coe_le_coe.symm

theorem chainMap_surj [CountableInterFilter (U : Filter α)] :
    Function.Surjective (chainMap U) := by
  intro F
  rcases interval_classification U F.property with ⟨m,hm⟩|hinf
  · exact ⟨(m:WithTop ℕ),Subtype.ext hm.symm⟩
  · exact ⟨⊤,Subtype.ext hinf.symm⟩

noncomputable def intervalIso [CountableInterFilter (U : Filter α)] :
    WithTop ℕ ≃o RootIntervalPoset (root U) :=
  OrderIso.ofBijective (chainMap U)
    ⟨fun i j he => le_antisymm ((chainMap_order U i j).mp (he.le))
         ((chainMap_order U j i).mp (he.ge)),chainMap_surj U⟩
    (chainMap_order U)

#print axioms intervalIso
end TreeSpace
end AscendingOpenFilters
