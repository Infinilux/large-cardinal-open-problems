import BaireGameGeneral
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Bases

/-! The actual countable-chain condition and local nonseparability
for a densely ordered space, as used in Suslin-line Problem 7.1. -/
namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace
open scoped Cardinal Topology
noncomputable section

variable {A : Type} [LinearOrder A]

def BasicInterval (U : Set A) : Prop :=
  ∃ a b : A,a<b ∧ U=Ioo a b

def Inside (K U : Set A) : Prop :=
  BasicInterval U ∧ U⊆K

def Hits (D K : Set A) : Prop :=
  ∀ U : Set A,Inside K U → (D∩U).Nonempty

def LocallySeparable (K : Set A) : Prop :=
  ∃ D : Set A,D.Countable ∧ D⊆K ∧ Hits D K

def NowhereSeparable (K : Set A) : Prop :=
  ∀ U : Set A,Inside K U → ¬LocallySeparable U

def DisjointFamily {X : Type} (F : Set (Set X)) : Prop :=
  ∀ U∈F,∀ V∈F,U≠V → Disjoint U V

variable [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A]
  [NoMinOrder A] [NoMaxOrder A]

def CountableChainCondition (A : Type) [TopologicalSpace A] : Prop :=
  ∀ F : Set (Set A), (∀ U∈F,IsOpen U ∧ U.Nonempty) → DisjointFamily F → F.Countable

omit [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] in
lemma basic_open {U : Set A} (h : BasicInterval U) : IsOpen U := by
  obtain ⟨a,b,hab,rfl⟩ := h
  exact isOpen_Ioo

omit [TopologicalSpace A] [OrderTopology A] [NoMinOrder A] [NoMaxOrder A] in
lemma basic_nonempty {U : Set A} (h : BasicInterval U) : U.Nonempty := by
  obtain ⟨a,b,hab,rfl⟩ := h
  exact nonempty_Ioo.2 hab

omit [DenselyOrdered A] in
lemma interval_inside_open {U : Set A} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set A,Inside U V := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,b,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
  exact ⟨Ioo a b,⟨a,b,hx'.1.trans hx'.2,rfl⟩,hsub⟩

omit [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] in
lemma basic_convex {U : Set A} (hU : BasicInterval U) {a b c : A}
    (ha : a∈U) (hc : c∈U) (hab : a≤b) (hbc : b≤c) : b∈U := by
  obtain ⟨l,r,_,rfl⟩ := hU
  exact ⟨ha.1.trans_le hab,hbc.trans_lt hc.2⟩

/-- Zorn's lemma gives a maximal disjoint subfamily of any family. -/
lemma maximalDisjoint {X : Type} (P : Set (Set X)) :
    ∃ F : Set (Set X), F⊆P ∧ DisjointFamily F ∧
      ∀ U∈P, (∀ V∈F,Disjoint U V) → U∈F := by
  let S : Set (Set (Set X)) := {F | F⊆P ∧ DisjointFamily F}
  obtain ⟨F,hF,hmax⟩ := zorn_subset S (by
    intro C hC hchain
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun T hT=>subset_sUnion_of_mem hT⟩
    · rintro U ⟨T,hT,hU⟩
      exact (hC hT).1 hU
    · intro U hU V hV hne
      obtain ⟨F,hF,hUF⟩ := hU
      obtain ⟨G,hG,hVG⟩ := hV
      rcases hchain.total hF hG with hFG|hGF
      · exact (hC hG).2 U (hFG hUF) V hVG hne
      · exact (hC hF).2 U hUF V (hGF hVG) hne)
  refine ⟨F,hF.1,hF.2,?_⟩
  intro U hU hd
  have hS : insert U F∈S := by
    refine ⟨insert_subset hU hF.1,?_⟩
    intro V hV W hW hne
    rcases hV with rfl|hV <;> rcases hW with rfl|hW
    · exact (hne rfl).elim
    · exact hd _ hW
    · exact (hd _ hV).symm
    · exact hF.2 _ hV _ hW hne
  have h := hmax hS (subset_insert U F)
  exact h (mem_insert U F)

omit [TopologicalSpace A] [OrderTopology A] [NoMinOrder A] [NoMaxOrder A] in
/-- If every interval contains a member of P, a maximal disjoint
subfamily of P intersects every interval. -/
lemma maximal_hits {K : Set A} {P F : Set (Set A)}
    (hP : ∀U,Inside K U → ∃V∈P, Inside U V)
    (hm : ∀ U∈P,(∀ V∈F,Disjoint U V) → U∈F) :
    ∀ U,Inside K U → ∃ V∈F,(U∩V).Nonempty := by
  intro U hU
  by_contra hn
  obtain ⟨V,hV,hVU⟩ := hP U hU
  have hd : ∀ W∈F,Disjoint V W := by
    intro W hW
    rw [Set.disjoint_left]
    intro x hx hxW
    exact hn ⟨W,hW,⟨x,hVU.2 hx,hxW⟩⟩
  have hVF := hm V hV hd
  obtain ⟨x,hx⟩ := basic_nonempty hVU.1
  exact hn ⟨V,hVF,⟨x,hVU.2 hx,hx⟩⟩

lemma nowhere_separable_interval [Nonempty A] (hccc : CountableChainCondition A)
    (hns : ¬SeparableSpace A) :
    ∃ K : Set A,BasicInterval K ∧ NowhereSeparable K := by
  classical
  by_contra hn
  let P : Set (Set A) := {U | BasicInterval U ∧ LocallySeparable U}
  have hP : ∀U,Inside univ U → ∃V∈P, Inside U V := by
    intro U hU
    have hnot : ¬NowhereSeparable U :=
      fun h=>hn ⟨U,hU.1,h⟩
    unfold NowhereSeparable at hnot
    push Not at hnot
    obtain ⟨V,hV,hsV⟩ := hnot
    exact ⟨V,⟨hV.1,hsV⟩,hV⟩
  obtain ⟨F,hFP,hFdis,hmax⟩ := maximalDisjoint P
  have hFc : F.Countable := hccc F
    (fun U hU=>⟨basic_open (hFP hU).1,basic_nonempty (hFP hU).1⟩) hFdis
  have hloc : ∀ U : F, ∃ D : Set A,D.Countable ∧ D⊆U.1 ∧ Hits D U.1 :=
    fun U => (hFP U.2).2
  choose D hD using hloc
  have : Countable F := hFc.to_subtype
  let E := ⋃ U : F,D U
  have hEc : E.Countable := countable_iUnion (fun U=>(hD U).1)
  have hEd : Dense E := by
    apply dense_iff_inter_open.2
    intro W hW hWne
    obtain ⟨U,hU⟩ := interval_inside_open hW hWne
    obtain ⟨V,hVF,hUV⟩ := maximal_hits hP hmax U ⟨hU.1,subset_univ _⟩
    obtain ⟨I,hI⟩ := interval_inside_open
      ((basic_open hU.1).inter (basic_open (hFP hVF).1)) hUV
    obtain ⟨x,hxD,hxI⟩ := (hD ⟨V,hVF⟩).2.2 I ⟨hI.1,hI.2.trans inter_subset_right⟩
    exact ⟨x,hU.2 (hI.2 hxI).1,mem_iUnion.2 ⟨⟨V,hVF⟩,hxD⟩⟩
  exact hns ⟨E,hEc,hEd⟩

end
end SuslinGames
