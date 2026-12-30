import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Zorn

/-! Open-based proper filters, free filters, and the open-ultrafilter
extension theorem. Source §1, §3. The actual filter is Mathlib's Filter;
source inclusion is the reverse of the usual Mathlib filter order. -/
namespace AscendingOpenFilters

open Set Filter
variable {X : Type*} [TopologicalSpace X]

def Proper (F : Filter X) : Prop := (∅ : Set X) ∉ F

def OpenBased (F : Filter X) : Prop :=
  ∀ A ∈ F, ∃ O : Set X, IsOpen O ∧ O ∈ F ∧ O ⊆ A

def Free (F : Filter X) : Prop :=
  ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ Oᶜ ∈ F

def ProperOpen (F : Filter X) : Prop := Proper F ∧ OpenBased F

def FreeOpen (F : Filter X) : Prop := ProperOpen F ∧ Free F

def OpenUltra (F : Filter X) : Prop :=
  ProperOpen F ∧ ∀ O : Set X, IsOpen O → O ∈ F ∨ Oᶜ ∈ F

def FreeOpenUltra (F : Filter X) : Prop := OpenUltra F ∧ Free F

abbrev FreeOpenPoset (X : Type*) [TopologicalSpace X] :=
  OrderDual {F : Filter X // FreeOpen F}

omit [TopologicalSpace X] in
theorem proper_nonempty {F : Filter X} (h : Proper F) {A : Set X} (hA : A∈F) :
    A.Nonempty := by
  by_contra hn
  exact h (by simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hA)

theorem refine_free {F G : Filter X} (hF : Free F) (h : G ≤ F) : Free G := by
  intro x
  obtain ⟨O,ho,hx,hO⟩ := hF x
  exact ⟨O,ho,hx,h hO⟩

omit [TopologicalSpace X] in
theorem refine_proper {F G : Filter X} (hG : Proper G) (h : G ≤ F) : Proper F :=
  fun h0 => hG (h h0)

omit [TopologicalSpace X] in
theorem no_disjoint_members {F : Filter X} (h : Proper F)
    {A B : Set X} (hA : A∈F) (hB : B∈F) (hd : Disjoint A B) : False := by
  apply h
  have hh := inter_mem hA hB
  rwa [Set.disjoint_iff_inter_eq_empty.mp hd] at hh

def withSet (F : Filter X) (A : Set X) : Filter X where
  sets := {B | ∃ C∈F, C∩A ⊆ B}
  univ_sets := ⟨univ, univ_mem, subset_univ _⟩
  sets_of_superset := by
    rintro B D ⟨C,hC,hsub⟩ hBD
    exact ⟨C,hC,hsub.trans hBD⟩
  inter_sets := by
    rintro B D ⟨C,hC,hCB⟩ ⟨E,hE,hED⟩
    refine ⟨C∩E,inter_mem hC hE,?_⟩
    intro x hx
    exact ⟨hCB ⟨hx.1.1,hx.2⟩,hED ⟨hx.1.2,hx.2⟩⟩

omit [TopologicalSpace X] in
@[simp] theorem mem_withSet {F : Filter X} {A B : Set X} :
    B∈withSet F A ↔ ∃ C∈F, C∩A ⊆ B := Iff.rfl

omit [TopologicalSpace X] in
theorem withSet_le (F : Filter X) (A : Set X) : withSet F A ≤ F :=
  fun B hB => ⟨B,hB,inter_subset_left⟩

omit [TopologicalSpace X] in
theorem withSet_contains (F : Filter X) (A : Set X) : A∈withSet F A :=
  ⟨univ,univ_mem,inter_subset_right⟩

omit [TopologicalSpace X] in
theorem withSet_proper {F : Filter X} {A : Set X} (h : Aᶜ ∉ F) :
    Proper (withSet F A) := by
  rintro ⟨B,hB,hsub⟩
  apply h
  refine mem_of_superset hB ?_
  intro x hx hAx
  exact hsub ⟨hx,hAx⟩

theorem withSet_open {F : Filter X} (hF : OpenBased F) {A : Set X} (hA : IsOpen A) :
    OpenBased (withSet F A) := by
  rintro B ⟨C,hC,hsub⟩
  obtain ⟨D,hD,hDF,hDC⟩ := hF C hC
  exact ⟨D∩A,hD.inter hA,⟨D,hDF,subset_rfl⟩,
    (Set.inter_subset_inter_left A hDC).trans hsub⟩

theorem openUltra_extension {F : Filter X} (hF : ProperOpen F) :
    ∃ U : Filter X, U ≤ F ∧ OpenUltra U := by
  let S : Set (Filter X) := {G | ProperOpen G}
  obtain ⟨U,hUF,hU,hmin⟩ := zorn_ge_nonempty₀ S (by
    intro c hc hchain y hy
    let G : Filter X := ⨅ g ∈ c, g
    have hmem : ∀ A : Set X, A∈G ↔ ∃ g∈c,A∈g := by
      intro A
      exact Filter.mem_biInf_of_directed (f:=id) hchain.directedOn ⟨y,hy⟩
    refine ⟨G,⟨?_,?_⟩,?_⟩
    · intro h0
      obtain ⟨g,hgc,hg⟩ := (hmem ∅).mp h0
      exact (hc hgc).1 hg
    · intro A hA
      obtain ⟨g,hgc,hg⟩ := (hmem A).mp hA
      obtain ⟨O,hO,hOg,hsub⟩ := (hc hgc).2 A hg
      exact ⟨O,hO,(hmem O).mpr ⟨g,hgc,hOg⟩,hsub⟩
    · intro g hg
      exact iInf₂_le g hg) F hF
  refine ⟨U,hUF,hU,?_⟩
  intro O hO
  by_cases hm : Oᶜ∈U
  · exact Or.inr hm
  · left
    have hW : ProperOpen (withSet U O) := ⟨withSet_proper hm,withSet_open hU.2 hO⟩
    have hle : U ≤ withSet U O := hmin hW (withSet_le U O)
    exact hle (withSet_contains U O)

theorem freeOpenUltra_extension {F : Filter X} (hF : FreeOpen F) :
    ∃ U : Filter X, U ≤ F ∧ FreeOpenUltra U := by
  obtain ⟨U,hUF,hU⟩ := openUltra_extension hF.1
  exact ⟨U,hUF,hU,refine_free hF.2 hUF⟩

theorem openUltra_disjoint {F G : Filter X} (hF : OpenUltra F) (hG : OpenUltra G)
    (hne : F ≠ G) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A∈F ∧ B∈G ∧ Disjoint A B := by
  have hh : ¬ G ≤ F := by
    intro hGF
    apply hne
    apply le_antisymm ?_ hGF
    intro C hC
    obtain ⟨D,hD,hDG,hDC⟩ := hG.1.2 C hC
    rcases hF.2 D hD with hDF|hDF
    · exact mem_of_superset hDF hDC
    · exact False.elim (no_disjoint_members hG.1.1 hDG (hGF hDF) disjoint_compl_right)
  have hn : ∃ A : Set X, A∈F ∧ A∉G := by
    by_contra! hh'
    exact hh (fun A hA => hh' A hA)
  obtain ⟨C,hCF,hCG⟩ := hn
  obtain ⟨A,hA,hAF,hAC⟩ := hF.1.2 C hCF
  rcases hG.2 A hA with hAG|hAG
  · exact False.elim (hCG (mem_of_superset hAG hAC))
  · obtain ⟨B,hB,hBG,hBA⟩ := hG.1.2 Aᶜ hAG
    exact ⟨A,B,hA,hB,hAF,hBG,disjoint_compl_right.mono_right hBA⟩

end AscendingOpenFilters
