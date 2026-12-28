import ActionFiniteTypes
import Mathlib.Data.Fintype.Sigma

/-! Finite tags, as used by the actual graph interpretation, do not
change the finite maximal-dimensional type counting argument. -/
namespace GarciaRegular
open ActTerm
open scoped Classical
universe u v w
variable {G : Type u} [Group G] {P : Type v} [Fintype P] {F : Type w} [Fintype F]

abbrev Tagged (G : Type u) (F : Type w) := Point G × F
abbrev Tup (G : Type u) (F : Type w) (n : ℕ) := Fin n → Tagged G F
abbrev TKey (G : Type u) (P : Type v) (F : Type w) (n : ℕ) := (Fin n → F) × Set (Atom G P n)

def points (x : Tup G F n) : Fin n → Point G := fun i => (x i).1
def tags (x : Tup G F n) : Fin n → F := fun i => (x i).2
def tuple (x : Fin n → Point G) (τ : Fin n → F) : Tup G F n := fun i => (x i,τ i)
def key (ρ : P → Point G) (x : Tup G F n) : TKey G P F n := (tags x,completeType ρ (points x))
def tdim (ρ : P → Point G) (x : Tup G F n) : ℕ := dim ρ (points x)

/-- Definability after fixing the finite tags. Every actual graph
formula is later proved to satisfy this property by syntactic
translation and quantifier elimination. -/
def TaggedDefinable (ρ : P → Point G) (D : Set (Tup G F n)) : Prop :=
  ∀ τ : Fin n → F, ∃ q : ActionQF G P n, ∀ x, tuple x τ ∈ D ↔ q.eval ρ x

omit [Fintype P] [Fintype F] in
lemma TaggedDefinable.key_agree {ρ : P → Point G} {D : Set (Tup G F n)}
    (h : TaggedDefinable ρ D) {x y : Tup G F n} (he : key ρ x = key ρ y) : x∈D ↔ y∈D := by
  have et : tags x=tags y := congrArg Prod.fst he
  have eq : completeType ρ (points x)=completeType ρ (points y) := congrArg Prod.snd he
  obtain ⟨q,hq⟩ := h (tags x)
  have ex : tuple (points x) (tags x)=x := by funext i; rfl
  have ey : tuple (points y) (tags x)=y := by rw [et]; funext i; rfl
  rw [←ex,←ey,hq,hq]
  apply q.eval_agree ρ
  intro a b _
  exact Set.ext_iff.mp eq (a,b)

omit [Group G] [Fintype F] in
lemma tdim_bound (ρ : P → Point G) (x : Tup G F n) : tdim ρ x ≤ n := by
  unfold tdim dim freeLabels varLabels
  exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_image_le.trans (by simp))

def IsTop (ρ : P → Point G) (D : Set (Tup G F n)) (x : Tup G F n) : Prop :=
  x∈D ∧ ∀ y ∈ D, tdim ρ y ≤ tdim ρ x

def TopKeys (ρ : P → Point G) (D : Set (Tup G F n)) : Set (TKey G P F n) :=
  {K | ∃ x, IsTop ρ D x ∧ key ρ x=K}

omit [Group G] [Fintype F] in
lemma exists_top (ρ : P → Point G) {D : Set (Tup G F n)} (hne : D.Nonempty) :
    ∃ x, IsTop ρ D x := by
  classical
  let s : Finset ℕ := (Finset.range (n+1)).filter fun r => ∃ x∈D, tdim ρ x=r
  obtain ⟨z,hz⟩ := hne
  have hzmem : tdim ρ z∈s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := tdim_bound ρ z; omega),z,hz,rfl⟩
  have sne : s.Nonempty := ⟨_,hzmem⟩
  obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp (s.max'_mem sne)).2
  refine ⟨x,hx,?_⟩
  intro y hy
  rw [he]
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := tdim_bound ρ y; omega),y,hy,rfl⟩)

omit [Fintype F] in
lemma top_keys_nonempty (ρ : P → Point G) {D : Set (Tup G F n)} (hne : D.Nonempty) :
    (TopKeys ρ D).Nonempty := by
  obtain ⟨x,hx⟩ := exists_top ρ hne
  exact ⟨key ρ x,x,hx,rfl⟩

/-- Finite top-type set in the tagged setting. -/
theorem finite_tagged_top_keys (ρ : P → Point G) {D : Set (Tup G F n)} (h : TaggedDefinable ρ D) :
    (TopKeys ρ D).Finite := by
  classical
  choose qf hq using h
  let S (τ : Fin n → F) : Set (TKey G P F n) :=
    (fun T => (τ,T)) '' TopTypes ρ (qf τ)
  have hf : ∀ τ, (S τ).Finite := fun τ => (finite_top_types ρ (qf τ)).image _
  apply (Set.finite_iUnion hf).subset
  rintro K ⟨x,hx,rfl⟩
  let τ := tags x
  have ex : tuple (points x) τ=x := by funext i; rfl
  have hm : MaxDim ρ (qf τ) (points x) := by
    refine ⟨(hq τ (points x)).mp (ex.symm ▸ hx.1),?_⟩
    intro y hy
    exact hx.2 (tuple y τ) ((hq τ y).mpr hy)
  exact Set.mem_iUnion.mpr ⟨τ,completeType ρ (points x),⟨points x,hm,rfl⟩,rfl⟩

#print axioms finite_tagged_top_keys
end GarciaRegular
