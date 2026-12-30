import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The large-edge Hausdorff hypergraph on every infinite cardinal

Formalization of the Theorem in
`problems/hausdorff-large-edge-hypergraph/paper/HausdorffHypergraphDegreeTwo.md`
in Infinilux/xiaoti-kuangzuo, answering MathOverflow 501845
(van der Zypen) for arbitrary infinite cardinals.

**Theorem.** For every infinite cardinal `κ` there is a linear
`T₂` hypergraph with `κ` edges, each of size `κ`, and every vertex
in exactly two edges.  In any `T₂` hypergraph all of whose edges
have size `κ > 1`, every vertex has degree at least two.

Here `T₂` is the source's property: distinct vertices lie in a
pair of disjoint hyperedges, one containing each vertex.  Linear
means distinct edges meet in at most one point.  The degree of a
vertex is the cardinality of its incidence fiber
`E_v = {e ∈ E | v ∈ e}`.

The construction is the paper's row-and-column grid on `κ × κ`
(which has cardinality `κ`): rows `R_a = {a} × κ` and columns
`C_b = κ × {b}`.  Transfer to a prescribed vertex set of
cardinality `κ` along a bijection is not formalized; the
hypergraph is built on `ι × ι` for an arbitrary infinite type `ι`,
with `#(ι × ι) = #ι` recorded.

No `sorry`, no custom axioms.
-/

namespace HausdorffHypergraph

open Cardinal Set

variable {V : Type*}

/-- The source's `T₂` property: distinct vertices lie in a pair of
disjoint hyperedges, one containing each vertex. -/
def IsT2 (E : Set (Set V)) : Prop :=
  ∀ v w : V, v ≠ w →
    ∃ e ∈ E, ∃ f ∈ E, v ∈ e ∧ w ∈ f ∧ Disjoint e f

/-- A hypergraph is linear if distinct edges meet in at most one
point. -/
def IsLinear (E : Set (Set V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).Subsingleton

/-- The incidence fiber of a vertex: the edges containing it. -/
def fiber (E : Set (Set V)) (v : V) : Set (Set V) :=
  {e ∈ E | v ∈ e}

/-! ## Optimality: degree at least two -/

/-- In a `T₂` hypergraph all of whose edges have size `> 1`, every
vertex lies in two distinct edges, i.e. has degree at least two.
(As in the paper the vertex set has more than one point; here
`Nontrivial V`.) -/
theorem exists_two_edges_of_isT2 [Nontrivial V] {E : Set (Set V)}
    (hT2 : IsT2 E) (hsize : ∀ e ∈ E, 1 < Cardinal.mk e) (v : V) :
    ∃ e ∈ fiber E v, ∃ f ∈ fiber E v, e ≠ f := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨e₀, he₀E, f₀, hf₀E, hve₀, hwf₀, hdisj₀⟩ := hT2 v w hw.symm
  -- Some point of `e₀` differs from `v`, since `|e₀| > 1`.
  obtain ⟨w, hwe₀, hwv⟩ : ∃ w ∈ e₀, w ≠ v := by
    by_contra h
    push Not at h
    have hsub : e₀ ⊆ {v} := fun x hx => by
      simp [h x hx]
    have hle : Cardinal.mk e₀ ≤ 1 := by
      have hinj : Function.Injective
          (fun _ : e₀ => PUnit.unit) := by
        intro x y _
        apply Subtype.ext
        have hx := hsub x.2
        have hy := hsub y.2
        simp at hx hy
        rw [hx, hy]
      calc Cardinal.mk e₀ ≤ Cardinal.mk PUnit :=
            Cardinal.mk_le_of_injective hinj
        _ = 1 := by simp
    exact not_lt.mpr hle (hsize e₀ he₀E)
  obtain ⟨e, heE, f, hfE, hve, hwf, hdisj⟩ := hT2 v w hwv.symm
  refine ⟨e₀, ⟨he₀E, hve₀⟩, e, ⟨heE, hve⟩, ?_⟩
  intro hef
  subst hef
  exact Set.disjoint_left.mp hdisj hwe₀ hwf

/-! ## The row-and-column construction -/

variable {ι : Type*}

/-- The row `R_a = {a} × ι`. -/
def row (a : ι) : Set (ι × ι) := {a} ×ˢ Set.univ

/-- The column `C_b = ι × {b}`. -/
def col (b : ι) : Set (ι × ι) := Set.univ ×ˢ {b}

/-- The grid hypergraph: all rows and all columns. -/
def gridEdges : Set (Set (ι × ι)) :=
  Set.range row ∪ Set.range col

theorem mem_row {a : ι} {x : ι × ι} : x ∈ row a ↔ x.1 = a := by
  simp [row]

theorem mem_col {b : ι} {x : ι × ι} : x ∈ col b ↔ x.2 = b := by
  simp [col]

variable [Infinite ι]

theorem row_injective : Function.Injective (row : ι → Set (ι × ι)) := by
  intro a c h
  obtain ⟨x, hx⟩ : ∃ x : ι, True := ⟨Classical.arbitrary ι, trivial⟩
  have : (a, x) ∈ row c := h ▸ by simp [row]
  simpa [mem_row] using this

theorem col_injective : Function.Injective (col : ι → Set (ι × ι)) := by
  intro b d h
  obtain ⟨x, -⟩ : ∃ x : ι, True := ⟨Classical.arbitrary ι, trivial⟩
  have : (x, b) ∈ col d := h ▸ by simp [col]
  simpa [mem_col] using this

/-- No row is a column: a column contains points with first
coordinate different from `a`. -/
theorem row_ne_col (a b : ι) : row a ≠ col b := by
  obtain ⟨a', ha'⟩ := exists_ne a
  intro h
  have hmem : (a', b) ∈ row a := h.symm ▸ by simp [col]
  rw [mem_row] at hmem
  exact ha' hmem

theorem gridEdges_linear : IsLinear (gridEdges (ι := ι)) := by
  rintro e (⟨a, rfl⟩ | ⟨b, rfl⟩) f (⟨c, rfl⟩ | ⟨d, rfl⟩) hne
  · -- Two distinct rows are disjoint.
    have hac : a ≠ c := fun h => hne (by rw [h])
    intro x hx y hy
    simp only [mem_inter_iff, mem_row] at hx hy
    exact absurd (hx.1.symm.trans hx.2) hac
  · -- A row and a column meet in the single point `(a, d)`.
    intro x hx y hy
    simp only [mem_inter_iff, mem_row, mem_col] at hx hy
    exact Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  · -- A column and a row meet in the single point `(c, b)`.
    intro x hx y hy
    simp only [mem_inter_iff, mem_row, mem_col] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) (hx.1.trans hy.1.symm)
  · -- Two distinct columns are disjoint.
    have hbd : b ≠ d := fun h => hne (by rw [h])
    intro x hx y hy
    simp only [mem_inter_iff, mem_col] at hx hy
    exact absurd (hx.1.symm.trans hx.2) hbd

theorem gridEdges_isT2 : IsT2 (gridEdges (ι := ι)) := by
  intro v w hvw
  by_cases h1 : v.1 = w.1
  · -- Same row coordinate: use the disjoint columns.
    have h2 : v.2 ≠ w.2 := fun h =>
      hvw (Prod.ext h1 h)
    refine ⟨col v.2, Or.inr ⟨v.2, rfl⟩, col w.2, Or.inr ⟨w.2, rfl⟩,
      by simp [mem_col], by simp [mem_col], ?_⟩
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_col] at hx hx'
    exact h2 (hx.symm.trans hx')
  · -- Different row coordinates: use the disjoint rows.
    refine ⟨row v.1, Or.inl ⟨v.1, rfl⟩, row w.1, Or.inl ⟨w.1, rfl⟩,
      by simp [mem_row], by simp [mem_row], ?_⟩
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_row] at hx hx'
    exact h1 (hx.symm.trans hx')

/-- Every row and column has cardinality `#ι`. -/
theorem mk_edge {e : Set (ι × ι)} (he : e ∈ gridEdges (ι := ι)) :
    Cardinal.mk e = Cardinal.mk ι := by
  rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Cardinal.mk_congr
      { toFun := fun x => x.1.2
        invFun := fun y => ⟨(a, y), by simp [row]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ => by
          apply Subtype.ext
          simp only [mem_row] at hx
          exact Prod.ext hx.symm rfl
        right_inv := fun _ => rfl }
  · exact Cardinal.mk_congr
      { toFun := fun x => x.1.1
        invFun := fun y => ⟨(y, b), by simp [col]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ => by
          apply Subtype.ext
          simp only [mem_col] at hx
          exact Prod.ext rfl hx.symm
        right_inv := fun _ => rfl }

/-- The grid has exactly `#ι` edges: rows and columns are each
indexed injectively by `ι`, no row is a column, and
`#ι + #ι = #ι` for infinite `ι`. -/
theorem mk_gridEdges : Cardinal.mk (gridEdges (ι := ι)) =
    Cardinal.mk ι := by
  have hι : ℵ₀ ≤ Cardinal.mk ι :=
    Cardinal.aleph0_le_mk_iff.mpr inferInstance
  have hsum : Cardinal.mk (ι ⊕ ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_eq_left hι le_rfl
  apply le_antisymm
  · -- Surjection from `ι ⊕ ι` (rows and columns).
    have hsurj : Function.Surjective
        (Sum.elim (fun a => (⟨row a, Or.inl ⟨a, rfl⟩⟩ :
            gridEdges (ι := ι)))
          (fun b => ⟨col b, Or.inr ⟨b, rfl⟩⟩)) := by
      rintro ⟨e, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
    calc Cardinal.mk (gridEdges (ι := ι))
        ≤ Cardinal.mk (ι ⊕ ι) := Cardinal.mk_le_of_surjective hsurj
      _ = Cardinal.mk ι := hsum
  · -- Injection from `ι` via rows.
    have hinj : Function.Injective
        (fun a => (⟨row a, Or.inl ⟨a, rfl⟩⟩ :
          gridEdges (ι := ι))) := by
      intro a c h
      exact row_injective (Subtype.mk.injEq .. |>.mp h)
    exact Cardinal.mk_le_of_injective hinj

/-- Every vertex lies in exactly two edges: its row and its
column. -/
theorem fiber_eq (v : ι × ι) :
    fiber (gridEdges (ι := ι)) v = {row v.1, col v.2} := by
  ext e
  constructor
  · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), hv⟩
    · rw [mem_row] at hv
      simp [hv]
    · rw [mem_col] at hv
      simp [hv]
  · intro he
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact ⟨Or.inl ⟨v.1, rfl⟩, by simp [mem_row]⟩
    · exact ⟨Or.inr ⟨v.2, rfl⟩, by simp [mem_col]⟩

theorem fiber_encard (v : ι × ι) :
    (fiber (gridEdges (ι := ι)) v).encard = 2 := by
  rw [fiber_eq, Set.encard_pair (row_ne_col v.1 v.2)]

/-- **Theorem.** For every infinite type `ι` (cardinality `κ`),
the row-and-column grid on `ι × ι` — a vertex set of cardinality
`κ` — is a linear `T₂` hypergraph with `κ` edges, each of size
`κ`, and every vertex in exactly two edges.  In particular the
incidence fibers satisfy `2 ^ |E_v| = 4 < κ`, with no strong-limit
assumption. -/
theorem exists_linear_t2_degree_two :
    ∃ E : Set (Set (ι × ι)),
      IsLinear E ∧ IsT2 E ∧
      Cardinal.mk E = Cardinal.mk ι ∧
      (∀ e ∈ E, Cardinal.mk e = Cardinal.mk ι) ∧
      (∀ v, (fiber E v).encard = 2) ∧
      Cardinal.mk (ι × ι) = Cardinal.mk ι := by
  refine ⟨gridEdges, gridEdges_linear, gridEdges_isT2, mk_gridEdges,
    fun e he => mk_edge he, fiber_encard, ?_⟩
  have hι : ℵ₀ ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk_iff.mpr inferInstance
  rw [Cardinal.mk_prod]
  simp only [Cardinal.lift_id]
  exact Cardinal.mul_eq_left hι le_rfl (Cardinal.mk_ne_zero ι)

end HausdorffHypergraph
