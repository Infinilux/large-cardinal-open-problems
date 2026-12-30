import Mathlib.Tactic

/-!
# Priority-queue layouts: the grid antichain/chain bound

Formalization of the combinatorial lemma in §1 of
`adjacent-math/priority-queue-layouts/paper/DensityAndConflictGraphs.md`
in Infinilux/xiaoti-kuangzuo.

In the paper, a grid with `s = ⌈D/2⌉` columns and rows `1, …, D`
carries at least `s(D - s + 1)` marked cells, where `D = δ(B) ≥ δ/2`
for a maximum-cut bipartite subgraph `B` of a graph of minimum
degree `δ`.  Cells are partially ordered by strictly increasing
column and strictly decreasing row.  The paper shows:

* an antichain of cells has size at most `s + D - 1` (list the
  nonempty columns left to right; the maximum occupied row of each
  column is at most the minimum occupied row of the next, the cells
  in a column number at most its row-range length plus one, and
  summing telescopes);
* partitioning all cells into antichains by longest-chain-ending-here
  length gives a chain of length at least
  `s(D - s + 1)/(s + D - 1) ≥ D/6 ≥ δ/12`.

This file formalizes exactly that lemma.  Cells are pairs
`(column, row)` of naturals with `column < s` and `row < D`
(0-based rows, so the paper's rows `1, …, D` become `0, …, D - 1`).
The antichain bound is proved by induction on the number of
columns, which is the telescoping sum in inductive form: peel off
the last column, whose minimum occupied row `m` bounds the rows of
all earlier columns, so the earlier columns form an antichain in an
`(s - 1) × (m + 1)` grid and the last column has at most `D - m`
cells.  The chain bound peels off the antichain of maximal cells
(the top layer of the longest-chain layering) and extends a chain
in the remainder by a maximal cell above it.

Not formalized: the maximum cut, clone splitting, König's bipartite
edge-coloring, the conflict interpretation of chains, and everything
in §2–§4 of the paper.

No `sorry`, no custom axioms.
-/

namespace PriorityQueueLayouts

/-- `y` lies strictly above `x` in the cell order: strictly larger
column, strictly smaller row.  A chain of cells pairwise related
this way represents pairwise conflicting edges in the paper. -/
def Above (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∧ y.2 < x.2

theorem Above.trans {x y z : ℕ × ℕ} (hxy : Above x y) (hyz : Above y z) :
    Above x z :=
  ⟨lt_trans hxy.1 hyz.1, lt_trans hyz.2 hxy.2⟩

/-- A set of cells is an antichain if no two distinct cells are
comparable.  Equivalently, rows are weakly increasing with the
column: if `x.1 < y.1` then `x.2 ≤ y.2` (otherwise `y` would lie
above `x`).  Cells in one column are always incomparable. -/
def IsAntichain (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.1 < y.1 → x.2 ≤ y.2

/-- A set of cells is a chain if any two distinct cells are
comparable: columns strictly increase exactly when rows strictly
decrease. -/
def IsChain (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    (x.1 < y.1 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.2 < y.2)

/-- **Antichain bound.**  An antichain in an `s × D` grid has at
most `s + D - 1` cells.

Proof (the paper's telescoping sum, by induction on `s`): peel off
the last column.  If it is empty, apply the induction hypothesis
directly.  Otherwise let `m` be its minimum occupied row.  Every
cell in an earlier column has row at most `m` — a larger row would
put the minimum-row last-column cell above it — so the earlier
columns form an antichain in an `(s - 1) × (m + 1)` grid, of size
at most `(s - 1) + (m + 1) - 1 = s + m - 1` by induction.  The last
column occupies distinct rows in `[m, D - 1]`, at most `D - m`
cells.  The total is at most `s + D - 1`: the row ranges telescope. -/
theorem antichain_card_le : ∀ (s D : ℕ) (A : Finset (ℕ × ℕ)),
    IsAntichain A → (∀ x ∈ A, x.1 < s ∧ x.2 < D) →
    A.card ≤ s + D - 1 := by
  intro s
  induction s with
  | zero =>
    intro D A _ hA
    have : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact Nat.not_lt_zero _ (hA x hx).1
    simp [this]
  | succ s ih =>
    intro D A hanti hA
    classical
    -- Split off the last column (column `s`).
    set L := A.filter (fun x => x.1 = s) with hL
    set R := A.filter (fun x => x.1 ≠ s) with hR
    have hcard : A.card = R.card + L.card := by
      rw [hR, hL, add_comm (A.filter (fun x => x.1 ≠ s)).card
        (A.filter (fun x => x.1 = s)).card]
      exact (Finset.card_filter_add_card_filter_not
        (fun x : ℕ × ℕ => x.1 = s)).symm
    by_cases hLempty : L = ∅
    · -- Last column empty: `A` lives in the first `s` columns.
      have hRbound : R.card ≤ s + D - 1 := by
        apply ih D R
        · intro x hx y hy hxy
          exact hanti x (Finset.mem_filter.mp hx).1 y
            (Finset.mem_filter.mp hy).1 hxy
        · intro x hx
          obtain ⟨hxA, hxne⟩ := Finset.mem_filter.mp hx
          have := hA x hxA
          exact ⟨by omega, this.2⟩
      rw [hcard, hLempty] at *
      simp at *
      omega
    · -- Minimum occupied row `m` of the last column.
      obtain ⟨x₀, hx₀L, hx₀min⟩ :=
        Finset.exists_min_image L Prod.snd (Finset.nonempty_of_ne_empty hLempty)
      obtain ⟨hx₀A, hx₀col⟩ := Finset.mem_filter.mp hx₀L
      set m := x₀.2 with hm
      have hmD : m < D := (hA x₀ hx₀A).2
      -- Earlier columns: rows at most `m`, so an antichain in an
      -- `s × (m + 1)` grid.
      have hRbound : R.card ≤ s + (m + 1) - 1 := by
        apply ih (m + 1) R
        · intro x hx y hy hxy
          exact hanti x (Finset.mem_filter.mp hx).1 y
            (Finset.mem_filter.mp hy).1 hxy
        · intro x hx
          obtain ⟨hxA, hxne⟩ := Finset.mem_filter.mp hx
          have hxlt : x.1 < s := by
            have := (hA x hxA).1
            omega
          have hrow : x.2 ≤ m := by
            have h := hanti x hxA x₀ hx₀A (by rw [hx₀col]; exact hxlt)
            exact h
          exact ⟨hxlt, by omega⟩
      -- Last column: distinct rows in `[m, D - 1]`, at most `D - m`.
      have hLbound : L.card ≤ D - m := by
        have hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)) := by
          intro x hx y hy hxy
          obtain ⟨hxA, hxcol⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          obtain ⟨hyA, hycol⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          exact Prod.ext (by rw [hxcol, hycol]) hxy
        have hsub : ∀ x ∈ L, x.2 ∈ Finset.Icc m (D - 1) := by
          intro x hx
          obtain ⟨hxA, -⟩ := Finset.mem_filter.mp hx
          have hmin : m ≤ x.2 := hx₀min x hx
          have hlt : x.2 < D := (hA x hxA).2
          simp only [Finset.mem_Icc]
          omega
        calc L.card ≤ (Finset.Icc m (D - 1)).card :=
              Finset.card_le_card_of_injOn Prod.snd hsub hinj
          _ = D - m := by
              rw [Nat.card_Icc]
              omega
      omega

/-- Every cell of a finite set of cells lies below a maximal cell
(one with no cell of the set strictly above it), provided all
columns are `< s`. -/
theorem exists_maximal_above {s D : ℕ} {M : Finset (ℕ × ℕ)}
    (hM : ∀ x ∈ M, x.1 < s ∧ x.2 < D) {x : ℕ × ℕ} (hx : x ∈ M) :
    ∃ a ∈ M, (∀ y ∈ M, ¬ Above a y) ∧ (a = x ∨ Above x a) := by
  -- Strong induction on `s - x.1`: a cell above `x` has a strictly
  -- larger column, hence a strictly smaller value of `s - ·.1`.
  have key : ∀ k : ℕ, ∀ x ∈ M, s - x.1 = k →
      ∃ a ∈ M, (∀ y ∈ M, ¬ Above a y) ∧ (a = x ∨ Above x a) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      by_cases hmax : ∀ y ∈ M, ¬ Above x y
      · exact ⟨x, hx, hmax, Or.inl rfl⟩
      · push Not at hmax
        obtain ⟨y, hy, hxy⟩ := hmax
        have hlt : s - y.1 < k := by
          have hyb := (hM y hy).1
          have hxy1 := hxy.1
          omega
        obtain ⟨a, haM, hamax, hay⟩ := ih _ hlt y hy rfl
        refine ⟨a, haM, hamax, Or.inr ?_⟩
        rcases hay with rfl | hay
        · exact hxy
        · exact hxy.trans hay
  exact key _ x hx rfl

/-- **Dilworth layering bound.**  Any set `M` of cells in an
`s × D` grid contains a chain `C` with
`|M| ≤ |C| · (s + D - 1)`: peeling off the antichain of maximal
cells (the top layer of the longest-chain-ending-here layering)
leaves a set with a chain one shorter, extended by a maximal cell
above its top. -/
theorem exists_chain_card_mul {s D : ℕ} (M : Finset (ℕ × ℕ))
    (hM : ∀ x ∈ M, x.1 < s ∧ x.2 < D) :
    ∃ C ⊆ M, IsChain C ∧ M.card ≤ C.card * (s + D - 1) := by
  classical
  by_cases hMe : M = ∅
  · exact ⟨∅, by simp [hMe], by simp [IsChain], by simp [hMe]⟩
  · -- The antichain `A` of maximal cells of `M`.
    set A := M.filter (fun a => ∀ y ∈ M, ¬ Above a y) with hA
    have hAsub : A ⊆ M := Finset.filter_subset _ _
    have hAanti : IsAntichain A := by
      intro x hx y hy hxy
      obtain ⟨hxM, hxmax⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyM, -⟩ := Finset.mem_filter.mp hy
      by_contra h
      push Not at h
      exact hxmax y hyM ⟨hxy, h⟩
    have hAbound : A.card ≤ s + D - 1 :=
      antichain_card_le s D A hAanti (fun x hx => hM x (hAsub hx))
    have hAne : A.Nonempty := by
      obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hMe
      obtain ⟨a, haM, hamax, -⟩ := exists_maximal_above hM hx
      exact ⟨a, Finset.mem_filter.mpr ⟨haM, hamax⟩⟩
    -- Peel off `A` and recurse.
    obtain ⟨C', hC'sub, hC'chain, hC'bound⟩ :=
      exists_chain_card_mul (M \ A)
        (fun x hx => hM x (Finset.mem_sdiff.mp hx).1)
    have hcardM : M.card = (M \ A).card + A.card := by
      exact (Finset.card_sdiff_add_card_eq_card hAsub).symm
    by_cases hC'e : C' = ∅
    · -- `M \ A` contributes nothing; a single maximal cell is the chain.
      obtain ⟨a, haA⟩ := hAne
      refine ⟨{a}, by simpa using hAsub haA, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · simp only [Finset.card_singleton, one_mul]
        rw [hC'e] at hC'bound
        simp only [Finset.card_empty, zero_mul] at hC'bound
        omega
    · -- Extend `C'` by a maximal cell above its top cell.
      obtain ⟨t, htC', htmax⟩ := Finset.exists_max_image C' Prod.fst
        (Finset.nonempty_of_ne_empty hC'e)
      have htM : t ∈ M := (Finset.mem_sdiff.mp (hC'sub htC')).1
      have htA : t ∉ A := (Finset.mem_sdiff.mp (hC'sub htC')).2
      have ht_not_max : ¬ ∀ y ∈ M, ¬ Above t y := by
        intro h
        exact htA (Finset.mem_filter.mpr ⟨htM, h⟩)
      push Not at ht_not_max
      obtain ⟨y, hyM, hty⟩ := ht_not_max
      obtain ⟨a, haM, hamax, hay⟩ := exists_maximal_above hM hyM
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨haM, hamax⟩
      have hta : Above t a := by
        rcases hay with rfl | hay
        · exact hty
        · exact hty.trans hay
      have haC' : a ∉ C' := by
        intro ha
        exact (Finset.mem_sdiff.mp (hC'sub ha)).2 haA
      -- Every cell of `C'` lies below `a`.
      have hbelow : ∀ x ∈ C', Above x a := by
        intro x hx
        by_cases hxt : x = t
        · rwa [hxt]
        · have hxle : x.1 ≤ t.1 := htmax x hx
          rcases hC'chain x hx t htC' hxt with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact ⟨lt_trans h1 hta.1, lt_trans hta.2 h2⟩
          · omega
      refine ⟨insert a C', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haM
        · exact (Finset.mem_sdiff.mp (hC'sub hx)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa | hx
        · rcases Finset.mem_insert.mp hy with hya | hy
          · exact absurd (hxa.trans hya.symm) hxy
          · refine Or.inr ?_
            rw [hxa]
            exact hbelow y hy
        · rcases Finset.mem_insert.mp hy with hya | hy
          · refine Or.inl ?_
            rw [hya]
            exact hbelow x hx
          · exact hC'chain x hx y hy hxy
      · rw [Finset.card_insert_of_notMem haC', hcardM]
        have : (C'.card + 1) * (s + D - 1)
            = C'.card * (s + D - 1) + (s + D - 1) := by ring
        omega
termination_by M.card
decreasing_by
  apply Finset.card_lt_card
  exact Finset.sdiff_ssubset hAsub hAne

/-- **The §1 chain bound.**  With `s = ⌈D/2⌉` (encoded as
`D ≤ 2s` and `2s ≤ D + 1`), `D ≥ δ/2` (encoded as `δ ≤ 2D`), and
at least `s(D - s + 1)` marked cells in the `s × D` grid, there is
a chain of length at least
`s(D - s + 1)/(s + D - 1) ≥ D/6 ≥ δ/12`. -/
theorem exists_chain_length_ge {s D δ : ℕ} (hD : 1 ≤ D)
    (hs1 : D ≤ 2 * s) (hs2 : 2 * s ≤ D + 1) (hδ : δ ≤ 2 * D)
    {M : Finset (ℕ × ℕ)} (hM : ∀ x ∈ M, x.1 < s ∧ x.2 < D)
    (hMcard : s * (D - s + 1) ≤ M.card) :
    ∃ C ⊆ M, IsChain C ∧
      ((s * (D - s + 1) : ℕ) : ℚ) / ((s + D - 1 : ℕ) : ℚ) ≤ C.card ∧
      (D : ℚ) / 6 ≤ C.card ∧ (δ : ℚ) / 12 ≤ C.card := by
  obtain ⟨C, hCsub, hCchain, hCbound⟩ := exists_chain_card_mul M hM
  have hs : 1 ≤ s := by omega
  have hsD : s ≤ D := by omega
  have hB : 0 < s + D - 1 := by omega
  -- `s(D - s + 1) ≤ |C| · (s + D - 1)` in naturals, then cast.
  have hnat : s * (D - s + 1) ≤ C.card * (s + D - 1) :=
    le_trans hMcard hCbound
  have hcast : ((s * (D - s + 1) : ℕ) : ℚ)
      ≤ C.card * ((s + D - 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hBq : (0 : ℚ) < ((s + D - 1 : ℕ) : ℚ) := by exact_mod_cast hB
  have hdiv : ((s * (D - s + 1) : ℕ) : ℚ) / ((s + D - 1 : ℕ) : ℚ)
      ≤ C.card := by
    rw [div_le_iff₀ hBq]
    linarith [hcast]
  -- The numerical inequality `s(D - s + 1)/(s + D - 1) ≥ D/6`,
  -- i.e. `6s(D - s + 1) ≥ D(s + D - 1)`, from `s = ⌈D/2⌉`.
  have hnum : (D : ℚ) / 6
      ≤ ((s * (D - s + 1) : ℕ) : ℚ) / ((s + D - 1 : ℕ) : ℚ) := by
    have hcast2 : ((s * (D - s + 1) : ℕ) : ℚ)
        = s * ((D : ℚ) - s + 1) := by
      have : ((D - s + 1 : ℕ) : ℚ) = (D : ℚ) - s + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hsD, Nat.cast_one]
      rw [Nat.cast_mul, this]
    have hcast3 : ((s + D - 1 : ℕ) : ℚ) = (s : ℚ) + D - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + D), Nat.cast_add, Nat.cast_one]
    have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
    have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
    rw [hcast2, hcast3, div_le_div_iff₀ (by norm_num) (by linarith)]
    have h1 : (D : ℚ) ≤ 2 * s := by exact_mod_cast hs1
    have h2 : 2 * (s : ℚ) ≤ D + 1 := by exact_mod_cast hs2
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ 2 * s - D by linarith)
        (show (0 : ℚ) ≤ s by linarith),
      mul_nonneg (show (0 : ℚ) ≤ D + 1 - 2 * s by linarith)
        (show (0 : ℚ) ≤ s by linarith),
      sq_nonneg ((s : ℚ) - D)]
  refine ⟨C, hCsub, hCchain, hdiv, le_trans hnum hdiv, ?_⟩
  have hδq : (δ : ℚ) ≤ 2 * D := by exact_mod_cast hδ
  have := le_trans hnum hdiv
  linarith

end PriorityQueueLayouts
