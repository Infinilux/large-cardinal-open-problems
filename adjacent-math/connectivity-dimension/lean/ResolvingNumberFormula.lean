/-
Abstract matrix version of the last section ("Maximally locally connected
graphs") of `DimensionTwoBlockClassification.md` in the connectivity-dimension
unit of Infinilux/xiaoti-kuangzuo.

Scope: only the formula for the minimum size of a resolving set when the
pairwise connectivity matrix is `κ(x, y) = min (d x) (d y)` for `x ≠ y`,
where `d : V → ℕ` is an abstract "degree" function on a finite vertex set
with at least two vertices.  If `t` is the number of distinct values of `d`
and the top value is attained `m_top` times, the minimum resolving-set size
is `|V| - t + 1` when `m_top = 1`, and `|V| - t` otherwise.

The graph-theoretic hypotheses of the paper (connectedness, maximal local
connectivity `κ(x, y) = min (d x) (d y)`, the block classification, and the
disconnected reduction) are not formalized; this file proves the resulting
combinatorial statement about the matrix alone.

Convention: the coordinate of a vertex `x` at a landmark `s` is `none` when
`x = s` (a landmark distinguishes itself, as with the zero coordinate in
metric dimension) and `some (min (d x) (d s))` otherwise.  The paper's twin
argument uses exactly this: two distinct vertices of equal degree can only
be separated by a landmark equal to one of them.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

namespace ConnectivityDimension

variable {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)

/-- Coordinate of `x` at landmark `s` in the abstract connectivity matrix:
`none` for `x = s`, else `some (min (d x) (d s))`. -/
def coord (x s : V) : Option ℕ :=
  if x = s then none else some (min (d x) (d s))

/-- `S` is resolving if the coordinate vectors at landmarks in `S`
distinguish all vertices. -/
def IsResolving (S : Finset V) : Prop :=
  ∀ x y : V, (∀ s ∈ S, coord d x s = coord d y s) → x = y

/-- The set of values taken by `d`. -/
def values : Finset ℕ := Finset.univ.image d

/-- `t`, the number of distinct values of `d`. -/
def numValues : ℕ := (values d).card

/-- The top value of `d`. -/
def topValue : ℕ := Finset.univ.sup d

/-- The fiber of the top value; its cardinality is the paper's `m_top`. -/
def topFiber : Finset V := Finset.univ.filter (fun x => d x = topValue d)

/-- The formula `|V| - t + [m_top = 1]`. -/
def formula : ℕ :=
  Fintype.card V - numValues d + (if (topFiber d).card = 1 then 1 else 0)

theorem mem_values {a : ℕ} : a ∈ values d ↔ ∃ x, d x = a := by
  simp [values]

theorem le_topValue (x : V) : d x ≤ topValue d :=
  Finset.le_sup (Finset.mem_univ x)

theorem topValue_mem_values [Nonempty V] : topValue d ∈ values d := by
  obtain ⟨x0, -, hx0⟩ :=
    Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  rw [mem_values]
  refine ⟨x0, le_antisymm (le_topValue d x0) ?_⟩
  exact Finset.sup_le fun y _ => hx0 y (Finset.mem_univ y)

theorem topFiber_nonempty [Nonempty V] : (topFiber d).Nonempty := by
  obtain ⟨x, hx⟩ := (mem_values d).mp (topValue_mem_values d)
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

theorem numValues_le_card : numValues d ≤ Fintype.card V := by
  unfold numValues values
  calc (Finset.univ.image d).card ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card V := Finset.card_univ

/-- Lower bound: every resolving set has size at least the formula.
Each value class misses at most one vertex (equal-degree twins), and if
the top class is a singleton one extra landmark is forced. -/
theorem formula_le_card_of_isResolving (hV : 2 ≤ Fintype.card V)
    {S : Finset V} (hS : IsResolving d S) : formula d ≤ S.card := by
  haveI : Nonempty V := by
    rw [← Fintype.card_pos_iff]; omega
  -- `d` is injective on the omitted vertices: two omitted vertices of
  -- equal degree have identical coordinates at every landmark.
  have hinj : Set.InjOn d (↑(Finset.univ \ S) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
      true_and, Finset.mem_coe] at hx hy
    apply hS
    intro s hs
    have hxs : x ≠ s := fun h => hx (h ▸ hs)
    have hys : y ≠ s := fun h => hy (h ▸ hs)
    simp [coord, hxs, hys, hxy]
  have homit : (Finset.univ \ S).card ≤ numValues d := by
    have h1 : ((Finset.univ \ S).image d).card = (Finset.univ \ S).card :=
      Finset.card_image_of_injOn hinj
    have h2 : (Finset.univ \ S).image d ⊆ values d := by
      intro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact (mem_values d).mpr ⟨x, rfl⟩
    have h3 := Finset.card_le_card h2
    unfold numValues
    omega
  have hScard : S.card = Fintype.card V - (Finset.univ \ S).card := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    rw [Finset.card_univ] at h
    have hle : (Finset.univ \ S).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hSle : S.card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have ht : numValues d ≤ Fintype.card V := numValues_le_card d
  by_cases htop : (topFiber d).card = 1
  · -- Top class a singleton: `|S| = |V| - t` is impossible.
    rw [formula, if_pos htop]
    suffices h : S.card ≠ Fintype.card V - numValues d by omega
    intro hSeq
    have homit_eq : (Finset.univ \ S).card = numValues d := by omega
    -- The omitted vertices meet every value class.
    have himg : (Finset.univ \ S).image d = values d := by
      apply Finset.eq_of_subset_of_card_le _ _
      · intro a ha
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
        exact (mem_values d).mpr ⟨x, rfl⟩
      · rw [Finset.card_image_of_injOn hinj, homit_eq]
        rfl
    obtain ⟨vstar, hvstar⟩ := Finset.card_eq_one.mp htop
    have hvstar_top : d vstar = topValue d := by
      have : vstar ∈ topFiber d := by rw [hvstar]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    -- There are at least two distinct values, else the top fiber is all
    -- of `V`, contradicting that it is a singleton and `|V| ≥ 2`.
    have ht2 : 2 ≤ numValues d := by
      by_contra hlt
      push Not at hlt
      have hall : ∀ x, d x = topValue d := by
        intro x
        by_contra hx
        have hsub : ({topValue d, d x} : Finset ℕ) ⊆ values d := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact topValue_mem_values d
          · exact (mem_values d).mpr ⟨x, rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hx)] at hcard
        unfold numValues at hlt
        omega
      have : topFiber d = Finset.univ := by
        ext x
        simp [topFiber, hall x]
      rw [this, Finset.card_univ] at htop
      omega
    -- Second-highest value `M2` and an omitted vertex `u` attaining it.
    have hM2ne : ((values d).erase (topValue d)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (topValue_mem_values d)]
      unfold numValues at ht2
      omega
    set M2 := ((values d).erase (topValue d)).max' hM2ne with hM2def
    have hM2mem : M2 ∈ values d :=
      Finset.mem_of_mem_erase (Finset.max'_mem _ hM2ne)
    have hM2lt : M2 < topValue d := by
      have h1 : M2 ≠ topValue d :=
        (Finset.mem_erase.mp (Finset.max'_mem _ hM2ne)).1
      obtain ⟨x, hx⟩ := (mem_values d).mp hM2mem
      have h2 : M2 ≤ topValue d := hx ▸ le_topValue d x
      omega
    obtain ⟨u, hu_omit, hu⟩ : ∃ u ∈ Finset.univ \ S, d u = M2 := by
      have : M2 ∈ (Finset.univ \ S).image d := himg ▸ hM2mem
      obtain ⟨u, hu, hdu⟩ := Finset.mem_image.mp this
      exact ⟨u, hu, hdu⟩
    have huS : u ∉ S := (Finset.mem_sdiff.mp hu_omit).2
    have hne : vstar ≠ u := by
      intro h
      rw [h, hu] at hvstar_top
      omega
    -- Every landmark has degree at most `M2`, so `vstar` and `u` have
    -- identical coordinates everywhere on `S`: contradiction.
    apply hne
    apply hS
    intro s hs
    have hds : d s ≤ M2 := by
      have hmem : d s ∈ values d := (mem_values d).mpr ⟨s, rfl⟩
      have hne_top : d s ≠ topValue d := by
        intro h
        have hs_top : s ∈ topFiber d :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩
        rw [hvstar] at hs_top
        have : s = vstar := Finset.mem_singleton.mp hs_top
        -- `vstar` is omitted (it attains the top value, and omitted
        -- vertices meet every class; but more directly the omitted set
        -- contains the unique top vertex since `u ≠ vstar` argument
        -- needs `vstar ∉ S`, shown next).
        -- If `vstar ∈ S`, then no omitted vertex has the top value,
        -- contradicting `himg`.
        have hvstar_notS : vstar ∉ S := by
          intro hvS
          have htop_omit : topValue d ∈ (Finset.univ \ S).image d :=
            himg ▸ topValue_mem_values d
          obtain ⟨x, hx_omit, hx⟩ := Finset.mem_image.mp htop_omit
          have hx_top : x ∈ topFiber d :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hvstar] at hx_top
          have hx_eq : x = vstar := Finset.mem_singleton.mp hx_top
          exact (Finset.mem_sdiff.mp hx_omit).2 (hx_eq ▸ hvS)
        exact hvstar_notS (this ▸ hs)
      exact Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hne_top, hmem⟩)
    have hvstar_s : vstar ≠ s := by
      intro h
      rw [← h, hvstar_top] at hds
      omega
    have hu_s : u ≠ s := fun h => huS (h ▸ hs)
    simp [coord, hvstar_s, hu_s, hvstar_top, hu,
      min_eq_right (le_trans hds (le_of_lt hM2lt)), min_eq_right hds]
  · rw [formula, if_neg htop]
    omega

/-- Upper bound: omitting one vertex per value class (and keeping the
unique top vertex, if there is one) gives a resolving set of formula size.
The chosen top landmark separates omitted vertices by their degrees. -/
theorem exists_isResolving_card_eq_formula (hV : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, IsResolving d S ∧ S.card = formula d := by
  haveI : Nonempty V := by
    rw [← Fintype.card_pos_iff]; omega
  -- Choose one representative per value; `O` is the omitted set.
  have hrep : ∀ a, ∃ v, a ∈ values d → d v = a := by
    intro a
    by_cases ha : a ∈ values d
    · obtain ⟨v, hv⟩ := (mem_values d).mp ha
      exact ⟨v, fun _ => hv⟩
    · exact ⟨Classical.arbitrary V, fun h => absurd h ha⟩
  choose r hr using hrep
  set O := (values d).image r with hOdef
  have hOcard : O.card = numValues d := by
    rw [hOdef, Finset.card_image_of_injOn]
    · rfl
    · intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      have := congrArg d hab
      rw [hr a ha, hr b hb] at this
      exact this
  -- Distinct omitted vertices have distinct degrees.
  have hOinj : ∀ x ∈ O, ∀ y ∈ O, d x = d y → x = y := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [hr a ha, hr b hb] at hxy
    rw [hxy]
  have ht : numValues d ≤ Fintype.card V := numValues_le_card d
  -- In both cases we produce an omitted set `O'` ⊆ `O` and a top landmark
  -- `w ∉ O'`; the resolving set is `univ \ O'`.
  by_cases htop : (topFiber d).card = 1
  · obtain ⟨vstar, hvstar⟩ := Finset.card_eq_one.mp htop
    have hvstar_top : d vstar = topValue d := by
      have : vstar ∈ topFiber d := by rw [hvstar]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    have hvstar_O : vstar ∈ O := by
      have hrM : r (topValue d) = vstar := by
        have h1 : d (r (topValue d)) = topValue d :=
          hr _ (topValue_mem_values d)
        have h2 : r (topValue d) ∈ topFiber d :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [hvstar] at h2
        exact Finset.mem_singleton.mp h2
      rw [← hrM]
      exact Finset.mem_image.mpr ⟨topValue d, topValue_mem_values d, rfl⟩
    refine ⟨Finset.univ \ O.erase vstar, ?_, ?_⟩
    · -- Resolving: landmarks distinguish themselves; omitted vertices
      -- are separated by the top landmark `vstar`.
      intro x y hcoord
      by_cases hx : x ∈ Finset.univ \ O.erase vstar
      · by_contra hxy
        have h := hcoord x hx
        simp [coord, Ne.symm hxy] at h
      · by_cases hy : y ∈ Finset.univ \ O.erase vstar
        · by_contra hxy
          have h := hcoord y hy
          simp [coord, hxy] at h
        · have hxO : x ∈ O := by
            by_contra hxO
            exact hx (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ x, fun h => hxO (Finset.mem_of_mem_erase h)⟩)
          have hyO : y ∈ O := by
            by_contra hyO
            exact hy (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ y, fun h => hyO (Finset.mem_of_mem_erase h)⟩)
          have hw : vstar ∈ Finset.univ \ O.erase vstar :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ vstar,
              by simp⟩
          have h := hcoord vstar hw
          have hxv : x ≠ vstar := by
            intro h
            apply hx
            rw [h]
            exact hw
          have hyv : y ≠ vstar := by
            intro h
            apply hy
            rw [h]
            exact hw
          simp only [coord, if_neg hxv, if_neg hyv, hvstar_top,
            min_eq_left (le_topValue d x), min_eq_left (le_topValue d y),
            Option.some.injEq] at h
          exact hOinj x hxO y hyO h
    · have h1 : (O.erase vstar).card = numValues d - 1 := by
        rw [Finset.card_erase_of_mem hvstar_O, hOcard]
      have h2 := Finset.card_sdiff_of_subset (Finset.subset_univ (O.erase vstar))
      rw [Finset.card_univ] at h2
      have ht1 : 1 ≤ numValues d :=
        Finset.card_pos.mpr ⟨topValue d, topValue_mem_values d⟩
      rw [formula, if_pos htop]
      omega
  · -- Top fiber has at least two vertices, so some top vertex `w` is not
    -- the chosen representative and can serve as the top landmark.
    have htop2 : 2 ≤ (topFiber d).card := by
      have hpos : 0 < (topFiber d).card :=
        Finset.card_pos.mpr (topFiber_nonempty d)
      omega
    obtain ⟨w, hw_top, hw_O⟩ : ∃ w ∈ topFiber d, w ∉ O := by
      by_contra hcon
      push Not at hcon
      have hsub : topFiber d ⊆ {r (topValue d)} := by
        intro s hs
        have hsO := hcon s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsO
        have hds : d (r a) = topValue d := (Finset.mem_filter.mp hs).2
        rw [hr a ha] at hds
        rw [hds]
        exact Finset.mem_singleton_self _
      have := Finset.card_le_card hsub
      simp at this
      omega
    have hw : d w = topValue d := (Finset.mem_filter.mp hw_top).2
    refine ⟨Finset.univ \ O, ?_, ?_⟩
    · intro x y hcoord
      by_cases hx : x ∈ Finset.univ \ O
      · by_contra hxy
        have h := hcoord x hx
        simp [coord, Ne.symm hxy] at h
      · by_cases hy : y ∈ Finset.univ \ O
        · by_contra hxy
          have h := hcoord y hy
          simp [coord, hxy] at h
        · have hxO : x ∈ O := by
            by_contra hxO
            exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxO⟩)
          have hyO : y ∈ O := by
            by_contra hyO
            exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyO⟩)
          have hwS : w ∈ Finset.univ \ O :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_O⟩
          have h := hcoord w hwS
          have hxw : x ≠ w := fun h => hw_O (h ▸ hxO)
          have hyw : y ≠ w := fun h => hw_O (h ▸ hyO)
          simp only [coord, if_neg hxw, if_neg hyw, hw,
            min_eq_left (le_topValue d x), min_eq_left (le_topValue d y),
            Option.some.injEq] at h
          exact hOinj x hxO y hyO h
    · have h2 := Finset.card_sdiff_of_subset (Finset.subset_univ O)
      rw [Finset.card_univ, hOcard] at h2
      rw [formula, if_neg htop]
      omega

/-- Main theorem: the minimum size of a resolving set for the matrix
`κ(x, y) = min (d x) (d y)` (`x ≠ y`) is `|V| - t + [m_top = 1]`,
where `t` is the number of distinct values of `d` and `m_top` is the
multiplicity of its largest value. -/
theorem exists_isResolving_and_forall_le (hV : 2 ≤ Fintype.card V) :
    (∃ S : Finset V, IsResolving d S ∧ S.card = formula d) ∧
    ∀ S : Finset V, IsResolving d S → formula d ≤ S.card :=
  ⟨exists_isResolving_card_eq_formula d hV,
   fun _ hS => formula_le_card_of_isResolving d hV hS⟩

end ConnectivityDimension
