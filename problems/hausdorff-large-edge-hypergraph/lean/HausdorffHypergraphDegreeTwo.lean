import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# 大边 Hausdorff 超图：每个无限基数上存在且度数最优为二

原文：`problems/hausdorff-large-edge-hypergraph/paper/HausdorffHypergraphDegreeTwo.md`
（MathOverflow 501845，van der Zypen 提问）。

整题覆盖范围（原文全部结论）：
* 主定理：任意无限顶点集 `V`（`|V| = κ`）上有线性 `T₂` 超图，
  共 `κ` 条边、每边大小 `κ`、每点恰在两条边中；
  特别地入射纤维满足 `2 ^ |E_v| = 4 < κ`，无强极限假设。
  构造按原文：`κ × κ` 上的行列网格，经双射转移到 `V`。
* 最优性：边大小 `> 1` 的 `T₂` 超图中每点度数至少为二。

`T₂` 指原文性质：相异两点各在一条边中且两边不交。
线性指相异两边至多交于一点。度数即入射纤维
`E_v = {e ∈ E | v ∈ e}` 的基数。
-/

open Cardinal Set

variable {V : Type}

/-- 原文的 `T₂` 性质：相异两点分别落在两条不交的边中。 -/
def hh_IsT2 (E : Set (Set V)) : Prop :=
  ∀ v w : V, v ≠ w →
    ∃ e ∈ E, ∃ f ∈ E, v ∈ e ∧ w ∈ f ∧ Disjoint e f

/-- 线性：相异两边至多交于一点。 -/
def hh_IsLinear (E : Set (Set V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).Subsingleton

/-- 入射纤维 `E_v`：包含 `v` 的边之集。 -/
def hh_fiber (E : Set (Set V)) (v : V) : Set (Set V) :=
  {e ∈ E | v ∈ e}

/-! ## 最优性：度数至少为二 -/

/-- 边大小 `> 1` 的 `T₂` 超图中，每点落在两条不同的边中。
原文论证：先由 `T₂` 得一条含 `v` 的边 `e₀`；`|e₀| > 1` 给出
`w ∈ e₀`、`w ≠ v`；再对 `v, w` 用 `T₂`，含 `v` 的边不能是 `e₀`，
否则与含 `w` 的边交于 `w`，与不交矛盾。 -/
theorem hh_exists_two_edges [Nontrivial V] {E : Set (Set V)}
    (hT : hh_IsT2 E) (hs : ∀ e ∈ E, 1 < #e) (v : V) :
    ∃ e ∈ hh_fiber E v, ∃ f ∈ hh_fiber E v, e ≠ f := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨e₀, he₀, -, -, hv₀, -, -⟩ := hT v w hw.symm
  obtain ⟨w, hw₀, hwv⟩ : ∃ w ∈ e₀, w ≠ v := by
    by_contra h
    push Not at h
    have hle : #e₀ ≤ 1 := by
      have hinj : Function.Injective (fun _ : e₀ => PUnit.unit) := by
        intro x y _
        exact Subtype.ext ((h x x.2).trans (h y y.2).symm)
      calc #e₀ ≤ #PUnit := Cardinal.mk_le_of_injective hinj
        _ = 1 := by simp
    exact not_lt.mpr hle (hs e₀ he₀)
  obtain ⟨e, he, f, hf, hve, hwf, hd⟩ := hT v w hwv.symm
  exact ⟨e₀, ⟨he₀, hv₀⟩, e, ⟨he, hve⟩, fun h =>
    Set.disjoint_left.mp hd (h ▸ hw₀) hwf⟩

/-- 最优性的基数形式：每点度数 `|E_v| ≥ 2`。 -/
theorem hh_two_le_mk_fiber [Nontrivial V] {E : Set (Set V)}
    (hT : hh_IsT2 E) (hs : ∀ e ∈ E, 1 < #e) (v : V) :
    2 ≤ #(hh_fiber E v) := by
  obtain ⟨e, he, f, hf, hne⟩ := hh_exists_two_edges hT hs v
  have hinj : Function.Injective
      (fun i : Fin 2 => if i = 0 then (⟨e, he⟩ : hh_fiber E v)
        else ⟨f, hf⟩) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]
  calc (2 : Cardinal) = #(Fin 2) := by simp
    _ ≤ #(hh_fiber E v) := Cardinal.mk_le_of_injective hinj

/-! ## 行列网格构造 -/

variable {ι : Type} [Infinite ι]

/-- 行 `R_a = {a} × ι`。 -/
def hh_row (a : ι) : Set (ι × ι) := {a} ×ˢ Set.univ

/-- 列 `C_b = ι × {b}`。 -/
def hh_col (b : ι) : Set (ι × ι) := Set.univ ×ˢ {b}

/-- 网格超图：全部行与全部列。 -/
def hh_grid : Set (Set (ι × ι)) :=
  Set.range hh_row ∪ Set.range hh_col

theorem hh_mem_row {a : ι} {x : ι × ι} : x ∈ hh_row a ↔ x.1 = a := by
  simp [hh_row]

theorem hh_mem_col {b : ι} {x : ι × ι} : x ∈ hh_col b ↔ x.2 = b := by
  simp [hh_col]

theorem hh_row_injective : Function.Injective (hh_row : ι → Set (ι × ι)) := by
  intro a c h
  have hmem : (a, Classical.arbitrary ι) ∈ hh_row c := h ▸ by simp [hh_row]
  simpa [hh_mem_row] using hmem

theorem hh_col_injective : Function.Injective (hh_col : ι → Set (ι × ι)) := by
  intro b d h
  have hmem : (Classical.arbitrary ι, b) ∈ hh_col d := h ▸ by simp [hh_col]
  simpa [hh_mem_col] using hmem

/-- 行不是列：列中含第一坐标异于 `a` 的点。 -/
theorem hh_row_ne_col (a b : ι) : hh_row a ≠ hh_col b := by
  obtain ⟨a', ha'⟩ := exists_ne a
  intro h
  have hmem : (a', b) ∈ hh_row a := h.symm ▸ by simp [hh_col]
  exact ha' (hh_mem_row.mp hmem)

/-- 网格线性：异行不交、异列不交、行列恰交一点。 -/
theorem hh_grid_linear : hh_IsLinear (hh_grid (ι := ι)) := by
  rintro e (⟨a, rfl⟩ | ⟨b, rfl⟩) f (⟨c, rfl⟩ | ⟨d, rfl⟩) hne
  · have hac : a ≠ c := fun h => hne (by rw [h])
    intro x hx y hy
    simp only [mem_inter_iff, hh_mem_row] at hx hy
    exact absurd (hx.1.symm.trans hx.2) hac
  · intro x hx y hy
    simp only [mem_inter_iff, hh_mem_row, hh_mem_col] at hx hy
    exact Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  · intro x hx y hy
    simp only [mem_inter_iff, hh_mem_row, hh_mem_col] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) (hx.1.trans hy.1.symm)
  · have hbd : b ≠ d := fun h => hne (by rw [h])
    intro x hx y hy
    simp only [mem_inter_iff, hh_mem_col] at hx hy
    exact absurd (hx.1.symm.trans hx.2) hbd

/-- 网格是 `T₂` 的：第一坐标不同用两行，否则第二坐标不同用两列。 -/
theorem hh_grid_isT2 : hh_IsT2 (hh_grid (ι := ι)) := by
  intro v w hvw
  by_cases h1 : v.1 = w.1
  · have h2 : v.2 ≠ w.2 := fun h => hvw (Prod.ext h1 h)
    refine ⟨hh_col v.2, Or.inr ⟨v.2, rfl⟩, hh_col w.2, Or.inr ⟨w.2, rfl⟩,
      by simp [hh_mem_col], by simp [hh_mem_col], ?_⟩
    rw [Set.disjoint_left]
    intro x hx hx'
    exact h2 ((hh_mem_col.mp hx).symm.trans (hh_mem_col.mp hx'))
  · refine ⟨hh_row v.1, Or.inl ⟨v.1, rfl⟩, hh_row w.1, Or.inl ⟨w.1, rfl⟩,
      by simp [hh_mem_row], by simp [hh_mem_row], ?_⟩
    rw [Set.disjoint_left]
    intro x hx hx'
    exact h1 ((hh_mem_row.mp hx).symm.trans (hh_mem_row.mp hx'))

/-- 每行每列大小为 `#ι`。 -/
theorem hh_mk_edge {e : Set (ι × ι)} (he : e ∈ hh_grid (ι := ι)) :
    #e = #ι := by
  rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Cardinal.mk_congr
      { toFun := fun x => x.1.2
        invFun := fun y => ⟨(a, y), by simp [hh_row]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ =>
          Subtype.ext (Prod.ext (hh_mem_row.mp hx).symm rfl)
        right_inv := fun _ => rfl }
  · exact Cardinal.mk_congr
      { toFun := fun x => x.1.1
        invFun := fun y => ⟨(y, b), by simp [hh_col]⟩
        left_inv := fun ⟨⟨x₁, x₂⟩, hx⟩ =>
          Subtype.ext (Prod.ext rfl (hh_mem_col.mp hx).symm)
        right_inv := fun _ => rfl }

/-- 网格恰有 `#ι` 条边：`ι ⊕ ι` 满射到边集给出 `≤`，
行给出单射给出 `≥`，且 `#ι + #ι = #ι`。 -/
theorem hh_mk_grid : #(hh_grid (ι := ι)) = #ι := by
  have hι : ℵ₀ ≤ #ι := Cardinal.aleph0_le_mk_iff.mpr inferInstance
  have hsum : #(ι ⊕ ι) = #ι := by
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_eq_left hι le_rfl
  apply le_antisymm
  · have hsurj : Function.Surjective
        (Sum.elim (fun a => (⟨hh_row a, Or.inl ⟨a, rfl⟩⟩ : hh_grid (ι := ι)))
          (fun b => ⟨hh_col b, Or.inr ⟨b, rfl⟩⟩)) := by
      rintro ⟨e, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
    calc #(hh_grid (ι := ι)) ≤ #(ι ⊕ ι) :=
          Cardinal.mk_le_of_surjective hsurj
      _ = #ι := hsum
  · have hinj : Function.Injective
        (fun a => (⟨hh_row a, Or.inl ⟨a, rfl⟩⟩ : hh_grid (ι := ι))) :=
      fun a c h => hh_row_injective (Subtype.mk.injEq .. |>.mp h)
    exact Cardinal.mk_le_of_injective hinj

/-- 每点恰在两条边中：其行与其列。 -/
theorem hh_fiber_eq (v : ι × ι) :
    hh_fiber (hh_grid (ι := ι)) v = {hh_row v.1, hh_col v.2} := by
  ext e
  constructor
  · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), hv⟩
    · simp [hh_mem_row.mp hv]
    · simp [hh_mem_col.mp hv]
  · intro he
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact ⟨Or.inl ⟨v.1, rfl⟩, by simp [hh_mem_row]⟩
    · exact ⟨Or.inr ⟨v.2, rfl⟩, by simp [hh_mem_col]⟩

/-! ## 转移到任意无限顶点集 -/

/-- **主定理**：任意无限顶点集 `V` 上有线性 `T₂` 超图，
共 `#V` 条边、每边大小 `#V`、每点恰在两条边中，
且 `2 ^ |E_v| < #V`。

按原文：`|V × V| = |V|` 给出双射 `φ : V ≃ V × V`，
把网格边经 `φ` 拉回 `V`。 -/
theorem hh_main [Infinite V] :
    ∃ E : Set (Set V),
      hh_IsLinear E ∧ hh_IsT2 E ∧
      #E = #V ∧
      (∀ e ∈ E, #e = #V) ∧
      (∀ v, (hh_fiber E v).encard = 2) ∧
      (∀ v, (2 : Cardinal) ^ #(hh_fiber E v) < #V) := by
  have hV : ℵ₀ ≤ #V := Cardinal.aleph0_le_mk_iff.mpr inferInstance
  have hprod : #(V × V) = #V := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact Cardinal.mul_eq_left hV le_rfl (Cardinal.mk_ne_zero V)
  obtain ⟨φ⟩ : Nonempty (V ≃ V × V) :=
    Cardinal.eq.mp hprod.symm
  -- 拉回的边集
  set E : Set (Set V) := (fun e => φ ⁻¹' e) '' hh_grid with hE
  have hpre_inj : Function.Injective (fun e : Set (V × V) => φ ⁻¹' e) := by
    intro e f h
    ext x
    obtain ⟨v, rfl⟩ := φ.surjective x
    exact Set.ext_iff.mp h v
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 线性：拉回的交含于网格交的拉回
    rintro e ⟨e₀, he₀, rfl⟩ f ⟨f₀, hf₀, rfl⟩ hne x hx y hy
    have hne₀ : e₀ ≠ f₀ := fun h => hne (by rw [h])
    have hxy : φ x = φ y :=
      hh_grid_linear e₀ he₀ f₀ hf₀ hne₀ ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
    exact φ.injective hxy
  · -- T₂：对 φ v, φ w 用网格的 T₂ 再拉回
    intro v w hvw
    obtain ⟨e₀, he₀, f₀, hf₀, hv, hw, hd⟩ :=
      hh_grid_isT2 (φ v) (φ w) (fun h => hvw (φ.injective h))
    exact ⟨φ ⁻¹' e₀, ⟨e₀, he₀, rfl⟩, φ ⁻¹' f₀, ⟨f₀, hf₀, rfl⟩,
      hv, hw, hd.preimage φ⟩
  · -- 边数：拉回单射，像的基数即网格边数
    rw [hE, Cardinal.mk_image_eq hpre_inj, hh_mk_grid]
  · -- 每边大小：等价映射的原像基数不变
    rintro e ⟨e₀, he₀, rfl⟩
    rw [Cardinal.mk_preimage_equiv, hh_mk_edge he₀]
  · -- 纤维恰两条边：纤维即网格纤维的拉回像
    intro v
    have hfib : hh_fiber E v =
        (fun e => φ ⁻¹' e) '' hh_fiber hh_grid (φ v) := by
      ext e
      constructor
      · rintro ⟨⟨e₀, he₀, rfl⟩, hv⟩
        exact ⟨e₀, ⟨he₀, hv⟩, rfl⟩
      · rintro ⟨e₀, ⟨he₀, hv⟩, rfl⟩
        exact ⟨⟨e₀, he₀, rfl⟩, hv⟩
    rw [hfib, hh_fiber_eq, Set.image_pair]
    exact Set.encard_pair
      (fun h => hh_row_ne_col (φ v).1 (φ v).2 (hpre_inj h))
  · -- 2 ^ |E_v| = 4 < ℵ₀ ≤ #V
    intro v
    have hfib : #(hh_fiber E v) = 2 := by
      have hfib' : hh_fiber E v =
          {φ ⁻¹' hh_row (φ v).1, φ ⁻¹' hh_col (φ v).2} := by
        ext e
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hv⟩
          have : e₀ ∈ hh_fiber hh_grid (φ v) := ⟨he₀, hv⟩
          rw [hh_fiber_eq] at this
          simp only [mem_insert_iff, mem_singleton_iff] at this
          rcases this with rfl | rfl <;> simp
        · intro he
          simp only [mem_insert_iff, mem_singleton_iff] at he
          rcases he with rfl | rfl
          · exact ⟨⟨hh_row (φ v).1, Or.inl ⟨(φ v).1, rfl⟩, rfl⟩,
              by simp [hh_mem_row]⟩
          · exact ⟨⟨hh_col (φ v).2, Or.inr ⟨(φ v).2, rfl⟩, rfl⟩,
              by simp [hh_mem_col]⟩
      have hne : φ ⁻¹' hh_row (φ v).1 ≠ φ ⁻¹' hh_col (φ v).2 :=
        fun h => hh_row_ne_col (φ v).1 (φ v).2 (hpre_inj h)
      rw [hfib', Cardinal.mk_insert (by simp [hne]), Cardinal.mk_singleton]
      norm_num
    rw [hfib]
    calc (2 : Cardinal) ^ (2 : Cardinal) = 4 := by
            rw [show (2 : Cardinal) = ((2 : ℕ) : Cardinal) by norm_num,
              Cardinal.power_natCast]
            norm_num
      _ < ℵ₀ := by simp
      _ ≤ #V := hV
