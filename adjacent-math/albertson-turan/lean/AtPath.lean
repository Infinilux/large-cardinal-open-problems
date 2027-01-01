import AtMp
import AtTemplate
import Mathlib.Tactic

noncomputable section
attribute [local instance] Classical.propDecidable

namespace AlbertsonTuran

variable {n : ℕ}

/-! ## 取点与邻接、度的辅助 -/

/-- 色类至少两点时取两不同点。 -/
private theorem at_two_part {c : Fin n → Fin 3} {i : Fin 3} (h : 2 ≤ psize c i) :
    ∃ u v, c u = i ∧ c v = i ∧ u ≠ v := by
  have h' : 1 < (part c i).card := h
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h'
  exact ⟨u, v, mem_part.mp hu, mem_part.mp hv, huv⟩

/-- 色类至少两点时取异于给定点的一点。 -/
private theorem at_one_part_ne {c : Fin n → Fin 3} {i : Fin 3} (h : 2 ≤ psize c i)
    (x : Fin n) : ∃ u, c u = i ∧ u ≠ x := by
  obtain ⟨u, v, hu, hv, huv⟩ := at_two_part h
  by_cases hx : u = x
  · exact ⟨v, hv, fun he => huv (hx.trans he.symm)⟩
  · exact ⟨u, hu, hx⟩

/-- 色类大小至少 `t + 1 ≥ 3`、且 `i` 是端点 `x` 的颜色时，
取两点避开两端点（另一端点颜色不同，自动避开）。 -/
private theorem at_two_avoid_endpoint {c : Fin n → Fin 3} {x y : Fin n} {i : Fin 3}
    {t : ℕ} (ht : 2 ≤ t) (h : t + 1 ≤ psize c i) (hix : i = c x) (hxy : c x ≠ c y) :
    ∃ u v, c u = i ∧ c v = i ∧ u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hcard : 1 < (part c i \ {x}).card := by
    rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr (mem_part.mpr hix.symm)), Finset.card_singleton]
    have h' : t + 1 ≤ (part c i).card := h
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu hv
  have hcu : c u = i := mem_part.mp hu.1
  have hcv : c v = i := mem_part.mp hv.1
  refine ⟨u, v, hcu, hcv, huv, hu.2, ?_, hv.2, ?_⟩ <;> intro he
  · exact hxy (by rw [← hix, ← hcu, he])
  · exact hxy (by rw [← hix, ← hcv, he])

/-- 色类大小至少 `t + 1`（`t ≥ 2`）时取两点避开删边两端点：
至多一个端点在此色类中。 -/
private theorem at_two_part_avoid {c : Fin n → Fin 3} {x y : Fin n} (hxy : c x ≠ c y)
    {i : Fin 3} {t : ℕ} (ht : 2 ≤ t) (h : t + 1 ≤ psize c i) :
    ∃ u v, c u = i ∧ c v = i ∧ u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  by_cases hix : i = c x
  · exact at_two_avoid_endpoint ht h hix hxy
  · by_cases hiy : i = c y
    · obtain ⟨u, v, hu, hv, huv, hux, huy, hvx, hvy⟩ :=
        at_two_avoid_endpoint ht h hiy (Ne.symm hxy)
      exact ⟨u, v, hu, hv, huv, huy, hux, hvy, hvx⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := at_two_part (c := c) (i := i) (by omega)
      refine ⟨u, v, hu, hv, huv, ?_, ?_, ?_, ?_⟩ <;> intro he
      · exact hix (by rw [← hu, he])
      · exact hiy (by rw [← hu, he])
      · exact hix (by rw [← hv, he])
      · exact hiy (by rw [← hv, he])

/-- 由颜色值推出颜色不同。 -/
private theorem at_color_ne {c : Fin n → Fin 3} {u v : Fin n} {i j : Fin 3}
    (hu : c u = i) (hv : c v = j) (hij : i ≠ j) : c u ≠ c v := by
  rw [hu, hv]; exact hij

/-- 由颜色值推出顶点不同。 -/
private theorem at_ne_of_color {c : Fin n → Fin 3} {u v : Fin n} {i j : Fin 3}
    (hu : c u = i) (hv : c v = j) (hij : i ≠ j) : u ≠ v :=
  fun he => hij (by rw [← hu, he, hv])

/-- 删边图中：颜色不同且一端不是删边端点，则相邻。 -/
private theorem at_adj_del {c : Fin n → Fin 3} {x y u v : Fin n} (hcol : c u ≠ c v)
    (hunt : (u ≠ x ∧ u ≠ y) ∨ (v ≠ x ∧ v ≠ y)) : (triGraphDel c x y).Adj u v := by
  refine ⟨hcol, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hunt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- 删边图的度公式（合并形式）。 -/
private theorem at_deg_del_add {c : Fin n → Fin 3} {x y : Fin n} (hxy : c x ≠ c y)
    (v : Fin n) :
    (triGraphDel c x y).degree v
      + (psize c (c v) + (if v = x ∨ v = y then 1 else 0)) = n := by
  have h := degree_triGraphDel_add hxy v
  omega

/-! ## 1. 等大色类间的常度路 -/

theorem four_le_mp_triGraph_of_eq {c : Fin n → Fin 3} {i j : Fin 3} (hij : i ≠ j)
    (hsize : psize c i = psize c j) (h2 : 2 ≤ psize c i) :
    4 ≤ mp (triGraph c) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := at_two_part (c := c) (i := i) h2
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := at_two_part (c := c) (i := j) (by omega)
  have hd : ∀ v : Fin n, ∀ k : Fin 3, c v = k →
      (triGraph c).degree v + psize c k = n := by
    intro v k hv
    have h := degree_triGraph_add c v
    rwa [hv] at h
  have hd₁ := hd a₁ i ha₁
  have hd₂ := hd b₁ j hb₁
  have hd₃ := hd a₂ i ha₂
  have hd₄ := hd b₂ j hb₂
  apply four_le_mp (v₀ := a₁) (v₁ := b₁) (v₂ := a₂) (v₃ := b₂)
  · exact ⟨at_color_ne ha₁ hb₁ hij, at_color_ne hb₁ ha₂ (Ne.symm hij),
      at_color_ne ha₂ hb₂ hij⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  · exact Or.inl ⟨by omega, by omega, by omega⟩

/-! ## 2. 平衡 `t, t, t+1` 删一边 -/

/-- 删边在两小色类间：端点与大色类同度，交替取四点。 -/
private theorem at_del_small_small {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} {p q r : Fin 3} (hxy : c x ≠ c y) (hcx : c x = p) (hcy : c y = q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : psize c p = t) (hq : psize c q = t) (hr : psize c r = t + 1) :
    4 ≤ mp (triGraphDel c x y) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := at_two_part (c := c) (i := r) (by rw [hr]; omega)
  have hb₁x : b₁ ≠ x := at_ne_of_color hb₁ hcx (Ne.symm hpr)
  have hb₁y : b₁ ≠ y := at_ne_of_color hb₁ hcy (Ne.symm hqr)
  have hb₂x : b₂ ≠ x := at_ne_of_color hb₂ hcx (Ne.symm hpr)
  have hb₂y : b₂ ≠ y := at_ne_of_color hb₂ hcy (Ne.symm hqr)
  have hd₀ : (triGraphDel c x y).degree x + (t + 1) = n := by
    have h := at_deg_del_add hxy x
    rw [hcx, hp, if_pos (Or.inl rfl)] at h
    omega
  have hd₁ : (triGraphDel c x y).degree b₁ + (t + 1) = n := by
    have h := at_deg_del_add hxy b₁
    rw [hb₁, hr, if_neg (by simp [hb₁x, hb₁y])] at h
    omega
  have hd₂ : (triGraphDel c x y).degree y + (t + 1) = n := by
    have h := at_deg_del_add hxy y
    rw [hcy, hq, if_pos (Or.inr rfl)] at h
    omega
  have hd₃ : (triGraphDel c x y).degree b₂ + (t + 1) = n := by
    have h := at_deg_del_add hxy b₂
    rw [hb₂, hr, if_neg (by simp [hb₂x, hb₂y])] at h
    omega
  apply four_le_mp (v₀ := x) (v₁ := b₁) (v₂ := y) (v₃ := b₂)
  · exact ⟨at_adj_del (at_color_ne hcx hb₁ hpr) (Or.inr ⟨hb₁x, hb₁y⟩),
      at_adj_del (at_color_ne hb₁ hcy (Ne.symm hqr)) (Or.inl ⟨hb₁x, hb₁y⟩),
      at_adj_del (at_color_ne hcy hb₂ hqr) (Or.inr ⟨hb₂x, hb₂y⟩)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  · exact Or.inl ⟨by omega, by omega, by omega⟩

/-- 删边在小、大色类间：`x, b, y', b'` 度为 `2t, 2t+1, 2t+1, 2t+1`
（此处只用度公式的相对形式）。 -/
private theorem at_del_small_big {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} {p q r : Fin 3} (hxy : c x ≠ c y) (hcx : c x = p) (hcy : c y = r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : psize c p = t) (hq : psize c q = t) :
    4 ≤ mp (triGraphDel c x y) := by
  obtain ⟨a, ha, hax⟩ := at_one_part_ne (c := c) (i := p) (by rw [hp]; omega) x
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := at_two_part (c := c) (i := q) (by rw [hq]; omega)
  have hay : a ≠ y := at_ne_of_color ha hcy hpr
  have hb₁x : b₁ ≠ x := at_ne_of_color hb₁ hcx (Ne.symm hpq)
  have hb₁y : b₁ ≠ y := at_ne_of_color hb₁ hcy hqr
  have hb₂x : b₂ ≠ x := at_ne_of_color hb₂ hcx (Ne.symm hpq)
  have hb₂y : b₂ ≠ y := at_ne_of_color hb₂ hcy hqr
  have hd₀ : (triGraphDel c x y).degree x + (t + 1) = n := by
    have h := at_deg_del_add hxy x
    rw [hcx, hp, if_pos (Or.inl rfl)] at h
    omega
  have hd₁ : (triGraphDel c x y).degree b₁ + t = n := by
    have h := at_deg_del_add hxy b₁
    rw [hb₁, hq, if_neg (by simp [hb₁x, hb₁y])] at h
    omega
  have hd₂ : (triGraphDel c x y).degree a + t = n := by
    have h := at_deg_del_add hxy a
    rw [ha, hp, if_neg (by simp [hax, hay])] at h
    omega
  have hd₃ : (triGraphDel c x y).degree b₂ + t = n := by
    have h := at_deg_del_add hxy b₂
    rw [hb₂, hq, if_neg (by simp [hb₂x, hb₂y])] at h
    omega
  apply four_le_mp (v₀ := x) (v₁ := b₁) (v₂ := a) (v₃ := b₂)
  · exact ⟨at_adj_del (at_color_ne hcx hb₁ hpq) (Or.inr ⟨hb₁x, hb₁y⟩),
      at_adj_del (at_color_ne hb₁ ha (Ne.symm hpq)) (Or.inl ⟨hb₁x, hb₁y⟩),
      at_adj_del (at_color_ne ha hb₂ hpq) (Or.inl ⟨hax, hay⟩)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  · exact Or.inl ⟨by omega, by omega, by omega⟩

/-- 删边模板对端点顺序对称。 -/
private theorem at_del_swap {c : Fin n → Fin 3} {x y : Fin n} :
    triGraphDel c x y = triGraphDel c y x := by
  ext u v
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by tauto⟩

/-- 两小色类 `p, q`、大色类 `r` 的平衡删边情形。 -/
private theorem at_balanced_one {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} (hxy : c x ≠ c y) {p q r : Fin 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : psize c p = t) (hq : psize c q = t) (hr : psize c r = t + 1) :
    4 ≤ mp (triGraphDel c x y) := by
  have hclass : ∀ i : Fin 3, i = p ∨ i = q ∨ i = r := by
    have h : ∀ p q r i : Fin 3, p ≠ q → p ≠ r → q ≠ r → i = p ∨ i = q ∨ i = r := by
      decide
    exact fun i => h p q r i hpq hpr hqr
  rcases hclass (c x) with hcx | hcx | hcx <;> rcases hclass (c y) with hcy | hcy | hcy
  · exact absurd (hcx.trans hcy.symm) hxy
  · exact at_del_small_small ht hxy hcx hcy hpr hqr hp hq hr
  · exact at_del_small_big ht hxy hcx hcy hpq hpr hqr hp hq
  · rw [← at_del_swap]
    exact at_del_small_small ht (Ne.symm hxy) hcy hcx hpr hqr hp hq hr
  · exact absurd (hcx.trans hcy.symm) hxy
  · exact at_del_small_big ht hxy hcx hcy (Ne.symm hpq) hqr hpr hq hp
  · rw [← at_del_swap]
    exact at_del_small_big ht (Ne.symm hxy) hcy hcx hpq hpr hqr hp hq
  · rw [← at_del_swap]
    exact at_del_small_big ht (Ne.symm hxy) hcy hcx (Ne.symm hpq) hqr hpr hq hp
  · exact absurd (hcx.trans hcy.symm) hxy

theorem four_le_mp_triGraphDel_balanced_one {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} (hxy : c x ≠ c y)
    (hsizes : (psize c 0, psize c 1, psize c 2) = (t, t, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t, t + 1, t) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t, t)) :
    4 ≤ mp (triGraphDel c x y) := by
  rcases hsizes with h | h | h
  · have h0 : psize c 0 = t := congrArg Prod.fst h
    have h1 : psize c 1 = t := congrArg (Prod.fst ∘ Prod.snd) h
    have h2 : psize c 2 = t + 1 := congrArg (Prod.snd ∘ Prod.snd) h
    exact at_balanced_one ht hxy (by decide) (by decide) (by decide) h0 h1 h2
  · have h0 : psize c 0 = t := congrArg Prod.fst h
    have h1 : psize c 1 = t + 1 := congrArg (Prod.fst ∘ Prod.snd) h
    have h2 : psize c 2 = t := congrArg (Prod.snd ∘ Prod.snd) h
    exact at_balanced_one ht hxy (by decide) (by decide) (by decide) h0 h2 h1
  · have h0 : psize c 0 = t + 1 := congrArg Prod.fst h
    have h1 : psize c 1 = t := congrArg (Prod.fst ∘ Prod.snd) h
    have h2 : psize c 2 = t := congrArg (Prod.snd ∘ Prod.snd) h
    exact at_balanced_one ht hxy (by decide) (by decide) (by decide) h1 h2 h0

/-! ## 3. 平衡 `t, t+1, t+1` 删一边 -/

/-- 两大色类 `q, r` 各剩至少 `t` 个非端点，交替常度路。 -/
private theorem at_balanced_two {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} (hxy : c x ≠ c y) {q r : Fin 3} (hqr : q ≠ r)
    (hq : psize c q = t + 1) (hr : psize c r = t + 1) :
    4 ≤ mp (triGraphDel c x y) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha, ha₁x, ha₁y, ha₂x, ha₂y⟩ :=
    at_two_part_avoid hxy ht (by rw [hq])
  obtain ⟨b₁, b₂, hb₁, hb₂, hb, hb₁x, hb₁y, hb₂x, hb₂y⟩ :=
    at_two_part_avoid hxy ht (by rw [hr])
  have hd : ∀ v : Fin n, ∀ k : Fin 3, c v = k → psize c k = t + 1 →
      v ≠ x → v ≠ y → (triGraphDel c x y).degree v + (t + 1) = n := by
    intro v k hv hk hvx hvy
    have h := at_deg_del_add hxy v
    rw [hv, hk, if_neg (by simp [hvx, hvy])] at h
    omega
  have hd₀ := hd a₁ q ha₁ hq ha₁x ha₁y
  have hd₁ := hd b₁ r hb₁ hr hb₁x hb₁y
  have hd₂ := hd a₂ q ha₂ hq ha₂x ha₂y
  have hd₃ := hd b₂ r hb₂ hr hb₂x hb₂y
  apply four_le_mp (v₀ := a₁) (v₁ := b₁) (v₂ := a₂) (v₃ := b₂)
  · exact ⟨at_adj_del (at_color_ne ha₁ hb₁ hqr) (Or.inl ⟨ha₁x, ha₁y⟩),
      at_adj_del (at_color_ne hb₁ ha₂ (Ne.symm hqr)) (Or.inr ⟨ha₂x, ha₂y⟩),
      at_adj_del (at_color_ne ha₂ hb₂ hqr) (Or.inl ⟨ha₂x, ha₂y⟩)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  · exact Or.inl ⟨by omega, by omega, by omega⟩

theorem four_le_mp_triGraphDel_balanced_two {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin 3}
    {x y : Fin n} (hxy : c x ≠ c y)
    (hsizes : (psize c 0, psize c 1, psize c 2) = (t, t + 1, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t + 1, t)) :
    4 ≤ mp (triGraphDel c x y) := by
  rcases hsizes with h | h | h
  · have h1 : psize c 1 = t + 1 := congrArg (Prod.fst ∘ Prod.snd) h
    have h2 : psize c 2 = t + 1 := congrArg (Prod.snd ∘ Prod.snd) h
    exact at_balanced_two ht hxy (by decide) h1 h2
  · have h0 : psize c 0 = t + 1 := congrArg Prod.fst h
    have h2 : psize c 2 = t + 1 := congrArg (Prod.snd ∘ Prod.snd) h
    exact at_balanced_two ht hxy (by decide) h0 h2
  · have h0 : psize c 0 = t + 1 := congrArg Prod.fst h
    have h1 : psize c 1 = t + 1 := congrArg (Prod.fst ∘ Prod.snd) h
    exact at_balanced_two ht hxy (by decide) h0 h1

/-! ## 4. 相异色类大小时 `mp ≤ 3` -/

theorem mp_triGraph_le_three_of_distinct {c : Fin n → Fin 3}
    (h01 : psize c 0 ≠ psize c 1) (h12 : psize c 1 ≠ psize c 2)
    (h20 : psize c 2 ≠ psize c 0) :
    mp (triGraph c) ≤ 3 := by
  -- 不同颜色的色类大小不同
  have hne : ∀ {i j : Fin 3}, i ≠ j → psize c i ≠ psize c j := by
    have hcases : ∀ i j : Fin 3, i ≠ j →
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) := by decide
    intro i j hij
    rcases hcases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01
    · exact Ne.symm h01
    · exact h12
    · exact Ne.symm h12
    · exact h20
    · exact Ne.symm h20
  apply mp_le_of_forall
  intro l hl
  by_contra hlen
  push_neg at hlen
  -- 取前四点
  obtain _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, rest⟩⟩⟩⟩ := l <;> simp at hlen
  have hc₀₁ : c v₀ ≠ c v₁ := (List.isChain_cons_cons.mp hl.2.1).1
  have hc₁₂ : c v₁ ≠ c v₂ :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hl.2.1).2).1
  have hc₂₃ : c v₂ ≠ c v₃ :=
    (List.isChain_cons_cons.mp
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hl.2.1).2).2).1
  have hd₀ := degree_triGraph_add c v₀
  have hd₁ := degree_triGraph_add c v₁
  have hd₂ := degree_triGraph_add c v₂
  have hd₃ := degree_triGraph_add c v₃
  have hs₀₁ : psize c (c v₀) ≠ psize c (c v₁) := hne hc₀₁
  have hs₁₂ : psize c (c v₁) ≠ psize c (c v₂) := hne hc₁₂
  have hs₂₃ : psize c (c v₂) ≠ psize c (c v₃) := hne hc₂₃
  -- 前三色两两不同时第四色必重复前两色之一；否则第三色重复第一色
  have hseq : psize c (c v₂) = psize c (c v₀) ∨ psize c (c v₃) = psize c (c v₀) ∨
      psize c (c v₃) = psize c (c v₁) := by
    by_cases h20c : c v₂ = c v₀
    · exact Or.inl (by rw [h20c])
    · have hcol4 : ∀ a b d e : Fin 3, a ≠ b → b ≠ d → d ≠ e → d ≠ a →
          e = a ∨ e = b := by decide
      rcases hcol4 (c v₀) (c v₁) (c v₂) (c v₃) hc₀₁ hc₁₂ hc₂₃ h20c with he | he
      · exact Or.inr (Or.inl (by rw [he]))
      · exact Or.inr (Or.inr (by rw [he]))
  -- 度单调推出色类大小严格单调，与上重复矛盾
  have key : ((triGraph c).degree v₀ ≤ (triGraph c).degree v₁ ∧
        (triGraph c).degree v₁ ≤ (triGraph c).degree v₂ ∧
        (triGraph c).degree v₂ ≤ (triGraph c).degree v₃) ∨
      ((triGraph c).degree v₀ ≥ (triGraph c).degree v₁ ∧
        (triGraph c).degree v₁ ≥ (triGraph c).degree v₂ ∧
        (triGraph c).degree v₂ ≥ (triGraph c).degree v₃) → False := by
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> rcases hseq with hs | hs | hs <;> omega
  rcases hl.2.2 with hm | hm <;> simp only [List.map_cons] at hm
  · exact key (Or.inl ⟨(List.isChain_cons_cons.mp hm).1,
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hm).2).1,
      (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hm).2).2).1⟩)
  · exact key (Or.inr ⟨(List.isChain_cons_cons.mp hm).1,
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hm).2).1,
      (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hm).2).2).1⟩)

/-! ## 5. 给定色类大小的染色存在 -/

/-- 色类是某单射像时，其大小等于定义域大小。 -/
private theorem at_psize_image {c : Fin n → Fin 3} {i : Fin 3} {m : ℕ}
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (h : ∀ v, c v = i ↔ ∃ j, f j = v) : psize c i = m := by
  have hpart : part c i = Finset.univ.image f := by
    ext v
    simp [mem_part, h v]
  unfold psize
  rw [hpart, Finset.card_image_of_injective _ hf]
  simp

theorem exists_coloring_psize {a b d : ℕ} (h : a + b + d = n) :
    ∃ c : Fin n → Fin 3, psize c 0 = a ∧ psize c 1 = b ∧ psize c 2 = d := by
  -- 区间染色：[0,a) 染 0，[a,a+b) 染 1，其余染 2
  refine ⟨fun v => if v.val < a then 0 else if v.val < a + b then 1 else 2,
    ?_, ?_, ?_⟩
  · apply at_psize_image (fun j : Fin a => ⟨j.val, by omega⟩)
    · intro j k hjk
      exact Fin.ext (by have h2 := congrArg Fin.val hjk; simpa using h2)
    · intro v
      constructor
      · intro hv
        have hlt : v.val < a := by
          by_contra hc
          simp only [hc, ↓reduceIte] at hv
          split_ifs at hv <;> simp at hv
        exact ⟨⟨v.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        show (if j.val < a then (0 : Fin 3) else if j.val < a + b then 1 else 2) = 0
        rw [if_pos j.2]
  · apply at_psize_image (fun j : Fin b => ⟨a + j.val, by omega⟩)
    · intro j k hjk
      have hval := congrArg Fin.val hjk
      simp only at hval
      exact Fin.ext (by omega)
    · intro v
      constructor
      · intro hv
        have hge : a ≤ v.val := by
          by_contra hc
          push_neg at hc
          simp only [hc, ↓reduceIte] at hv
          simp at hv
        have hlt : v.val < a + b := by
          by_contra hc
          simp only [show ¬v.val < a by omega, hc, ↓reduceIte] at hv
          simp at hv
        exact ⟨⟨v.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨j, rfl⟩
        show (if a + j.val < a then (0 : Fin 3)
          else if a + j.val < a + b then 1 else 2) = 1
        rw [if_neg (by omega), if_pos (by omega)]
  · apply at_psize_image (fun j : Fin d => ⟨a + b + j.val, by omega⟩)
    · intro j k hjk
      have hval := congrArg Fin.val hjk
      simp only at hval
      exact Fin.ext (by omega)
    · intro v
      constructor
      · intro hv
        have hge : a + b ≤ v.val := by
          by_contra hc
          push_neg at hc
          split_ifs at hv <;> simp at hv
        exact ⟨⟨v.val - (a + b), by have := v.2; omega⟩,
          Fin.ext (by simp; omega)⟩
      · rintro ⟨j, rfl⟩
        show (if a + b + j.val < a then (0 : Fin 3)
          else if a + b + j.val < a + b then 1 else 2) = 2
        rw [if_neg (by omega), if_neg (by omega)]

end AlbertsonTuran

end
