import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# line-all-even 集的平面集中障碍

原文：Kalmanovich–Nivasch, *Line-all-even sets in all dimensions*, Problem 5.1
的部分结果（`adjacent-math/line-all-even/paper/PlaneConcentrationObstruction.md`）。

命题：三维实仿射空间中有限非共面 line-all-even 集在每张平面外至少有三点。

形式化范围：命题全文。平面取一般形式 `{x | φ x = c}`（`φ ≠ 0` 线性泛函），
不做仿射坐标变换：以 `e`（`φ e = 1`）分解 `x = π x + φ x • e`，
非水平方向由斜率 `u ∈ ker φ` 表示，沿方向 `e + u` 的占用直线数即投影
`pr u x = π x - (φ x - c) • u` 的像的基数。证明完全按原文路线：
奇偶计数；外点高度相等时 `D_a = D_b` 给出有限集的非零平移不变性；
高度不等时 `ab` 线必交平面、`D_a = D_b` 给出位似，直径比较迫使位似比为
`-1`，中心对称使平面内点数为奇数，与总数为偶数矛盾。

整题覆盖：原文全部结论——命题本身（`lae_plane_three`）、一般方向给出
`|S|` 为偶数（`lae_card_even`）、末段推论：10 点例子每平面至多 7 点
（`lae_ten_plane_le_seven`）。原文明确不声称的最小基数与剩余构型分类
不在结论之列。
-/

namespace Lae

attribute [local instance] Classical.propDecidable

/--  ambient 空间 `ℝ³`。 -/
abbrev V := Fin 3 → ℝ

/-- 方向 `w` 的占用直线数为偶数：占用直线即 `S` 在商 `V ⧸ ℝ∙w` 中的像。 -/
def lae_occ_even (S : Finset V) (w : V) : Prop :=
  Even (S.image fun p => (Submodule.Quotient.mk p : V ⧸ (ℝ ∙ w))).card

/-- line-all-even：每个方向的占用平行直线数为偶数。 -/
def lae_is (S : Finset V) : Prop := ∀ w : V, w ≠ 0 → lae_occ_even S w

/-- 非共面：不含于任何平面 `{x | φ x = c}`（`φ ≠ 0`）。 -/
def lae_noncoplanar (S : Finset V) : Prop :=
  ¬ ∃ φ : V →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ S, φ p = c

/-- 等价关系相同时像的基数相同：占用直线数可换成任一分离商的投影计数。 -/
theorem lae_card_image_eq {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  induction s using Finset.induction with
  | empty => simp only [Finset.image_empty, Finset.card_empty]
  | insert a s ha ih =>
    have ih' := ih fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hmem : f a ∈ s.image f ↔ g a ∈ s.image g := by
      constructor <;> intro hm
      · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image.mpr ⟨x, hx, ((h a (Finset.mem_insert_self a s) x
          (Finset.mem_insert_of_mem hx)).mp hfx.symm).symm⟩
      · obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image.mpr ⟨x, hx, ((h a (Finset.mem_insert_self a s) x
          (Finset.mem_insert_of_mem hx)).mpr hgx.symm).symm⟩
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hf : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hf, Finset.insert_eq_of_mem (hmem.mp hf), ih']
    · rw [Finset.card_insert_of_notMem hf,
        Finset.card_insert_of_notMem (fun hg => hf (hmem.mpr hg)), ih']

/-- 无不动点对合作用的有限集基数为偶数（中心对称配对）。 -/
theorem lae_even_card_of_involutive {α : Type*} [DecidableEq α] (s : Finset α)
    (T : α → α) (hT : Function.Involutive T) (hmaps : ∀ x ∈ s, T x ∈ s)
    (hfree : ∀ x ∈ s, T x ≠ x) : Even s.card := by
  induction' hn : s.card using Nat.strong_induction_on with n ih generalizing s
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [← hn]; exact ⟨0, rfl⟩
  · have hTa : T a ∈ s := hmaps a ha
    have hne : T a ≠ a := hfree a ha
    set s' := (s.erase a).erase (T a) with hs'
    have hcard : s'.card + 2 = s.card := by
      rw [hs', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hTa⟩),
        Finset.card_erase_of_mem ha]
      have : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨a, ha, T a, hTa, fun h => hne h.symm⟩
      omega
    have hsub : ∀ x ∈ s', x ∈ s := fun x hx =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have ih' := ih s'.card (by omega) s'
      (fun x hx => by
        have hx' : T x ∈ s := hmaps x (hsub x hx)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx'⟩⟩
        · intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
            (by rw [← hT x, h, hT a])
        · intro h; exact (Finset.mem_erase.mp hx).1 (by rw [← hT x, h]))
      (fun x hx => hfree x (hsub x hx)) rfl
    obtain ⟨k, hk⟩ := ih'
    exact ⟨k + 1, by omega⟩

/-- 至多三点必共面：差向量张成的子空间维数至多 2，其零化子非平凡。 -/
theorem lae_coplanar_of_card_le_three (S : Finset V) (hS : S.card ≤ 3) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ S, φ p = c := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, S = ∅ ∨ x₀ ∈ S := by
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨x, Or.inr hx⟩
  set W := Submodule.span ℝ (((S.image fun p => p - x₀).erase 0 : Finset V) : Set V) with hW
  have hWne : W ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ W ≤ 2 := by
      refine le_trans (finrank_span_finset_le_card _) ?_
      have h2 : ((S.image fun p => p - x₀).erase 0).card ≤ S.card - 1 := by
        rcases hx₀ with rfl | hx
        · simp
        · have h0 : (0 : V) ∈ S.image fun p => p - x₀ :=
            Finset.mem_image.mpr ⟨x₀, hx, sub_self x₀⟩
          rw [Finset.card_erase_of_mem h0]
          exact Nat.sub_le_sub_right (Finset.card_image_le) 1
      omega
    rw [htop] at h1
    simp [finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have hdual : W.dualAnnihilator ≠ ⊥ := by
    rw [Ne, Submodule.dualAnnihilator_eq_bot_iff]
    exact hWne
  obtain ⟨φ, hφW, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual
  refine ⟨φ, hφ0, φ x₀, fun p hp => ?_⟩
  have hmem : p - x₀ ∈ W := by
    by_cases h : p = x₀
    · rw [h, sub_self]; exact Submodule.zero_mem W
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr h, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩))
  have := (Submodule.mem_dualAnnihilator φ).mp hφW (p - x₀) hmem
  rw [map_sub] at this
  exact eq_of_sub_eq_zero this

/-- 差式等价：`a - x = b - y ↔ a - b = x - y`（投影碰撞的代数核心）。 -/
theorem lae_sub_iff {a b x y : V} : a - x = b - y ↔ a - b = x - y := by
  rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm x b]

/-- 主命题：有限非共面 line-all-even 集在每张平面外至少有三点。 -/
theorem lae_plane_three (S : Finset V) (hS : lae_is S) (hnc : lae_noncoplanar S)
    (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    3 ≤ (S.filter fun p => φ p ≠ c).card := by
  classical
  -- 取 `e` 使 `φ e = 1`；分解 `x = π x + φ x • e`，高度 `h x = φ x - c`。
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext fun x => by rw [h x]; rfl)
  set e : V := (φ x)⁻¹ • x with he
  have hφe : φ e = 1 := by rw [he, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  set π : V → V := fun y => y - φ y • e with hπ
  set h : V → ℝ := fun y => φ y - c with hh
  have hφπ : ∀ y, φ (π y) = 0 := fun y => by
    simp only [hπ]; simp [map_sub, map_smul, hφe]
  have hdecomp : ∀ y, y = π y + φ y • e := fun y => by simp only [hπ]; module
  -- 沿非水平方向 `e + u`（`u ∈ ker φ`）投影到平面：占用直线数即像的基数。
  set pr : V → V → V := fun u y => π y - h y • u with hpr
  have hpr_even : ∀ u : V, φ u = 0 → Even (S.image (pr u)).card := by
    intro u hu
    have hw : e + u ≠ 0 := by
      intro hw; have := congrArg φ hw; simp [map_add, hφe, hu] at this
    have hiff : ∀ p ∈ S, ∀ q ∈ S,
        (Submodule.Quotient.mk p : V ⧸ (ℝ ∙ (e + u))) = Submodule.Quotient.mk q
          ↔ pr u p = pr u q := by
      intro p _ q _
      rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨t, ht⟩
        have htφ : t = φ p - φ q := by
          have := congrArg φ ht
          simp only [map_sub, map_smul, map_add, hφe, hu, add_zero, smul_eq_mul, mul_one] at this
          linarith
        simp only [hpr]
        simp only [hh]
        have hπsub : π p - π q = t • u := by
          have h1 : π (p - q) = π p - π q := by
            simp only [hπ]; simp [map_sub, sub_smul]; module
          have h2 : π (t • (e + u)) = t • u := by
            simp only [hπ]; simp [map_smul, map_add, hφe, hu, smul_add]
          rw [← h1, ← ht, h2]
        rw [lae_sub_iff, ← sub_smul, show φ p - c - (φ q - c) = φ p - φ q by ring,
          ← htφ, hπsub]
      · intro hpq
        refine ⟨φ p - φ q, ?_⟩
        have hπsub : π p - π q = (φ p - φ q) • u := by
          simp only [hpr] at hpq
          simp only [hh] at hpq
          have h3 := lae_sub_iff.mp hpq
          rw [← sub_smul, show φ p - c - (φ q - c) = φ p - φ q by ring] at h3
          exact h3
        calc (φ p - φ q) • (e + u) = (π p - π q) + (φ p - φ q) • e := by
              rw [smul_add, hπsub]; module
          _ = p - q := by
              conv_rhs => rw [hdecomp p, hdecomp q]
              rw [sub_smul]; module
    rw [← lae_card_image_eq S _ (pr u) hiff]
    exact hS (e + u) hw
  -- 一般方向无碰撞，故 `|S|` 为偶数。
  have hker : ∃ k : V, k ≠ 0 ∧ φ k = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot]
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      by_contra hy0
      exact hcon y hy0 hy
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp [Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨k, hk0, hφk⟩ := hker
  have hn_even : Even S.card := by
    set B := (S ×ˢ S).image (fun pq => if h pq.1 = h pq.2 then 0
      else (h pq.1 - h pq.2)⁻¹ • (π pq.1 - π pq.2)) with hB
    have hinf : (Set.range fun t : ℝ => t • k).Infinite := by
      refine Set.infinite_range_of_injective (fun s t hst => ?_)
      by_contra hne
      apply hk0
      have h1 : (s - t) • k = 0 := by rw [sub_smul, hst, sub_self]
      exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
    obtain ⟨u, ⟨t, rfl⟩, huB⟩ := hinf.exists_notMem_finset B
    change t • k ∉ B at huB
    have hφu : φ (t • k) = 0 := by rw [map_smul, hφk, smul_zero]
    have hinj : Set.InjOn (pr (t • k)) S := by
      intro p hp q hq hpq
      by_contra hpq'
      by_cases hhh : h p = h q
      · apply hpq'
        have hπeq : π p = π q := by
          simp only [hpr] at hpq; simp only [hhh] at hpq; exact sub_left_injective hpq
        have hφeq : φ p = φ q := by rw [hh] at hhh; linarith [sub_left_injective hhh]
        rw [hdecomp p, hdecomp q, hπeq, hφeq]
      · apply huB
        have hu : t • k = (h p - h q)⁻¹ • (π p - π q) := by
          simp only [hpr] at hpq
          have h1 : π p - π q = (h p - h q) • (t • k) := by
            have h3 := lae_sub_iff.mp hpq
            rwa [← sub_smul] at h3
          rw [h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hhh), one_smul]
        rw [hu]
        exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, by
          simp [hhh]⟩
    have := hpr_even (t • k) hφu
    rwa [Finset.card_image_of_injOn hinj] at this
  -- 平面内点集 `P` 与外点集 `X`。
  set P := S.filter (fun p => φ p = c) with hP
  set X := S.filter (fun p => φ p ≠ c) with hX
  have hPX : P.card + X.card = S.card := by
    rw [hP, hX, Finset.card_filter_add_card_filter_not]
  have hP2 : 2 ≤ P.card ∨ 3 ≤ X.card := by
    by_contra hcon
    push Not at hcon
    exact hnc (lae_coplanar_of_card_le_three S (by omega))
  rcases hP2 with hP2 | hX3
  swap
  · exact hX3
  -- 以下设平面内至少两点；反设外点至多两个。
  by_contra hlt
  push Not at hlt
  interval_cases hXcard : X.card
  · -- 无外点：`S` 含于平面，与非共面矛盾。
    exact hnc ⟨φ, hφ, c, fun p hp => by
      by_contra hpc
      have : p ∈ X := Finset.mem_filter.mpr ⟨hp, hpc⟩
      rw [Finset.card_eq_zero] at hXcard
      rw [hXcard] at this
      exact Finset.notMem_empty p this⟩
  · -- 一个外点 `a`：方向 `a → p₀` 恰一次碰撞，占用直线数 `|P| = |S| - 1` 为奇。
    obtain ⟨a, haX⟩ := Finset.card_eq_one.mp hXcard
    have haX' : a ∈ X := haX.symm ▸ Finset.mem_singleton_self a
    have haS : a ∈ S := Finset.mem_of_mem_filter a haX'
    have haφ : φ a ≠ c := (Finset.mem_filter.mp haX').2
    obtain ⟨p₀, hp₀P⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
    have hp₀S : p₀ ∈ S := Finset.mem_of_mem_filter p₀ hp₀P
    have hp₀φ : φ p₀ = c := (Finset.mem_filter.mp hp₀P).2
    set A := h a with hA
    have hA0 : A ≠ 0 := sub_ne_zero.mpr haφ
    set u : V := A⁻¹ • (π a - π p₀) with hu
    have hφu : φ u = 0 := by
      rw [hu, map_smul, map_sub, hφπ, hφπ, sub_zero, smul_zero]
    have himage : S.image (pr u) = P.image π := by
      apply Finset.Subset.antisymm
      · intro y hy
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hy
        by_cases hpφ : φ p = c
        · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpφ⟩, by
            simp only [hpr, hh, hpφ, sub_self, zero_smul, sub_zero]⟩
        · have hpa : p = a := by
            have : p ∈ X := Finset.mem_filter.mpr ⟨hpS, hpφ⟩
            rw [haX] at this; exact Finset.mem_singleton.mp this
          subst hpa
          exact Finset.mem_image.mpr ⟨p₀, hp₀P, by
            simp only [hpr, hu, ← hA, smul_smul, mul_inv_cancel₀ hA0, one_smul]
            module⟩
      · intro y hy
        obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_filter p hpP, by
          simp only [hpr, hh, (Finset.mem_filter.mp hpP).2, sub_self, zero_smul, sub_zero]⟩
    have hπinj : Set.InjOn π P := by
      intro p hp q hq hpq
      have hφeq : φ p = φ q := by
        rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
      rw [hdecomp p, hdecomp q, hpq, hφeq]
    have heven := hpr_even u hφu
    rw [himage, Finset.card_image_of_injOn hπinj] at heven
    obtain ⟨m, hm⟩ := hn_even
    obtain ⟨n, hn⟩ := heven
    omega
  · -- 两个外点 `a, b`。
    obtain ⟨a, b, hab, hXab⟩ := Finset.card_eq_two.mp hXcard
    have haX : a ∈ X := by rw [hXab]; exact Finset.mem_insert_self a {b}
    have hbX : b ∈ X := by
      rw [hXab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have haS : a ∈ S := Finset.mem_of_mem_filter a haX
    have hbS : b ∈ S := Finset.mem_of_mem_filter b hbX
    have haφ : φ a ≠ c := (Finset.mem_filter.mp haX).2
    have hbφ : φ b ≠ c := (Finset.mem_filter.mp hbX).2
    set A := h a with hA
    set B := h b with hB
    have hA0 : A ≠ 0 := sub_ne_zero.mpr haφ
    have hB0 : B ≠ 0 := sub_ne_zero.mpr hbφ
    have hP_even : Even P.card := by
      obtain ⟨m, hm⟩ := hn_even; exact ⟨m - 1, by omega⟩
    have hπinj : Set.InjOn π P := by
      intro p hp q hq hpq
      have hφeq : φ p = φ q := by
        rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
      rw [hdecomp p, hdecomp q, hpq, hφeq]
    set P' := P.image π with hP'
    have hP'card : P'.card = P.card := Finset.card_image_of_injOn hπinj
    -- 斜率集 `D_x`：`pr u x ∈ P'` 当且仅当 `u ∈ D_x`。
    set D : V → Finset V := fun x => P.image (fun p => (h x)⁻¹ • (π x - π p)) with hD
    have hDmem : ∀ (x : V) (u : V), h x ≠ 0 → (pr u x ∈ P' ↔ u ∈ D x) := by
      intro x u hx
      constructor
      · intro hm
        obtain ⟨p, hpP, hp⟩ := Finset.mem_image.mp hm
        refine Finset.mem_image.mpr ⟨p, hpP, ?_⟩
        simp only [hpr] at hp
        have h1 : h x • u = π x - π p := by
          rw [eq_sub_iff_add_eq] at hp
          rw [eq_sub_iff_add_eq, add_comm]
          exact hp
        rw [← h1, smul_smul, inv_mul_cancel₀ hx, one_smul]
      · intro hm
        obtain ⟨p, hpP, hp⟩ := Finset.mem_image.mp hm
        refine Finset.mem_image.mpr ⟨p, hpP, ?_⟩
        simp only [hpr, ← hp, smul_smul, mul_inv_cancel₀ hx, one_smul]
        module
    have hDker : ∀ x ∈ D a, φ x = 0 := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      rw [map_smul, map_sub, hφπ, hφπ, sub_zero, smul_zero]
    have hDker' : ∀ x ∈ D b, φ x = 0 := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      rw [map_smul, map_sub, hφπ, hφπ, sub_zero, smul_zero]
    -- 无碰撞方向的奇偶计数：`u ∈ D_a ↔ u ∈ D_b`。
    have hmem_eq : ∀ u : V, φ u = 0 → pr u a ≠ pr u b → (u ∈ D a ↔ u ∈ D b) := by
      intro u hu hne
      have himage : S.image (pr u) = insert (pr u a) (insert (pr u b) P') := by
        apply Finset.Subset.antisymm
        · intro y hy
          obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hy
          by_cases hpφ : φ p = c
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpφ⟩, by
                simp only [hpr, hh, hpφ, sub_self, zero_smul, sub_zero]⟩))
          · have hpX : p ∈ X := Finset.mem_filter.mpr ⟨hpS, hpφ⟩
            rw [hXab] at hpX
            rcases Finset.mem_insert.mp hpX with rfl | hp
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton] at hp; subst hp
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_image.mpr ⟨b, hbS, rfl⟩
            · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_filter p hpP, by
                simp only [hpr, hh, (Finset.mem_filter.mp hpP).2, sub_self, zero_smul, sub_zero]⟩
      have heven := hpr_even u hu
      rw [himage] at heven
      have hcard : (insert (pr u a) (insert (pr u b) P')).card
          = P.card + (if pr u a ∈ P' then 0 else 1) + (if pr u b ∈ P' then 0 else 1) := by
        by_cases ha' : pr u a ∈ P' <;> by_cases hb' : pr u b ∈ P'
        · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha'),
            Finset.insert_eq_of_mem hb', hP'card]; simp [ha', hb']
        · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha'),
            Finset.card_insert_of_notMem hb', hP'card]; simp [ha', hb']
        · rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, not_or]; exact ⟨hne, ha'⟩),
            Finset.insert_eq_of_mem hb', hP'card]; simp [ha', hb']
        · rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, not_or]; exact ⟨hne, ha'⟩),
            Finset.card_insert_of_notMem hb', hP'card]; simp [ha', hb']
      rw [hcard] at heven
      obtain ⟨m, hm⟩ := hP_even
      obtain ⟨n, hn⟩ := heven
      rw [← hDmem a u hA0, ← hDmem b u hB0]
      by_cases ha' : pr u a ∈ P' <;> by_cases hb' : pr u b ∈ P' <;> simp [ha', hb'] at hn ⊢ <;> omega
    by_cases hAB : A = B
    · -- 高度相等：`D_a = D_b`，`P'` 在非零平移 `π b - π a` 下不变，矛盾。
      have hπab : π a ≠ π b := by
        intro hπeq
        apply hab
        have hφeq : φ a = φ b := by have hAB' : h a = h b := hAB; rw [hh] at hAB'; simp only [] at hAB'; linarith [sub_left_injective hAB']
        rw [hdecomp a, hdecomp b, hπeq, hφeq]
      have hD : D a = D b := by
        apply Finset.Subset.antisymm <;> intro u hu
        · exact (hmem_eq u (hDker u hu) (by
            simp only [hpr, ← hA, ← hB, hAB]
            intro hcon
            apply hπab
            have : π a - π b = 0 := by
              have h3 := lae_sub_iff.mp hcon
              rwa [sub_self] at h3
            exact sub_eq_zero.mp this)).mp hu
        · exact (hmem_eq u (hDker' u hu) (by
            simp only [hpr, ← hA, ← hB, hAB]
            intro hcon
            apply hπab
            have : π a - π b = 0 := by
              have h3 := lae_sub_iff.mp hcon
              rwa [sub_self] at h3
            exact sub_eq_zero.mp this)).mpr hu
      set t : V := π b - π a with ht
      have ht0 : t ≠ 0 := sub_ne_zero.mpr (Ne.symm hπab)
      have hsub : P'.image (· + t) ⊆ P' := by
        intro y hy
        obtain ⟨y, hyP', rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hyP'
        have hmem : A⁻¹ • (π a - π p) ∈ D b := by
          rw [← hD]
          exact Finset.mem_image.mpr ⟨p, hpP, rfl⟩
        obtain ⟨q, hqP, hq⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨q, hqP, ?_⟩
        have h1 : π a - π p = π b - π q := by
          have h2 : A⁻¹ • (π a - π p) = B⁻¹ • (π b - π q) := hq.symm
          rw [← hAB] at h2
          have h3 := congrArg (A • ·) h2
          simp only [smul_smul, mul_inv_cancel₀ hA0, one_smul] at h3
          exact h3
        rw [ht]
        have h2 : (π p + (π b - π a)) - π q = (π b - π q) - (π a - π p) := by module
        rw [← h1, sub_self] at h2
        exact (eq_of_sub_eq_zero h2).symm
      have htrans : P'.image (· + t) = P' :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injOn (fun x _ y _ hxy => add_right_cancel hxy)])
      have hsum : ∑ y ∈ P', (y + t) = ∑ y ∈ P', y := by
        conv_rhs => rw [← htrans]
        rw [Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
      rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
      have hcard0 : (P'.card : ℝ) ≠ 0 := by
        rw [hP'card]; exact Nat.cast_ne_zero.mpr (by omega)
      have hnsmul : P'.card • t = 0 := by
        have h2 := congrArg (· - ∑ y ∈ P', y) hsum
        simpa using h2
      rw [← Nat.cast_smul_eq_nsmul ℝ] at hnsmul
      exact ht0 (smul_eq_zero.mp hnsmul |>.resolve_left hcard0)
    · -- 高度不等：`ab` 线交平面于 `c₀`，`D_a = D_b` 给出位似。
      set u₀ : V := (A - B)⁻¹ • (π a - π b) with hu₀
      have hφu₀ : φ u₀ = 0 := by
        rw [hu₀, map_smul, map_sub, hφπ, hφπ, sub_zero, smul_zero]
      have hpr_ab : pr u₀ a = pr u₀ b := by
        simp only [hpr, ← hA, ← hB]
        have h1 : (A - B) • u₀ = π a - π b := by
          rw [hu₀, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hAB), one_smul]
        rw [lae_sub_iff, ← sub_smul]
        exact h1.symm
      have hu₀D : u₀ ∈ D a := by
        by_contra hnot
        have himage : S.image (pr u₀) = insert (pr u₀ a) P' := by
          apply Finset.Subset.antisymm
          · intro y hy
            obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hy
            by_cases hpφ : φ p = c
            · exact Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpφ⟩, by
                  simp only [hpr, hh, hpφ, sub_self, zero_smul, sub_zero]⟩)
            · have hpX : p ∈ X := Finset.mem_filter.mpr ⟨hpS, hpφ⟩
              rw [hXab] at hpX
              rcases Finset.mem_insert.mp hpX with rfl | hp
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton] at hp; subst hp
                rw [← hpr_ab]; exact Finset.mem_insert_self _ _
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_image.mpr ⟨a, haS, rfl⟩
            · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_filter p hpP, by
                simp only [hpr, hh, (Finset.mem_filter.mp hpP).2, sub_self, zero_smul, sub_zero]⟩
        have hnotP' : pr u₀ a ∉ P' := fun hm => hnot ((hDmem a u₀ hA0).mp hm)
        have heven := hpr_even u₀ hφu₀
        rw [himage, Finset.card_insert_of_notMem hnotP', hP'card] at heven
        obtain ⟨m, hm⟩ := hP_even
        obtain ⟨n, hn⟩ := heven
        omega
      obtain ⟨c₀, hc₀P, hc₀⟩ := Finset.mem_image.mp hu₀D
      have hu₀Db : u₀ ∈ D b := (hDmem b u₀ hB0).mp (by
        rw [← hpr_ab]; exact (hDmem a u₀ hA0).mpr hu₀D)
      have hD : D a = D b := by
        apply Finset.Subset.antisymm <;> intro u hu
        · by_cases huu : u = u₀
          · rw [huu]; exact hu₀Db
          · exact (hmem_eq u (hDker u hu) (by
              intro hcon
              apply huu
              simp only [hpr, ← hA, ← hB] at hcon
              have h1 : π a - π b = (A - B) • u := by
                have h3 := lae_sub_iff.mp hcon
                rwa [← sub_smul] at h3
              rw [hu₀, h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hAB), one_smul])).mp hu
        · by_cases huu : u = u₀
          · rw [huu]; exact hu₀D
          · exact (hmem_eq u (hDker' u hu) (by
              intro hcon
              apply huu
              simp only [hpr, ← hA, ← hB] at hcon
              have h1 : π a - π b = (A - B) • u := by
                have h3 := lae_sub_iff.mp hcon
                rwa [← sub_smul] at h3
              rw [hu₀, h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hAB), one_smul])).mpr hu
      -- 位似 `T y = π b - (B/A) • (π a - y)` 置换 `P'` 且固定 `π c₀`。
      set T : V → V := fun y => π b - (B / A) • (π a - y) with hT
      have hTmaps : ∀ y ∈ P', T y ∈ P' := by
        intro y hy
        obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
        have hmem : A⁻¹ • (π a - π p) ∈ D b := by
          rw [← hD]; exact Finset.mem_image.mpr ⟨p, hpP, rfl⟩
        obtain ⟨q, hqP, hq⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨q, hqP, ?_⟩
        have h1 : π b - π q = (B / A) • (π a - π p) := by
          have h2 : A⁻¹ • (π a - π p) = B⁻¹ • (π b - π q) := hq.symm
          have h3 := congrArg (B • ·) h2
          simp only [smul_smul, mul_inv_cancel₀ hB0, one_smul] at h3
          rw [← h3, div_eq_mul_inv, mul_comm]
        rw [hT]
        simp only []
        rw [← h1]; module
      have hT' : ∀ y ∈ P', π a - (A / B) • (π b - y) ∈ P' := by
        intro y hy
        obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
        have hmem : B⁻¹ • (π b - π p) ∈ D a := by
          rw [hD]; exact Finset.mem_image.mpr ⟨p, hpP, rfl⟩
        obtain ⟨q, hqP, hq⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨q, hqP, ?_⟩
        have h1 : π a - π q = (A / B) • (π b - π p) := by
          have h2 : B⁻¹ • (π b - π p) = A⁻¹ • (π a - π q) := hq.symm
          have h3 := congrArg (A • ·) h2
          simp only [smul_smul, mul_inv_cancel₀ hA0, one_smul] at h3
          rw [← h3, div_eq_mul_inv, mul_comm]
        rw [← h1]; module
      have hc₀fix : T (π c₀) = π c₀ := by
        have h1 : π a - π c₀ = A • u₀ := by
          have h2 : u₀ = A⁻¹ • (π a - π c₀) := hc₀.symm
          rw [h2, smul_smul, mul_inv_cancel₀ hA0, one_smul]
        have h3 : π b - π c₀ = B • u₀ := by
          have h4 : pr u₀ a = π c₀ := by
            simp only [hpr, ← hA, ← hc₀, smul_smul, mul_inv_cancel₀ hA0, one_smul]
            module
          rw [hpr_ab] at h4
          simp only [hpr, ← hB] at h4
          rw [sub_eq_iff_eq_add] at h4
          rw [sub_eq_iff_eq_add, add_comm]
          exact h4
        simp only [hT, h1, smul_smul, div_mul_cancel₀ B hA0, ← h3]
        module
      -- 直径比较：`P'` 在缩放映射下不变迫使缩放比绝对值至多 1。
      have hdiam : ∀ (f : V → V) (r : ℝ), (∀ y ∈ P', f y ∈ P') →
          (∀ p q : V, dist (f p) (f q) = |r| * dist p q) → |r| ≤ 1 := by
        intro f r hf hdist
        obtain ⟨⟨p, q⟩, hpq, hmax⟩ := Finset.exists_max_image (P' ×ˢ P')
          (fun pq => dist pq.1 pq.2) (by
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hP'card]; omega)
            exact ⟨(y, y), Finset.mem_product.mpr ⟨hy, hy⟩⟩)
        obtain ⟨hpP', hqP'⟩ := Finset.mem_product.mp hpq
        have hdpos : 0 < dist p q := by
          obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by rw [hP'card]; omega)
          have hle := hmax (y₁, y₂) (Finset.mem_product.mpr ⟨hy₁, hy₂⟩)
          exact lt_of_lt_of_le (dist_pos.mpr hyne) hle
        have hle := hmax (f p, f q) (Finset.mem_product.mpr ⟨hf p hpP', hf q hqP'⟩)
        rw [hdist] at hle
        exact le_of_mul_le_mul_right (by rw [one_mul]; exact hle) hdpos
      have hdistT : ∀ p q : V, dist (T p) (T q) = |B / A| * dist p q := by
        intro p q
        rw [hT, dist_eq_norm, dist_eq_norm]
        have h1 : (π b - (B / A) • (π a - p)) - (π b - (B / A) • (π a - q))
            = (B / A) • (p - q) := by
          rw [smul_sub, smul_sub]; module
        rw [h1, norm_smul, Real.norm_eq_abs]
      have hBA : |B / A| ≤ 1 := hdiam T (B / A) hTmaps hdistT
      have hAB' : |A / B| ≤ 1 := hdiam (fun y => π a - (A / B) • (π b - y)) (A / B) hT'
        (fun p q => by
          rw [dist_eq_norm, dist_eq_norm]
          have h1 : (π a - (A / B) • (π b - p)) - (π a - (A / B) • (π b - q))
              = (A / B) • (p - q) := by
            rw [smul_sub, smul_sub]; module
          rw [h1, norm_smul, Real.norm_eq_abs])
      have hratio : B / A = -1 := by
        have h1 : |B / A| = 1 := by
          have hprod : |B / A| * |A / B| = 1 := by
            rw [← abs_mul, div_mul_div_cancel₀ hA0, div_self hB0, abs_one]
          have hle : |B / A| * |A / B| ≤ |B / A| * 1 :=
            mul_le_mul_of_nonneg_left hAB' (abs_nonneg _)
          rw [hprod, mul_one] at hle
          exact le_antisymm hBA hle
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h1 with h | h
        · exfalso; apply hAB
          have : B = A := by
            field_simp at h
            linarith [h]
          exact this.symm
        · linarith [h]
      -- 位似比 `-1`：`T y = (2 : ℝ) • π c₀ - y`，`P'` 关于其成员 `π c₀` 中心对称。
      have hTform : ∀ y : V, T y = (2 : ℝ) • π c₀ - y := by
        intro y
        have hcenter : π a + π b = (2 : ℝ) • π c₀ := by
          have h := hc₀fix
          simp only [hT, hratio, neg_one_smul] at h
          have h4 : π b + (π a - π c₀) = π c₀ := by
            calc π b + (π a - π c₀) = π b - -(π a - π c₀) := by module
              _ = π c₀ := h
          have h5 : π a + π b = π c₀ + π c₀ := by
            calc π a + π b = (π b + (π a - π c₀)) + π c₀ := by module
              _ = π c₀ + π c₀ := by rw [h4]
          rw [h5, two_smul]
        simp only [hT, hratio, neg_one_smul, ← hcenter]
        module
      have hc₀P' : π c₀ ∈ P' := Finset.mem_image.mpr ⟨c₀, hc₀P, rfl⟩
      have heven' : Even (P'.erase (π c₀)).card := by
        generalize hz : π c₀ = z
        have hTformz : ∀ y : V, T y = (2 : ℝ) • z - y := fun y => by rw [hTform, hz]
        refine lae_even_card_of_involutive _ T ?_ ?_ ?_
        · intro y; rw [hTformz, hTformz]; module
        · intro y hy
          have hyP' : y ∈ P' := Finset.mem_of_mem_erase hy
          refine Finset.mem_erase.mpr ⟨?_, hTmaps y hyP'⟩
          intro hcon
          rw [hTformz] at hcon
          have : y = z := by
            have h3 : (2 : ℝ) • z = z + y := sub_eq_iff_eq_add.mp hcon
            have h2 : z + y = z + z := by
              conv_rhs => rw [← two_smul ℝ z]
              exact h3.symm
            exact add_left_cancel h2
          exact (Finset.mem_erase.mp hy).1 this
        · intro y hy hcon
          have hyP' : y ∈ P' := Finset.mem_of_mem_erase hy
          rw [hTformz] at hcon
          have : y = z := by
            have h2 : (2 : ℝ) • z = y + y := sub_eq_iff_eq_add.mp hcon
            have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
            simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul,
              smul_add] at h3
            rw [h3]
            module
          exact (Finset.mem_erase.mp hy).1 this
      have hcard : P'.card = (P'.erase (π c₀)).card + 1 :=
        (Finset.card_erase_add_one hc₀P').symm
      obtain ⟨m, hm⟩ := hP_even
      obtain ⟨n, hn⟩ := heven'
      omega

/-- 原文开篇断言：一般方向无碰撞，故 `|S|` 为偶数。
取方向 `w` 不在任何差 `p - q` 张成的直线上（有限条真子空间盖不满 `ℝ³`），
则每条占用直线恰含 `S` 的一点。 -/
theorem lae_card_even (S : Finset V) (hS : lae_is S) : Even S.card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  obtain ⟨w, hw⟩ : ∃ w : V, ∀ p ∈ S, ∀ q ∈ S, w ∉ ℝ ∙ (p - q) := by
    by_contra hcon
    push Not at hcon
    have hcover : ⋃ pq : S × S, ((ℝ ∙ ((pq.1 : V) - pq.2)) : Set V) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro w
      obtain ⟨p, hp, q, hq, hmem⟩ := hcon w
      exact Set.mem_iUnion.mpr ⟨(⟨p, hp⟩, ⟨q, hq⟩), hmem⟩
    obtain ⟨pq, hpq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
    have h1 := finrank_span_finset_le_card (R := ℝ) ({(pq.1 : V) - pq.2} : Finset V)
    simp only [Finset.coe_singleton, Finset.card_singleton] at h1
    have h1' : Module.finrank ℝ (ℝ ∙ ((pq.1 : V) - pq.2)) ≤ 1 := h1
    rw [hpq] at h1'
    simp [finrank_top, Module.finrank_fintype_fun_eq_card] at h1'
  have hw0 : w ≠ 0 := fun h => hw p₀ hp₀ p₀ hp₀ (h ▸ Submodule.zero_mem _)
  have hinj : Set.InjOn (fun p => (Submodule.Quotient.mk p : V ⧸ (ℝ ∙ w))) S := by
    intro p hp q hq hpq
    by_contra hne
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hpq
    obtain ⟨t, ht⟩ := hpq
    have ht0 : t ≠ 0 := fun h => hne (sub_eq_zero.mp (by rw [← ht, h, zero_smul]))
    exact hw p hp q hq (Submodule.mem_span_singleton.mpr
      ⟨t⁻¹, by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩)
  have heven := hS w hw0
  rwa [lae_occ_even, Finset.card_image_of_injOn hinj] at heven

/-- 原文末段推论：假设的 10 点例子中，每张平面至多含 7 点。 -/
theorem lae_ten_plane_le_seven (S : Finset V) (hS : lae_is S)
    (hnc : lae_noncoplanar S) (hcard : S.card = 10)
    (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    (S.filter fun p => φ p = c).card ≤ 7 := by
  have h3 := lae_plane_three S hS hnc φ hφ c
  have hsum : (S.filter fun p => φ p = c).card
      + (S.filter fun p => φ p ≠ c).card = S.card := by
    rw [Finset.card_filter_add_card_filter_not]
  omega

end Lae
