import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# 良序基排除可数 MAD1 / MAD2 族（整题）

原文：`problems/vector-space-mad-choice/paper/WellOrderedBasisNoCountableMAD.md`
（Tachtsis, JSL 87 (2022) §5 问题 (2)）。

整题覆盖范围（原文全部结论）：
* 引理 1：`V` 有良序指标基时，每个子空间 `W` 有由 `W` 与环境基
  一致定义的良序基（指标集为 `κ` 的子集 `J(W)`），域 `F` 无需
  可良序。仓库原有文件只证了这一条，此处沿用其路线并改名。
* 有限维事实 (1)：`U ∩ W` 与 `H` 有限维 ⇒ `U ∩ (W + H)` 有限维。
* §2：可数 AD1 族不是极大的（可扩入新的无限维子空间 `Z`，
  与每个成员交有限维），即不存在可数 MAD1 族。
* §3：可数 AD2 族不是极大的（含旧成员在含 `Z` 的有限子族中
  的 AD2 条件核查），即不存在可数 MAD2 族。

编码说明：序数 `κ` 编码为线性序且 `<` 良基的类型；AD 族以
`ℕ → Submodule F V` 的枚举给出（原文的可数族无重复枚举）；
「有限维」即 `FiniteDimensional F ↥S`。原文的 ZF 一致性/无选择
要点对应为：子空间的基由唯一原像一致定义、递归每步取良序基中
最小编号的可用向量；Lean 底层逻辑是经典的，故形式化的是数学
内容本身。原文明确不决定 §5(1) 与更高基数问题，不在结论之列。

无 sorry、无自定义公理。`noncomputable` 仅出现在限制映射/基的
定义（涉及经典选择与商），非构造实例。
-/

namespace Vmc

variable {F κ V : Type*} [Field F] [LinearOrder κ] [WellFoundedLT κ]
  [AddCommGroup V] [Module F V]

/-! ## 引理 1：子空间的典范良序基 -/

/-- `J(W)`：`W` 中非零向量的最大支撑指标集。 -/
def vmc_J (W : Submodule F (κ →₀ F)) : Set κ :=
  {α | ∃ w ∈ W, w α ≠ 0 ∧ ∀ β, α < β → w β = 0}

/-- 限制映射 `P_W : W → F^(J(W))`。 -/
noncomputable def vmc_restrict (W : Submodule F (κ →₀ F)) :
    W →ₗ[F] (vmc_J W →₀ F) where
  toFun w := Finsupp.subtypeDomain (· ∈ vmc_J W) w.1
  map_add' x y := by
    ext i
    simp [Finsupp.subtypeDomain_apply]
  map_smul' c x := by
    ext i
    simp [Finsupp.subtypeDomain_apply]

@[simp]
theorem vmc_restrict_apply (W : Submodule F (κ →₀ F)) (w : W)
    (i : vmc_J W) : vmc_restrict W w i = w.1 i.1 :=
  Finsupp.subtypeDomain_apply

/-- `P_W` 单射：非零 `w` 的首指标在 `J(W)` 中且系数非零。 -/
theorem vmc_restrict_eq_zero {W : Submodule F (κ →₀ F)} {w : W}
    (hw : vmc_restrict W w = 0) : w = 0 := by
  by_contra hw0
  have hsupp : w.1.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hw0 (Subtype.ext (by simpa using h))
  set α := w.1.support.max' hsupp with hα
  have hαmem : α ∈ w.1.support := Finset.max'_mem _ _
  have hwα : w.1 α ≠ 0 := Finsupp.mem_support_iff.mp hαmem
  have hαJ : α ∈ vmc_J W := by
    refine ⟨w.1, w.2, hwα, fun β hβ => ?_⟩
    by_contra hβ0
    have hβs : β ∈ w.1.support := Finsupp.mem_support_iff.mpr hβ0
    exact absurd (Finset.le_max' _ _ hβs) (not_le.mpr hβ)
  have h0 := congrFun (congrArg DFunLike.coe hw) ⟨α, hαJ⟩
  exact hwα h0

theorem vmc_restrict_injective (W : Submodule F (κ →₀ F)) :
    Function.Injective (vmc_restrict W) := by
  intro a b hab
  have h : vmc_restrict W (a - b) = 0 := by
    have hsub := (vmc_restrict W).map_sub a b
    rw [hab, sub_self] at hsub
    exact hsub
  exact sub_eq_zero.mp (vmc_restrict_eq_zero h)

/-- 每个坐标单位向量在 `P_W` 的像中：对 `α ∈ J(W)` 良基归纳，
归一化首系数为 1，再减去更小坐标向量的有限组合。 -/
theorem vmc_single_mem_range (W : Submodule F (κ →₀ F)) :
    ∀ α : κ, ∀ hα : α ∈ vmc_J W,
      Finsupp.single ⟨α, hα⟩ (1 : F) ∈ LinearMap.range (vmc_restrict W) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have hα' := hα
    obtain ⟨w, hwW, hwα, hwabove⟩ := hα'
    set u : κ →₀ F := (w α)⁻¹ • w with hu
    have huW : u ∈ W := W.smul_mem _ hwW
    have huα : u α = 1 := by
      simp [hu, Finsupp.smul_apply, inv_mul_cancel₀ hwα]
    have huabove : ∀ β, α < β → u β = 0 := by
      intro β hβ
      simp [hu, Finsupp.smul_apply, hwabove β hβ]
    set y : vmc_J W →₀ F :=
      vmc_restrict W ⟨u, huW⟩ - Finsupp.single ⟨α, hα⟩ (1 : F) with hy
    have hy_mem : y ∈ LinearMap.range (vmc_restrict W) := by
      nth_rewrite 1 [← Finsupp.sum_single y]
      apply Submodule.sum_mem
      intro β hβsupp
      have hyβ : y β ≠ 0 := Finsupp.mem_support_iff.mp hβsupp
      have hβne : β ≠ ⟨α, hα⟩ := by
        rintro rfl
        apply hyβ
        simp [hy, huα]
      have hβlt : β.1 < α := by
        rcases lt_trichotomy β.1 α with h | h | h
        · exact h
        · exact absurd (Subtype.ext h) hβne
        · exfalso
          apply hyβ
          have hsingle : Finsupp.single ⟨α, hα⟩ (1 : F) β = 0 :=
            Finsupp.single_eq_of_ne hβne
          simp [hy, huabove β.1 h, hsingle]
      have hsingle : Finsupp.single β (y β)
          = y β • Finsupp.single ⟨β.1, β.2⟩ (1 : F) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle]
      exact Submodule.smul_mem _ _ (ih β.1 hβlt β.2)
    have heq : Finsupp.single ⟨α, hα⟩ (1 : F)
        = vmc_restrict W ⟨u, huW⟩ - y := by
      simp [hy]
    rw [heq]
    exact Submodule.sub_mem _ ⟨⟨u, huW⟩, rfl⟩ hy_mem

/-- `P_W` 满射。 -/
theorem vmc_restrict_surjective (W : Submodule F (κ →₀ F)) :
    Function.Surjective (vmc_restrict W) := by
  intro x
  have hx : x ∈ LinearMap.range (vmc_restrict W) := by
    nth_rewrite 1 [← Finsupp.sum_single x]
    apply Submodule.sum_mem
    intro β _
    have hsingle : Finsupp.single β (x β)
        = x β • Finsupp.single ⟨β.1, β.2⟩ (1 : F) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (vmc_single_mem_range W β.1 β.2)
  exact hx

/-- `P_W` 作为线性同构。 -/
noncomputable def vmc_restrictEquiv (W : Submodule F (κ →₀ F)) :
    W ≃ₗ[F] (vmc_J W →₀ F) :=
  LinearEquiv.ofBijective (vmc_restrict W)
    ⟨vmc_restrict_injective W, vmc_restrict_surjective W⟩

/-- 引理 1（坐标形式）：`W` 的典范基，指标为良序子型 `J(W)`，
基向量是坐标单位向量在 `P_W` 下的唯一原像。 -/
noncomputable def vmc_canonicalBasis (W : Submodule F (κ →₀ F)) :
    Module.Basis (vmc_J W) F W :=
  Finsupp.basisSingleOne.map (vmc_restrictEquiv W).symm

theorem vmc_restrict_canonicalBasis (W : Submodule F (κ →₀ F))
    (α : vmc_J W) :
    vmc_restrict W (vmc_canonicalBasis W α)
      = Finsupp.single α (1 : F) := by
  simp only [vmc_canonicalBasis, Module.Basis.map_apply,
    Finsupp.basisSingleOne]
  exact LinearEquiv.apply_symm_apply (vmc_restrictEquiv W) _

/-- 基向量的唯一性：无选择地一致定义。 -/
theorem vmc_canonicalBasis_unique (W : Submodule F (κ →₀ F))
    (α : vmc_J W) {w : W}
    (hw : vmc_restrict W w = Finsupp.single α (1 : F)) :
    w = vmc_canonicalBasis W α :=
  vmc_restrict_injective W (by rw [hw, vmc_restrict_canonicalBasis])

/-- 引理 1：`V` 有指标 `κ` 的基 `B` 时，每个子空间 `W` 有指标为
`κ` 子集（故良序）的基，由 `W` 与 `B` 一致定义。 -/
noncomputable def vmc_canonicalBasisOfBasis (B : Module.Basis κ F V)
    (W : Submodule F V) :
    Module.Basis (vmc_J (W.map B.repr.toLinearMap)) F W :=
  (vmc_canonicalBasis (W.map B.repr.toLinearMap)).map
    (Submodule.equivMapOfInjective B.repr.toLinearMap
      B.repr.injective W).symm

/-! ## 有限维辅助 -/

/-- 有限维子空间的子空间有限维。 -/
theorem vmc_fd_of_le {S T : Submodule F V} (h : S ≤ T)
    [FiniteDimensional F T] : FiniteDimensional F S := by
  have heq : (S.comap T.subtype).map T.subtype = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, h hx⟩, hx, rfl⟩
  have e := Submodule.equivMapOfInjective T.subtype
    Subtype.val_injective (S.comap T.subtype)
  rw [heq] at e
  exact Module.Finite.equiv e

/-- 有限集张成的子空间有限维。 -/
theorem vmc_fd_span_finite {s : Set V} (hs : s.Finite) :
    FiniteDimensional F (Submodule.span F s) :=
  (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span hs)

/-- 线性无关族落入有限维子空间的指标只有有限个。 -/
theorem vmc_finite_bad {ι : Type*} {b : ι → V}
    (hb : LinearIndependent F b) {S : Submodule F V}
    [FiniteDimensional F S] : {i | b i ∈ S}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨t, ht, hcard⟩ :=
    hinf.exists_subset_card_eq (Module.finrank F S + 1)
  have hli : LinearIndependent F
      (fun i : t => (⟨b i.1, ht i.2⟩ : S)) := by
    apply LinearIndependent.of_comp S.subtype
    exact hb.comp (fun i : t => i.1) Subtype.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at hle
  omega

/-- 有限维事实 (1)：`U ∩ W`、`H` 有限维 ⇒ `U ∩ (W + H)` 有限维。
按原文：映射到 `(W+H)/W`，核为 `U ∩ W`，像为 `H` 的像。 -/
theorem vmc_fd_inf_sup {U W H : Submodule F V}
    [FiniteDimensional F ↥(U ⊓ W)] [FiniteDimensional F H] :
    FiniteDimensional F ↥(U ⊓ (W ⊔ H)) := by
  set S := U ⊓ (W ⊔ H) with hS
  set φ : S →ₗ[F] (V ⧸ W) := W.mkQ.comp S.subtype with hφ
  -- 核有限维：核经包含映射同构于 `U ⊓ W`
  have hker : FiniteDimensional F ↥φ.ker := by
    have heq : φ.ker.map S.subtype = U ⊓ W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyW : y.1 ∈ W := by
          have : φ y = 0 := hy
          simpa [hφ, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] using this
        exact ⟨y.2.1, hyW⟩
      · intro hx
        exact ⟨⟨x, hx.1, Submodule.mem_sup_left hx.2⟩, by
          simp only [hφ, LinearMap.comp_apply, Submodule.subtype_apply,
            Submodule.mkQ_apply, LinearMap.mem_ker]
          exact (Submodule.Quotient.mk_eq_zero W).mpr hx.2, rfl⟩
    have e := Submodule.equivMapOfInjective S.subtype
      Subtype.val_injective φ.ker
    rw [heq] at e
    exact Module.Finite.equiv e.symm
  -- 像有限维：像含于 `H` 在商中的像
  have hrange : FiniteDimensional F ↥φ.range := by
    have hle : φ.range ≤ H.map W.mkQ := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, hw, h, hh, hwh⟩ := Submodule.mem_sup.mp x.2.2
      have : φ x = W.mkQ h := by
        simp only [hφ, LinearMap.comp_apply, Submodule.subtype_apply]
        rw [← hwh, map_add]
        simp [Submodule.mkQ_apply, hw]
      rw [this]
      exact ⟨h, hh, rfl⟩
    have hfd : FiniteDimensional F ↥(H.map W.mkQ) := by
      have heq : H.map W.mkQ
          = LinearMap.range (W.mkQ.comp H.subtype) := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      rw [heq]
      exact Module.Finite.range _
    exact vmc_fd_of_le hle
  -- 核与像有限维 ⇒ 定义域有限维
  have hexact : Function.Exact φ.ker.subtype φ.rangeRestrict := by
    intro x
    constructor
    · intro hx
      have : φ x = 0 := by
        have h := congrArg Subtype.val hx
        simpa using h
      exact ⟨⟨x, this⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      ext
      simp [y.2]
  exact Module.Finite.of_exact hexact
    (LinearMap.surjective_rangeRestrict φ)

/-! ## 递归选取 -/

/-- 依赖前项的递归：`P n p x` 只依赖 `p` 在 `< n` 处的值时，
存在序列 `v` 使每步 `P n v (v n)`。 -/
def vmc_seq {ι : Type*} [Zero ι] (pick : ℕ → (ℕ → ι) → ι) (n : ℕ) : ι :=
  pick n (fun i => if h : i < n then vmc_seq pick i else 0)
termination_by n

theorem vmc_exists_seq {P : ℕ → (ℕ → V) → V → Prop}
    (hdep : ∀ n p q x, (∀ i < n, p i = q i) → P n p x → P n q x)
    (h : ∀ n p, ∃ x, P n p x) :
    ∃ v : ℕ → V, ∀ n, P n v (v n) := by
  choose pick hpick using h
  refine ⟨vmc_seq pick, fun n => ?_⟩
  have hn : vmc_seq pick n
      = pick n (fun i => if h : i < n then vmc_seq pick i else 0) := by
    rw [vmc_seq]
  rw [hn]
  apply hdep n (fun i => if h : i < n then vmc_seq pick i else 0)
    (vmc_seq pick)
  · intro i hi
    show (if h : i < n then vmc_seq pick i else 0) = vmc_seq pick i
    rw [dif_pos hi]
  · exact hpick n _

/-- 在 `W` 的典范良序基中取最小编号、避开有限个排除子空间的
基向量。排除条件：每个排除子空间与 `W` 的交有限维，`W` 本身
无限维。 -/
theorem vmc_exists_least_good (B : Module.Basis κ F V)
    {W : Submodule F V} (hW : ¬ FiniteDimensional F W)
    (𝒯 : Finset (Submodule F V))
    (h𝒯 : ∀ T ∈ 𝒯, FiniteDimensional F ↥(W ⊓ T)) :
    ∃ α : vmc_J (W.map B.repr.toLinearMap),
      (∀ T ∈ 𝒯, ((vmc_canonicalBasisOfBasis B W α : W) : V) ∉ T) ∧
      ∀ β < α, ∃ T ∈ 𝒯,
        ((vmc_canonicalBasisOfBasis B W β : W) : V) ∈ T := by
  set b := fun α => ((vmc_canonicalBasisOfBasis B W α : W) : V) with hb
  have hli : LinearIndependent F b := by
    have h1 := (vmc_canonicalBasisOfBasis B W).linearIndependent.map'
      W.subtype (Submodule.ker_subtype W)
    exact h1
  have hbW : ∀ α, b α ∈ W := fun α =>
    (vmc_canonicalBasisOfBasis B W α).2
  -- 指标集无限
  have hinf : Infinite (vmc_J (W.map B.repr.toLinearMap)) := by
    rcases finite_or_infinite (vmc_J (W.map B.repr.toLinearMap)) with
      hfin | hinf
    · haveI := hfin
      exfalso
      apply hW
      have hfg : (⊤ : Submodule F W).FG := by
        rw [← (vmc_canonicalBasisOfBasis B W).span_eq]
        exact Submodule.fg_span (Set.finite_range _)
      exact Module.finite_def.mpr hfg
    · exact hinf
  -- 坏指标有限
  have hbad : {α | ∃ T ∈ 𝒯, b α ∈ T}.Finite := by
    have hunion : {α | ∃ T ∈ 𝒯, b α ∈ T}
        = ⋃ T ∈ 𝒯, {α | b α ∈ W ⊓ T} := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Submodule.mem_inf]
      constructor
      · rintro ⟨T, hT, hαT⟩
        exact ⟨T, hT, hbW α, hαT⟩
      · rintro ⟨T, hT, -, hαT⟩
        exact ⟨T, hT, hαT⟩
    rw [hunion]
    apply Set.Finite.biUnion (Finset.finite_toSet 𝒯)
    intro T hT
    haveI := h𝒯 T hT
    exact vmc_finite_bad hli
  -- 好指标非空，取最小者
  have hgood : {α | ∀ T ∈ 𝒯, b α ∉ T}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hbad.not_infinite
    have : {α | ∃ T ∈ 𝒯, b α ∈ T} = Set.univ := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_contra hα
      push_neg at hα
      have : α ∈ {α | ∀ T ∈ 𝒯, b α ∉ T} := hα
      rw [hempty] at this
      exact this
    rw [this]
    exact Set.infinite_univ
  refine ⟨WellFoundedLT.min _ hgood,
    WellFounded.min_mem wellFounded_lt _ hgood, fun β hβ => ?_⟩
  by_contra hβgood
  push_neg at hβgood
  exact WellFounded.not_lt_min wellFounded_lt _
    (hβgood : β ∈ {α | ∀ T ∈ 𝒯, b α ∉ T}) hβ

/-! ## 线性组合的最大指标论证 -/

/-- 若线性组合落在 `S` 中且最大指标为 `m`，则 `v m` 落在
`S + ⟨v j : j < m⟩` 中。 -/
theorem vmc_mem_sup_of_combination {v : ℕ → V} {S : Submodule F V}
    {f : ℕ →₀ F} (hf : f ≠ 0)
    (hm : ∀ j ∈ f.support, j ≤ f.support.max' (by
      rwa [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]))
    (hz : Finsupp.linearCombination F v f ∈ S) :
    v (f.support.max' (by
      rwa [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]))
      ∈ S ⊔ Submodule.span F (v '' {j | j <
        f.support.max' (by
          rwa [Finset.nonempty_iff_ne_empty, Ne,
            Finsupp.support_eq_empty])}) := by
  set m := f.support.max' (by
    rwa [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty])
    with hmdef
  have hm_mem : m ∈ f.support := Finset.max'_mem _ _
  have hfm : f m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hz
  have hsplit := Finset.add_sum_erase f.support
    (fun j => f j • v j) hm_mem
  -- f m • v m = 总和 - 其余项
  have hmem : f m • v m ∈ S ⊔ Submodule.span F (v '' {j | j < m}) := by
    have hrest : (∑ j ∈ f.support.erase m, f j • v j)
        ∈ Submodule.span F (v '' {j | j < m}) := by
      apply Submodule.sum_mem
      intro j hj
      have hj_supp : j ∈ f.support := Finset.mem_of_mem_erase hj
      have hj_ne : j ≠ m := Finset.ne_of_mem_erase hj
      have hj_lt : j < m := lt_of_le_of_ne (hm j hj_supp) hj_ne
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, hj_lt, rfl⟩)
    have heq : f m • v m
        = (∑ j ∈ f.support, f j • v j)
          - ∑ j ∈ f.support.erase m, f j • v j := by
      rw [← hsplit]
      abel
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left hz)
      (Submodule.mem_sup_right hrest)
  have := Submodule.smul_mem _ (f m)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hfm, one_smul] at this

/-- 每步避开先前张成 ⇒ 线性无关。 -/
theorem vmc_linearIndependent_of_notMem {v : ℕ → V}
    (hv : ∀ n, v n ∉ Submodule.span F (v '' {j | j < n})) :
    LinearIndependent F v := by
  rw [linearIndependent_iff]
  intro f hf
  by_contra hf0
  have hmem := vmc_mem_sup_of_combination (S := (⊥ : Submodule F V))
    hf0 (fun j hj => Finset.le_max' _ _ hj) (by rw [hf]; exact Submodule.zero_mem _)
  rw [bot_sup_eq] at hmem
  exact hv _ hmem

/-- 关键包含：`z ∈ Z ∩ S` 且每个 `m > i` 的 `v m` 都避开
`S + ⟨v j : j < m⟩`，则 `z ∈ ⟨v j : j ≤ i⟩`。 -/
theorem vmc_mem_span_le {v : ℕ → V} {S : Submodule F V} {i : ℕ}
    (hv : ∀ m > i, v m ∉ S ⊔ Submodule.span F (v '' {j | j < m}))
    {z : V} (hzZ : z ∈ Submodule.span F (Set.range v)) (hzS : z ∈ S) :
    z ∈ Submodule.span F (v '' {j | j ≤ i}) := by
  rw [← Finsupp.range_linearCombination] at hzZ
  obtain ⟨f, rfl⟩ := hzZ
  by_cases hf : f = 0
  · simp [hf]
  · set m := f.support.max' (by
      rwa [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty])
      with hmdef
    by_cases hmi : m ≤ i
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      apply Submodule.sum_mem
      intro j hj
      have hj_le : j ≤ i :=
        le_trans (Finset.le_max' _ _ hj) hmi
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, hj_le, rfl⟩)
    · exfalso
      exact hv m (lt_of_not_ge hmi)
        (vmc_mem_sup_of_combination hf
          (fun j hj => Finset.le_max' _ _ hj) hzS)

/-- `Z = ⟨v n⟩` 无限维（`v` 线性无关）。 -/
theorem vmc_not_fd_span_range {v : ℕ → V}
    (hv : LinearIndependent F v) :
    ¬ FiniteDimensional F (Submodule.span F (Set.range v)) := by
  intro hfd
  haveI := hfd
  have hfin := vmc_finite_bad hv (S := Submodule.span F (Set.range v))
  have huniv : {n | v n ∈ Submodule.span F (Set.range v)} = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact Submodule.subset_span ⟨n, rfl⟩
  rw [huniv] at hfin
  exact hfin.not_infinite Set.infinite_univ

/-! ## AD1 / AD2 定义与主定理 -/

/-- AD1 族（枚举形式）：成员无限维、两两交有限维。 -/
def vmc_AD1 (W : ℕ → Submodule F V) : Prop :=
  (∀ n, ¬ FiniteDimensional F (W n)) ∧
  ∀ i j, i ≠ j → FiniteDimensional F ↥(W i ⊓ W j)

/-- AD2 族（枚举形式）：成员无限维，每个有限非空子族中每个成员
与其它成员之和的交有限维。 -/
def vmc_AD2 (W : ℕ → Submodule F V) : Prop :=
  (∀ n, ¬ FiniteDimensional F (W n)) ∧
  ∀ J : Set ℕ, J.Finite → J.Nonempty → ∀ i ∈ J,
    FiniteDimensional F ↥(W i ⊓ ⨆ j ∈ J \ {i}, W j)

/-- §2：可数 AD1 族不是极大的。 -/
theorem vmc_ad1_not_maximal (B : Module.Basis κ F V)
    {W : ℕ → Submodule F V} (hW : vmc_AD1 W) :
    ∃ Z : Submodule F V, ¬ FiniteDimensional F Z ∧
      (∀ i, FiniteDimensional F ↥(Z ⊓ W i)) ∧ ∀ i, Z ≠ W i := by
  obtain ⟨hinf, hpair⟩ := hW
  -- 递归选取 v n
  have hstep : ∀ n p, ∃ x, x ∈ W n ∧
      x ∉ Submodule.span F (p '' {j | j < n}) ∧
      ∀ i < n, x ∉ W i ⊔ Submodule.span F (p '' {j | j < n}) := by
    intro n p
    set H := Submodule.span F (p '' {j | j < n}) with hH
    have hHfd : FiniteDimensional F H :=
      vmc_fd_span_finite ((Set.finite_lt_nat n).image p)
    haveI := hHfd
    set 𝒯 := insert H ((Finset.range n).image
      (fun i => W i ⊔ H)) with h𝒯def
    have h𝒯 : ∀ T ∈ 𝒯, FiniteDimensional F ↥(W n ⊓ T) := by
      intro T hT
      simp only [h𝒯def, Finset.mem_insert, Finset.mem_image,
        Finset.mem_range] at hT
      rcases hT with rfl | ⟨i, hi, rfl⟩
      · exact vmc_fd_of_le inf_le_right
      · haveI : FiniteDimensional F ↥(W n ⊓ W i) :=
          hpair n i (ne_of_gt hi)
        exact vmc_fd_inf_sup
    obtain ⟨α, hα, -⟩ := vmc_exists_least_good B (hinf n) 𝒯 h𝒯
    refine ⟨((vmc_canonicalBasisOfBasis B (W n) α : W n) : V),
      (vmc_canonicalBasisOfBasis B (W n) α).2, ?_, ?_⟩
    · exact hα H (by simp [h𝒯def])
    · intro i hi
      exact hα (W i ⊔ H) (by
        simp only [h𝒯def, Finset.mem_insert, Finset.mem_image,
          Finset.mem_range]
        exact Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨v, hv⟩ := vmc_exists_seq (P := fun n p x => x ∈ W n ∧
      x ∉ Submodule.span F (p '' {j | j < n}) ∧
      ∀ i < n, x ∉ W i ⊔ Submodule.span F (p '' {j | j < n}))
    (by
      intro n p q x hpq hx
      have himg : p '' {j | j < n} = q '' {j | j < n} := by
        ext y
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, hj, (hpq j hj).symm⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, hj, hpq j hj⟩
      rwa [himg] at hx)
    hstep
  set Z := Submodule.span F (Set.range v) with hZ
  have hli : LinearIndependent F v :=
    vmc_linearIndependent_of_notMem (fun n => (hv n).2.1)
  have hZinf : ¬ FiniteDimensional F Z := vmc_not_fd_span_range hli
  have hZinter : ∀ i, FiniteDimensional F ↥(Z ⊓ W i) := by
    intro i
    haveI : FiniteDimensional F
        ↥(Submodule.span F (v '' {j | j ≤ i})) :=
      vmc_fd_span_finite ((Set.finite_le_nat i).image v)
    exact vmc_fd_of_le (fun z hz =>
      vmc_mem_span_le (S := W i) (i := i)
        (fun m hm => (hv m).2.2 i hm) hz.1 hz.2)
  exact ⟨Z, hZinf, hZinter, fun i hZi => by
    have hfd := hZinter i
    rw [hZi, inf_idem] at hfd
    exact hZinf (hZi ▸ hfd)⟩

/-- §3：可数 AD2 族不是极大的。 -/
theorem vmc_ad2_not_maximal (B : Module.Basis κ F V)
    {W : ℕ → Submodule F V} (hW : vmc_AD2 W) :
    ∃ Z : Submodule F V, ¬ FiniteDimensional F Z ∧
      (∀ J : Set ℕ, J.Finite → J.Nonempty →
        FiniteDimensional F ↥(Z ⊓ ⨆ j ∈ J, W j) ∧
        ∀ i ∈ J, FiniteDimensional F
          ↥(W i ⊓ ((⨆ j ∈ J \ {i}, W j) ⊔ Z))) ∧
      ∀ i, Z ≠ W i := by
  obtain ⟨hinf, had2⟩ := hW
  -- 递归选取 v n：避开先前成员之和
  have hstep : ∀ n (_p : ℕ → V), ∃ x, x ∈ W n ∧
      x ∉ ⨆ j ∈ {j | j < n}, W j := by
    intro n p
    have hfd : FiniteDimensional F ↥(W n ⊓ ⨆ j ∈ {j | j < n}, W j) := by
      have h := had2 {j | j ≤ n} (Set.finite_le_nat n)
        ⟨n, le_refl n⟩ n (le_refl n)
      have hset : {j | j ≤ n} \ {n} = {j | j < n} := by
        ext j
        simp [lt_iff_le_and_ne]
      rwa [hset] at h
    obtain ⟨α, hα, -⟩ := vmc_exists_least_good B (hinf n)
      {⨆ j ∈ {j | j < n}, W j} (by
        intro T hT
        simp only [Finset.mem_singleton] at hT
        rw [hT]
        exact hfd)
    exact ⟨((vmc_canonicalBasisOfBasis B (W n) α : W n) : V),
      (vmc_canonicalBasisOfBasis B (W n) α).2,
      hα _ (Finset.mem_singleton_self _)⟩
  obtain ⟨v, hv⟩ := vmc_exists_seq (P := fun n _ x => x ∈ W n ∧
      x ∉ ⨆ j ∈ {j | j < n}, W j)
    (fun n p q x _ hx => hx) hstep
  set Z := Submodule.span F (Set.range v) with hZ
  have hHle : ∀ n, Submodule.span F (v '' {j | j < n})
      ≤ ⨆ j ∈ {j | j < n}, W j := by
    intro n
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hj (hv j).1)
  have hli : LinearIndependent F v :=
    vmc_linearIndependent_of_notMem (fun n hmem =>
      (hv n).2 (hHle n hmem))
  have hZinf : ¬ FiniteDimensional F Z := vmc_not_fd_span_range hli
  -- (4)：Z 与有限子族之和的交含于先前有限张成
  have hkey : ∀ J : Set ℕ, J.Finite → J.Nonempty →
      ∃ m, Z ⊓ (⨆ j ∈ J, W j)
        ≤ Submodule.span F (v '' {j | j ≤ m}) := by
    intro J hJfin hJne
    obtain ⟨m, hm⟩ := hJfin.bddAbove
    refine ⟨m, fun z hz => ?_⟩
    apply vmc_mem_span_le (S := ⨆ j ∈ J, W j) (i := m) _ hz.1 hz.2
    intro k hk hmem
    apply (hv k).2
    have hle1 : (⨆ j ∈ J, W j) ≤ ⨆ j ∈ {j | j < k}, W j :=
      iSup₂_le fun j hj => by
        have hjm : j ≤ m := hm hj
        have hjk : j < k := hjm.trans_lt hk
        exact le_iSup₂ (f := fun a (_ : a < k) => W a) j hjk
    have hle2 : Submodule.span F (v '' {j | j < k})
        ≤ ⨆ j ∈ {j | j < k}, W j := hHle k
    exact sup_le hle1 hle2 hmem
  refine ⟨Z, hZinf, ?_, ?_⟩
  · intro J hJfin hJne
    obtain ⟨m, hmkey⟩ := hkey J hJfin hJne
    haveI : FiniteDimensional F
        ↥(Submodule.span F (v '' {j | j ≤ m})) :=
      vmc_fd_span_finite ((Set.finite_le_nat m).image v)
    constructor
    · exact vmc_fd_of_le hmkey
    · intro i hiJ
      -- (5)：旧成员的交含于 W i ∩ (U i + H)
      haveI : FiniteDimensional F
          ↥(W i ⊓ ⨆ j ∈ J \ {i}, W j) := had2 J hJfin hJne i hiJ
      haveI : FiniteDimensional F
          ↥(W i ⊓ ((⨆ j ∈ J \ {i}, W j)
            ⊔ Submodule.span F (v '' {j | j ≤ m}))) :=
        vmc_fd_inf_sup
      apply vmc_fd_of_le (T := W i ⊓ ((⨆ j ∈ J \ {i}, W j)
        ⊔ Submodule.span F (v '' {j | j ≤ m})))
      intro x hx
      refine ⟨hx.1, ?_⟩
      obtain ⟨u, hu, z, hzZ, huz⟩ := Submodule.mem_sup.mp hx.2
      have hzH : z ∈ Submodule.span F (v '' {j | j ≤ m}) := by
        apply hmkey
        constructor
        · exact hzZ
        · have hzi : z = x - u := by rw [← huz]; abel
          rw [hzi]
          apply Submodule.sub_mem
          · exact Submodule.mem_iSup_of_mem i
              (Submodule.mem_iSup_of_mem hiJ hx.1)
          · have hle : (⨆ j ∈ J \ {i}, W j) ≤ ⨆ j ∈ J, W j :=
              iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ J) => W j) j hj.1
            exact hle hu
      exact Submodule.mem_sup.mpr ⟨u, hu, z, hzH, huz⟩
  · intro i hZi
    have hfd : FiniteDimensional F ↥(Z ⊓ W i) := by
      obtain ⟨m, hm⟩ := hkey {i} (Set.finite_singleton i) ⟨i, rfl⟩
      have hsup : (⨆ j ∈ ({i} : Set ℕ), W j) = W i := by
        simp
      rw [hsup] at hm
      haveI : FiniteDimensional F
          ↥(Submodule.span F (v '' {j | j ≤ m})) :=
        vmc_fd_span_finite ((Set.finite_le_nat m).image v)
      exact vmc_fd_of_le hm
    rw [hZi, inf_idem] at hfd
    exact hZinf (hZi ▸ hfd)

end Vmc
