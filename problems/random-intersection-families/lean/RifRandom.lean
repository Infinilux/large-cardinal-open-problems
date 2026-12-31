import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.SetTheory.Cardinal.Basic

/-!
# 随机 Horn 规则模型与通用有限闭包族（整题）

原文：`problems/random-intersection-families/paper/SupplementRandomIntersectionFamilies.md`
（Infinilux/xiaoti-kuangzuo）。仓库原有 `lean/HornClosure.lean` 只形式化了
确定性闭包性质；本文件补全整题：随机激活、扩张性质几乎必然成立、
通用性、超齐性与几乎必然唯一性。

覆盖范围（与原文逐段对应）：
- 构造段：块函数 `b` 取最弱强度假设（初始段有限、每种正块大小无穷多次出现；
  原文 `|Pₙ| = 1 + ν₂(n+1)` 已构造为实例 `Blocks.paperBlocks`）；合格规则 `U → j`（`U` 有限非空、
  `j ∉ U`、`b j ≤ b(U)`）独立激活，概率同块 `1/2`、旧点 `2^{-j-2}`；
  闭包族可数、交封闭、有向、并为 `ℕ`、`c(∅) = ∅`（对每个结果成立）。
- 扩张性质段：每个固定有限扩张任务，成功块事件概率有与块指标无关的
  正下界 `ε(A,m)`（原文公式的下界版本），不同块事件独立，
  由第二 Borel–Cantelli 引理几乎必然有无穷多个成功块；
  任务可数，交集仍几乎必然，扩张性质对整个实现族成立。
- 通用性、超齐性、唯一性段：往返论证对任意两个满足扩张性质的
  可数无限点集闭包系统给出点诱导同构，并可延拓有限部分同构；
  故几乎每个随机结果给出同一个通用超齐性闭包族（至点诱导同构）。

编码说明：有限交封闭族用其有限闭包算子呈现（固定点集即该族）；
扩张模式用有限族 `ℱ` 编码以保证任务可数。无 sorry、无自定义公理。
-/

namespace Rif

universe u v w

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal

/-- 有限闭包系统：有限集上的闭包算子。固定点集即有限交封闭族。 -/
structure System (α : Type*) where
  cl : Finset α → Finset α
  subset_cl : ∀ S, S ⊆ cl S
  cl_mono : ∀ {U V}, U ⊆ V → cl U ⊆ cl V
  cl_idem : ∀ S, cl (cl S) = cl S
  cl_empty : cl ∅ = ∅

namespace System

variable {α : Type u} {β : Type v} {γ : Type w} [DecidableEq α] [DecidableEq β] (S : System α) (T : System β)

/-- 闭集：闭包的固定点，即族成员。 -/
def Closed (A : Finset α) : Prop := S.cl A = A

theorem closed_cl (A : Finset α) : S.Closed (S.cl A) := S.cl_idem A

theorem closed_empty : S.Closed ∅ := S.cl_empty

/-- 交封闭：两闭集之交闭。 -/
theorem closed_inter {A B : Finset α} (hA : S.Closed A) (hB : S.Closed B) :
    S.Closed (A ∩ B) := by
  apply Finset.Subset.antisymm _ (S.subset_cl _)
  have h1 : S.cl (A ∩ B) ⊆ A := by
    have h : S.cl (A ∩ B) ⊆ S.cl A := S.cl_mono Finset.inter_subset_left; rwa [hA] at h
  have h2 : S.cl (A ∩ B) ⊆ B := by
    have h : S.cl (A ∩ B) ⊆ S.cl B := S.cl_mono Finset.inter_subset_right; rwa [hB] at h
  exact Finset.subset_inter h1 h2

/-- 有向：`cl (A ∪ B)` 同时含两闭集。 -/
theorem directed (A B : Finset α) :
    ∃ C, S.Closed C ∧ A ⊆ C ∧ B ⊆ C :=
  ⟨S.cl (A ∪ B), S.closed_cl _, (Finset.subset_union_left).trans (S.subset_cl _),
    (Finset.subset_union_right).trans (S.subset_cl _)⟩

/-- 有限扩张模式：顶集 `X` 上的闭包算子（只看 `X` 的子集）。 -/
def Pattern (p : Finset α → Finset α) (X : Finset α) : Prop :=
  (∀ V ⊆ X, V ⊆ p V) ∧ (∀ V ⊆ X, ∀ W ⊆ X, V ⊆ W → p V ⊆ p W) ∧
  (∀ V ⊆ X, p (p V) = p V) ∧ p ∅ = ∅ ∧ (∀ V ⊆ X, p V ⊆ X)

/-- 扩张性质：旧闭集 `A` 上的模式与系统一致时，可在新点上实现，
实现由固定 `A` 的全双射给出。 -/
def Ext : Prop :=
  ∀ (A X : Finset α) (p : Finset α → Finset α), A ⊆ X → S.Closed A →
    Pattern p X → (∀ V ⊆ A, p V = S.cl V) →
    ∃ g : α → α, ∃ hg : Function.Bijective g, (∀ a ∈ A, g a = a) ∧
      ∀ V ⊆ X, S.cl (V.map ⟨g, hg.injective⟩) = (p V).map ⟨g, hg.injective⟩

/-- 部分同构：双射 `f` 在闭集 `A` 上保持闭包。 -/
def Preserves {f : α → β} (hf : Function.Bijective f) (A : Finset α) : Prop :=
  ∀ U ⊆ A, T.cl (U.map ⟨f, hf.injective⟩) = (S.cl U).map ⟨f, hf.injective⟩

/-- 全局保持闭包。 -/
def GlobalPreserves {f : α → β} (hf : Function.Bijective f) : Prop :=
  ∀ U, T.cl (U.map ⟨f, hf.injective⟩) = (S.cl U).map ⟨f, hf.injective⟩

theorem map_map_eq {f : α → β} {g : β → γ} {h : α → γ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) {U : Finset α}
    (hfg : ∀ a ∈ U, g (f a) = h a) :
    (U.map ⟨f, hf⟩).map ⟨g, hg⟩ = U.map ⟨h, hh⟩ := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (hfg a ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hfg a ha⟩

theorem map_id_emb {U : Finset α} :
    U.map ⟨id, Function.injective_id⟩ = U := by ext y; simp

theorem map_congr_emb {f g : α → β} (hf : Function.Injective f)
    (hg : Function.Injective g) {U : Finset α} (h : ∀ a ∈ U, f a = g a) :
    U.map ⟨f, hf⟩ = U.map ⟨g, hg⟩ := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (h a ha).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, h a ha⟩

/-- 逆映射保持闭包。 -/
theorem preserves_inv {f : α → β} (hf : Function.Bijective f) {A : Finset α}
    (h : S.Preserves T hf A) :
    T.Preserves S (Equiv.ofBijective f hf).symm.bijective
      (A.map ⟨f, hf.injective⟩) := by
  intro V hV
  set e := Equiv.ofBijective f hf with he
  set U := V.map ⟨e.symm, e.symm.injective⟩ with hU
  have hUA : U ⊆ A := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨a₀, ha₀, hfa₀⟩ := Finset.mem_map.mp (hV hv)
    have hthis : e.symm v = a₀ := by
      have hfa₀' : f a₀ = v := hfa₀
      rw [← hfa₀']
      have h := e.symm_apply_apply a₀
      simpa [e, Equiv.ofBijective] using h
    show e.symm v ∈ A
    rw [hthis]; exact ha₀
  have hUV : U.map ⟨f, hf.injective⟩ = V := by
    rw [hU, map_map_eq _ _ Function.injective_id (fun v _ => by
      show f (e.symm v) = v
      have : e (e.symm v) = v := e.apply_symm_apply v
      simpa [e, Equiv.ofBijective] using this), map_id_emb]
  have h1 := h U hUA
  rw [hUV] at h1
  have h2 := congrArg (Finset.map ⟨e.symm, e.symm.injective⟩) h1
  rw [map_map_eq _ _ Function.injective_id (fun a _ => by
    show e.symm (f a) = a
    have : e.symm (e a) = a := e.symm_apply_apply a
    simpa [e, Equiv.ofBijective] using this), map_id_emb] at h2
  exact h2.symm

/-- 往返论证的 forth 步：把新点 `x` 的闭包纳入部分同构定义域。 -/
theorem forth (hT : T.Ext) {f : α → β} (hf : Function.Bijective f)
    {A : Finset α} (hA : S.Closed A) (hpres : S.Preserves T hf A) (x : α) :
    ∃ g : α → β, ∃ hg : Function.Bijective g, (∀ a ∈ A, g a = f a) ∧
      S.Preserves T hg (S.cl (A ∪ {x})) ∧ x ∈ S.cl (A ∪ {x}) := by
  classical
  set A₁ := S.cl (A ∪ {x}) with hA₁
  have hAA₁ : A ⊆ A₁ :=
    Finset.subset_union_left.trans (S.subset_cl _)
  have hxA₁ : x ∈ A₁ :=
    S.subset_cl _ (Finset.mem_union_right _ (Finset.mem_singleton_self x))
  set femb : α ↪ β := ⟨f, hf.injective⟩ with hfemb
  set X' := A₁.map femb with hX'
  set A' := A.map femb with hA'
  -- 模式：把 `S` 在 `A₁` 上的闭包经 `f` 搬到 `X'`
  set p : Finset β → Finset β :=
    fun V => (S.cl (A₁.filter (fun a => f a ∈ V))).map femb with hp
  have hfilter_map : ∀ U ⊆ A₁, A₁.filter (fun a => f a ∈ U.map femb) = U := by
    intro U hU
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha₁, hfa⟩
      obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hfa
      have : a = u := hf.injective hfu.symm
      rwa [this]
    · intro ha
      exact ⟨hU ha, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
  have hp_map : ∀ U ⊆ A₁, p (U.map femb) = (S.cl U).map femb := by
    intro U hU; rw [hp]; simp only [hfilter_map U hU]
  have hA'closed : T.Closed A' := by
    have h1 := hpres A (Finset.Subset.refl A)
    rw [hA] at h1; exact h1
  have hpattern : Pattern p X' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro V hV y hy
      obtain ⟨a, ha₁, rfl⟩ := Finset.mem_map.mp (hV hy)
      refine Finset.mem_map.mpr ⟨a, S.subset_cl _ ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨ha₁, hy⟩
    · intro V _ W _ hVW
      apply Finset.map_subset_map.mpr
      apply S.cl_mono
      intro a ha
      obtain ⟨ha₁, hfa⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha₁, hVW hfa⟩
    · intro V hV
      have hfil : A₁.filter (fun a => f a ∈ p V) =
          S.cl (A₁.filter (fun a => f a ∈ V)) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha₁, hfa⟩
          obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hfa
          have : a = u := hf.injective hfu.symm
          rwa [this]
        · intro ha
          have ha₁ : a ∈ A₁ := by
            have h := S.cl_mono (Finset.filter_subset (fun a => f a ∈ V) A₁) ha
            rwa [hA₁, S.cl_idem] at h
          exact ⟨ha₁, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
      show (S.cl (A₁.filter (fun a => f a ∈ p V))).map femb = p V
      rw [hfil, S.cl_idem]
    · show (S.cl (A₁.filter (fun a => f a ∈ (∅ : Finset β)))).map femb = ∅
      have hfil0 : A₁.filter (fun a => f a ∈ (∅ : Finset β)) = ∅ :=
        Finset.eq_empty_of_forall_notMem
          (fun a ha => Finset.notMem_empty _ (Finset.mem_filter.mp ha).2)
      rw [hfil0, S.cl_empty]; simp
    · intro V _
      apply Finset.map_subset_map.mpr
      have h := S.cl_mono (Finset.filter_subset (fun a => f a ∈ V) A₁)
      rwa [hA₁, S.cl_idem] at h
  have hagree : ∀ V ⊆ A', p V = T.cl V := by
    intro V hV
    have hfilA : A₁.filter (fun a => f a ∈ V) ⊆ A := by
      intro a ha
      obtain ⟨ha₁, hfa⟩ := Finset.mem_filter.mp ha
      obtain ⟨a₀, ha₀, hfa₀⟩ := Finset.mem_map.mp (hV hfa)
      have : a = a₀ := hf.injective hfa₀.symm
      rwa [this]
    have hVeq : V = (A₁.filter (fun a => f a ∈ V)).map femb := by
      ext y
      constructor
      · intro hy
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp (hV hy)
        exact Finset.mem_map.mpr
          ⟨a₀, Finset.mem_filter.mpr ⟨hAA₁ ha₀, hy⟩, rfl⟩
      · intro hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp ha).2
    show (S.cl (A₁.filter (fun a => f a ∈ V))).map femb = T.cl V
    conv_rhs => rw [hVeq]
    exact (hpres _ hfilA).symm
  obtain ⟨g₀, hg₀, hid, hreal⟩ :=
    hT A' X' p (Finset.map_subset_map.mpr hAA₁) hA'closed hpattern hagree
  refine ⟨g₀ ∘ f, hg₀.comp hf, fun a ha => hid (f a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩), ?_, hxA₁⟩
  intro U hU
  have hmap : U.map ⟨g₀ ∘ f, (hg₀.comp hf).injective⟩ =
      (U.map femb).map ⟨g₀, hg₀.injective⟩ :=
    (map_map_eq (f := f) (g := g₀) (h := g₀ ∘ f) _ _ _ (fun a _ => rfl)).symm
  have hmap2 : (S.cl U).map ⟨g₀ ∘ f, (hg₀.comp hf).injective⟩ =
      ((S.cl U).map femb).map ⟨g₀, hg₀.injective⟩ :=
    (map_map_eq (f := f) (g := g₀) (h := g₀ ∘ f) _ _ _ (fun a _ => rfl)).symm
  rw [hmap, hmap2, hreal _ (Finset.map_subset_map.mpr hU), hp_map U hU]

/-- 往返一步：同时纳入定义域新点 `x` 与值域新点 `y`。 -/
theorem step (hS : S.Ext) (hT : T.Ext) {f : α → β} (hf : Function.Bijective f)
    {A : Finset α} (hA : S.Closed A) (hpres : S.Preserves T hf A) (x : α) (y : β) :
    ∃ (A₂ : Finset α) (g : α → β) (hg : Function.Bijective g),
      A ⊆ A₂ ∧ S.Closed A₂ ∧ S.Preserves T hg A₂ ∧
      (∀ a ∈ A, g a = f a) ∧ x ∈ A₂ ∧ y ∈ A₂.map ⟨g, hg.injective⟩ := by
  classical
  obtain ⟨f₁, hf₁, hagree₁, hpres₁, hx₁⟩ := S.forth T hT hf hA hpres x
  set A₁ := S.cl (A ∪ {x}) with hA₁
  set A₁' := A₁.map ⟨f₁, hf₁.injective⟩ with hA₁'
  have hA₁closed : S.Closed A₁ := S.closed_cl _
  have hA₁'closed : T.Closed A₁' := by
    have h1 := hpres₁ A₁ (Finset.Subset.refl A₁)
    rw [hA₁closed] at h1; exact h1
  have hpres₁inv := S.preserves_inv T hf₁ hpres₁
  obtain ⟨h, hh, hagreeh, hpresh, hy₁⟩ :=
    T.forth S hS (Equiv.ofBijective f₁ hf₁).symm.bijective hA₁'closed hpres₁inv y
  set B₁ := T.cl (A₁' ∪ {y}) with hB₁
  set A₂ := B₁.map ⟨h, hh.injective⟩ with hA₂
  set e := Equiv.ofBijective h hh with he
  refine ⟨A₂, e.symm, e.symm.bijective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A ⊆ A₁ ⊆ A₂
    intro a ha
    have ha₁ : a ∈ A₁ :=
      (Finset.subset_union_left.trans (S.subset_cl _)) ha
    have hfa : f₁ a ∈ A₁' := Finset.mem_map.mpr ⟨a, ha₁, rfl⟩
    have hha : h (f₁ a) = a := by
      rw [hagreeh _ hfa]; exact (Equiv.ofBijective f₁ hf₁).symm_apply_apply a
    rw [hA₂]
    exact Finset.mem_map.mpr
      ⟨f₁ a, (Finset.subset_union_left.trans (T.subset_cl _)) hfa, hha⟩
  · -- A₂ 闭
    have h1 := hpresh B₁ (Finset.Subset.refl B₁)
    rw [T.closed_cl] at h1; exact h1
  · -- e.symm 在 A₂ 上保持
    have := T.preserves_inv S hh hpresh
    exact this
  · intro a ha
    have ha₁ : a ∈ A₁ :=
      (Finset.subset_union_left.trans (S.subset_cl _)) ha
    have hfa : f₁ a ∈ A₁' := Finset.mem_map.mpr ⟨a, ha₁, rfl⟩
    have hha : h (f₁ a) = a := by
      rw [hagreeh _ hfa]; exact (Equiv.ofBijective f₁ hf₁).symm_apply_apply a
    have : e.symm a = f₁ a := by
      apply e.injective
      simp [e, hha]
    rw [this, hagree₁ a ha]
  · have hfa : f₁ x ∈ A₁' := Finset.mem_map.mpr ⟨x, hx₁, rfl⟩
    have hhx : h (f₁ x) = x := by
      rw [hagreeh _ hfa]; exact (Equiv.ofBijective f₁ hf₁).symm_apply_apply x
    rw [hA₂]
    exact Finset.mem_map.mpr
      ⟨f₁ x, (Finset.subset_union_left.trans (T.subset_cl _)) hfa, hhx⟩
  · have hmap : A₂.map ⟨e.symm, e.symm.bijective.injective⟩ = B₁ := by
      rw [hA₂, map_map_eq _ _ Function.injective_id (fun z _ => by
        show e.symm (h z) = z
        have hz : e.symm (e z) = z := e.symm_apply_apply z
        simpa [e, Equiv.ofBijective] using hz), map_id_emb]
    rw [hmap]
    exact T.subset_cl _ (Finset.mem_union_right _ (Finset.mem_singleton_self y))

/-- 往返迭代的状态：有限闭集上的部分同构。 -/
structure State (S : System α) (T : System β) where
  A : Finset α
  f : α → β
  hf : Function.Bijective f
  hA : S.Closed A
  hpres : S.Preserves T hf A

/-- 超齐性：满足扩张性质的两个可数无限系统之间，
有限部分同构可延拓为全局点诱导同构。 -/
theorem exists_iso_of_ext [Countable α] [Infinite α] [Countable β] [Infinite β]
    (hS : S.Ext) (hT : T.Ext) {A : Finset α} (hA : S.Closed A)
    {f : α → β} (hf : Function.Bijective f) (hpres : S.Preserves T hf A) :
    ∃ g : α → β, ∃ hg : Function.Bijective g, (∀ a ∈ A, g a = f a) ∧
      S.GlobalPreserves T hg := by
  classical
  haveI : Encodable α := Encodable.ofCountable α
  haveI : Encodable β := Encodable.ofCountable β
  obtain ⟨a₀⟩ : Nonempty α := inferInstance
  obtain ⟨b₀⟩ : Nonempty β := inferInstance
  set ea : ℕ → α := fun n => (Encodable.decode n).getD a₀ with hea
  set eb : ℕ → β := fun n => (Encodable.decode n).getD b₀ with heb
  have hea_surj : Function.Surjective ea := by
    intro a
    exact ⟨Encodable.encode a, by simp [ea]⟩
  have heb_surj : Function.Surjective eb := by
    intro b
    exact ⟨Encodable.encode b, by simp [eb]⟩
  have hstep : ∀ (st : State S T) (k : ℕ), ∃ st' : State S T,
      st.A ⊆ st'.A ∧ (∀ a ∈ st.A, st'.f a = st.f a) ∧
      ea k ∈ st'.A ∧ eb k ∈ st'.A.map ⟨st'.f, st'.hf.injective⟩ := by
    intro st k
    obtain ⟨A₂, g, hg, hsub, hclosed, hpres₂, hagree, hx, hy⟩ :=
      S.step T hS hT st.hf st.hA st.hpres (ea k) (eb k)
    exact ⟨⟨A₂, g, hg, hclosed, hpres₂⟩, hsub, hagree, hx, hy⟩
  choose stepFn hstep using hstep
  set init : State S T := ⟨A, f, hf, hA, hpres⟩ with hinit
  set seq : ℕ → State S T :=
    fun k => Nat.rec init (fun k st => stepFn st k) k with hseq
  have hseq_succ : ∀ k, seq (k + 1) = stepFn (seq k) k := fun k => rfl
  have hA_step : ∀ k, (seq k).A ⊆ (seq (k + 1)).A := by
    intro k; rw [hseq_succ]; exact (hstep (seq k) k).1
  have hagree_step : ∀ k, ∀ a ∈ (seq k).A, (seq (k + 1)).f a = (seq k).f a := by
    intro k; rw [hseq_succ]; exact (hstep (seq k) k).2.1
  have hea_mem : ∀ k, ea k ∈ (seq (k + 1)).A := by
    intro k; rw [hseq_succ]; exact (hstep (seq k) k).2.2.1
  have heb_mem : ∀ k, eb k ∈ (seq (k + 1)).A.map
      ⟨(seq (k + 1)).f, (seq (k + 1)).hf.injective⟩ := by
    intro k; rw [hseq_succ]; exact (hstep (seq k) k).2.2.2
  have hA_mono : ∀ m n, m ≤ n → (seq m).A ⊆ (seq n).A := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmn
      rw [this]
    | succ n ih =>
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (hA_step n)
      · have : m = n + 1 := le_antisymm hmn h
        rw [this]
  have hagree_trans : ∀ m n, m ≤ n → ∀ a ∈ (seq m).A,
      (seq n).f a = (seq m).f a := by
    intro m n hmn a ha
    induction n with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmn
      rw [this]
    | succ n ih =>
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · rw [hagree_step n a (hA_mono m n (Nat.lt_succ_iff.mp h) ha),
          ih (Nat.lt_succ_iff.mp h)]
      · have : m = n + 1 := le_antisymm hmn h
        rw [this]
  have hexhaust : ∀ V : Finset α, ∃ k, V ⊆ (seq k).A := by
    intro V
    induction V using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert a V _ ih =>
      obtain ⟨k₁, hk₁⟩ := ih
      obtain ⟨k₂, hk₂⟩ := hea_surj a
      refine ⟨max k₁ (k₂ + 1), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hA_mono (k₂ + 1) _ (le_max_right _ _) (hk₂ ▸ hea_mem k₂)
      · exact hA_mono k₁ _ (le_max_left _ _) (hk₁ hz)
  have hex : ∀ a : α, ∃ k, a ∈ (seq k).A := by
    intro a
    obtain ⟨k, hk⟩ := hea_surj a
    exact ⟨k + 1, hk ▸ hea_mem k⟩
  choose ka hka using hex
  set g : α → β := fun a => (seq (ka a)).f a with hg_def
  have hg_eq : ∀ k a, a ∈ (seq k).A → g a = (seq k).f a := by
    intro k a ha
    have h1 : (seq (max (ka a) k)).f a = (seq (ka a)).f a :=
      hagree_trans (ka a) _ (le_max_left _ _) a (hka a)
    have h2 : (seq (max (ka a) k)).f a = (seq k).f a :=
      hagree_trans k _ (le_max_right _ _) a ha
    rw [hg_def]; simp only []
    rw [← h1, h2]
  have hg_bij : Function.Bijective g := by
    constructor
    · intro a a' haa'
      obtain ⟨k, hk⟩ := hexhaust {a, a'}
      have ha : a ∈ (seq k).A := hk (Finset.mem_insert_self a _)
      have ha' : a' ∈ (seq k).A :=
        hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self a'))
      rw [hg_eq k a ha, hg_eq k a' ha'] at haa'
      exact (seq k).hf.injective haa'
    · intro y
      obtain ⟨k, hk⟩ := heb_surj y
      obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp (hk ▸ heb_mem k)
      exact ⟨a, by rw [hg_eq (k + 1) a ha]; exact hfa⟩
  refine ⟨g, hg_bij, fun a ha => hg_eq 0 a ha, ?_⟩
  intro U
  obtain ⟨k, hk⟩ := hexhaust (U ∪ S.cl U)
  have hU : U ⊆ (seq k).A :=
    (Finset.subset_union_left).trans hk
  have hclU : S.cl U ⊆ (seq k).A :=
    (Finset.subset_union_right).trans hk
  have hmapU : U.map ⟨g, hg_bij.injective⟩ =
      U.map ⟨(seq k).f, (seq k).hf.injective⟩ :=
    map_congr_emb _ _ (fun a ha => hg_eq k a (hU ha))
  have hmapcl : (S.cl U).map ⟨g, hg_bij.injective⟩ =
      (S.cl U).map ⟨(seq k).f, (seq k).hf.injective⟩ :=
    map_congr_emb _ _ (fun a ha => hg_eq k a (hclU ha))
  rw [hmapU, hmapcl]
  exact (seq k).hpres U hU

/-- 唯一性：两个满足扩张性质的可数无限系统点诱导同构。 -/
theorem exists_iso_of_ext' [Countable α] [Infinite α] [Countable β] [Infinite β]
    (hS : S.Ext) (hT : T.Ext) :
    ∃ g : α → β, ∃ hg : Function.Bijective g, S.GlobalPreserves T hg := by
  obtain ⟨eα⟩ := Cardinal.eq.mp (Cardinal.mk_eq_aleph0 α)
  obtain ⟨eβ⟩ := Cardinal.eq.mp (Cardinal.mk_eq_aleph0 β)
  set e := eα.trans (Equiv.ulift.trans (Equiv.ulift.symm.trans eβ.symm)) with he
  obtain ⟨g, hg, -, hpres⟩ := S.exists_iso_of_ext T hS hT S.closed_empty
    e.bijective (fun U hU => by
      have : U = ∅ := Finset.eq_empty_of_forall_notMem
        (fun a ha => Finset.notMem_empty a (hU ha))
      simp [this, S.cl_empty, T.cl_empty])
  exact ⟨g, hg, hpres⟩


end System

/-- 块 `Pₙ = {j | b j = n}`（有限集呈现）。 -/
noncomputable def blockOf (b : ℕ → ℕ) (hfin : ∀ n, {j : ℕ | b j ≤ n}.Finite) (n : ℕ) :
    Finset ℕ :=
  (((hfin n).subset (fun j (hj : b j = n) => hj.le)) : {j : ℕ | b j = n}.Finite).toFinset

theorem mem_blockOf {b : ℕ → ℕ} {hfin : ∀ n, {j : ℕ | b j ≤ n}.Finite}
    {j n : ℕ} : j ∈ blockOf b hfin n ↔ b j = n := by
  simp [blockOf]

/-- 初始段：块 `P₀, …, Pₙ` 之并。 -/
noncomputable def initialOf (b : ℕ → ℕ) (hfin : ∀ n, {j : ℕ | b j ≤ n}.Finite) (n : ℕ) :
    Finset ℕ :=
  (hfin n).toFinset

theorem mem_initialOf {b : ℕ → ℕ} {hfin : ∀ n, {j : ℕ | b j ≤ n}.Finite}
    {j n : ℕ} : j ∈ initialOf b hfin n ↔ b j ≤ n := by
  simp [initialOf]

/-- 块划分的最弱强度假设：初始段有限，每种正块大小无穷多次出现。
原文 `|Pₙ| = 1 + ν₂(n+1)` 满足此假设。 -/
structure Blocks where
  b : ℕ → ℕ
  finite_initial : ∀ n, {j : ℕ | b j ≤ n}.Finite
  size_often : ∀ m, 0 < m → ∀ N, ∃ n, N ≤ n ∧
    (blockOf b finite_initial n).card = m

namespace Blocks

variable (B : Blocks)

noncomputable def block (n : ℕ) : Finset ℕ := blockOf B.b B.finite_initial n

noncomputable def initial (n : ℕ) : Finset ℕ := initialOf B.b B.finite_initial n

theorem mem_block {j n : ℕ} : j ∈ B.block n ↔ B.b j = n := mem_blockOf

theorem mem_initial {j n : ℕ} : j ∈ B.initial n ↔ B.b j ≤ n := mem_initialOf

theorem block_subset_initial (n : ℕ) : B.block n ⊆ B.initial n := by
  intro j hj
  rw [B.mem_block] at hj
  rw [B.mem_initial, hj]

end Blocks

namespace Blocks

/-- 原文块大小 `|Pₙ| = 1 + ν₂(n+1)`（ν₂ 用素因子分解指数呈现）。 -/
def exSize (k : ℕ) : ℕ := 1 + (k + 1).factorization 2

/-- 块的累积端点。 -/
def exT (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, exSize i

theorem exT_succ (n : ℕ) : exT (n + 1) = exT n + exSize n :=
  Finset.sum_range_succ _ _

theorem exT_strictMono : StrictMono exT :=
  strictMono_nat_of_lt_succ (fun n => by
    rw [exT_succ]; unfold exSize; omega)

theorem le_exT (n : ℕ) : n ≤ exT n := by
  calc n = ∑ _i ∈ Finset.range n, 1 := by simp
    _ ≤ exT n := Finset.sum_le_sum (fun i _ => by unfold exSize; omega)

/-- 原文块划分：点 x 所在块指标。 -/
noncomputable def exB (x : ℕ) : ℕ :=
  Nat.find (p := fun k => x < exT (k + 1))
    ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (le_exT (x + 1))⟩

theorem exB_spec (x : ℕ) : exT (exB x) ≤ x ∧ x < exT (exB x + 1) := by
  refine ⟨?_, Nat.find_spec (p := fun k => x < exT (k + 1))
    ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (le_exT (x + 1))⟩⟩
  by_contra hx
  push Not at hx
  by_cases h : exB x = 0
  · rw [h] at hx
    simp [exT] at hx
  · have hle : exB x ≤ exB x - 1 := by
      apply Nat.find_min'
      have h1 : exB x - 1 + 1 = exB x :=
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
      rw [h1]
      exact hx
    omega

theorem exB_block_card (n : ℕ) :
    (blockOf exB (fun n => by
      refine Set.Finite.subset (Finset.finite_toSet (Finset.range (exT (n + 1)))) ?_
      intro j hj
      simp only [Set.mem_setOf_eq] at hj
      rw [Finset.coe_range, Set.mem_Iio]
      exact lt_of_lt_of_le (exB_spec j).2
        (exT_strictMono.monotone (Nat.add_le_add_right hj 1))) n).card
      = exSize n := by
  have heq : blockOf exB (fun n => by
      refine Set.Finite.subset (Finset.finite_toSet (Finset.range (exT (n + 1)))) ?_
      intro j hj
      simp only [Set.mem_setOf_eq] at hj
      rw [Finset.coe_range, Set.mem_Iio]
      exact lt_of_lt_of_le (exB_spec j).2
        (exT_strictMono.monotone (Nat.add_le_add_right hj 1))) n
      = Finset.Ico (exT n) (exT (n + 1)) := by
    ext x
    rw [mem_blockOf, Finset.mem_Ico]
    constructor
    · intro h
      rw [← h]
      exact ⟨(exB_spec x).1, (exB_spec x).2⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : exT (exB x + 1) ≤ exT n :=
          exT_strictMono.monotone hlt
        have := (exB_spec x).2
        omega
      · have : exT (n + 1) ≤ exT (exB x) :=
          exT_strictMono.monotone hgt
        have := (exB_spec x).1
        omega
  rw [heq, Nat.card_Ico, exT_succ]
  omega

/-- 原文块划分是 `Blocks` 的实例。 -/
noncomputable def paperBlocks : Blocks where
  b := exB
  finite_initial := fun n => by
    refine Set.Finite.subset (Finset.finite_toSet (Finset.range (exT (n + 1)))) ?_
    intro j hj
    simp only [Set.mem_setOf_eq] at hj
    rw [Finset.coe_range, Set.mem_Iio]
    exact lt_of_lt_of_le (exB_spec j).2
      (exT_strictMono.monotone (Nat.add_le_add_right hj 1))
  size_often := by
    intro m hm N
    refine ⟨2 ^ (m - 1) * (2 * N + 1) - 1, ?_, ?_⟩
    · have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      have h2 : N + 1 ≤ 2 ^ (m - 1) * (2 * N + 1) :=
        le_trans (by omega) (Nat.mul_le_mul_right _ h1)
      omega
    · rw [exB_block_card]
      unfold exSize
      have hprod : 2 ^ (m - 1) * (2 * N + 1) - 1 + 1
          = 2 ^ (m - 1) * (2 * N + 1) := by
        apply Nat.sub_add_cancel
        exact Nat.one_le_iff_ne_zero.mpr
          (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))
      rw [hprod, Nat.factorization_mul (by positivity) (by omega)]
      simp [Nat.factorization_pow, Nat.Prime.factorization_self (by norm_num : Nat.Prime 2),
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * N + 1)]
      omega

end Blocks

/-- Horn 规则系统：合格规则的子集被激活。 -/
structure Horn (B : Blocks) where
  active : Finset ℕ → ℕ → Prop
  active_spec : ∀ (U : Finset ℕ) (j : ℕ), active U j →
    U.Nonempty ∧ j ∉ U ∧ B.b j ≤ U.sup B.b

namespace Horn

variable {B : Blocks} (H : Horn B)

/-- 规则闭集。 -/
def Closed (S : Set ℕ) : Prop :=
  ∀ (U : Finset ℕ) (j : ℕ), H.active U j → ↑U ⊆ S → j ∈ S

/-- 闭包 `c(S)`：含 `S` 的最小规则闭集。 -/
def closure (S : Set ℕ) : Set ℕ :=
  {x | ∀ T : Set ℕ, S ⊆ T → H.Closed T → x ∈ T}

theorem subset_closure (S : Set ℕ) : S ⊆ H.closure S :=
  fun _ hx _ hST _ => hST hx

theorem closure_min {S T : Set ℕ} (hST : S ⊆ T) (hT : H.Closed T) :
    H.closure S ⊆ T :=
  fun _ hx => hx T hST hT

theorem closure_closed (S : Set ℕ) : H.Closed (H.closure S) := by
  intro U j hrule hU T hST hT
  exact hT U j hrule (fun x hx => hU hx T hST hT)

theorem closure_mono {S T : Set ℕ} (h : S ⊆ T) :
    H.closure S ⊆ H.closure T :=
  H.closure_min (h.trans (H.subset_closure T)) (H.closure_closed T)

theorem closure_idem (S : Set ℕ) :
    H.closure (H.closure S) = H.closure S :=
  Set.Subset.antisymm
    (H.closure_min (Set.Subset.refl _) (H.closure_closed S))
    (H.subset_closure _)

theorem closed_iff {S : Set ℕ} : H.Closed S ↔ H.closure S = S :=
  ⟨fun hS => Set.Subset.antisymm
      (H.closure_min (Set.Subset.refl _) hS) (H.subset_closure S),
   fun h => h ▸ H.closure_closed S⟩

/-- 任意交的规则闭集仍规则闭。 -/
theorem closed_sInter {𝒯 : Set (Set ℕ)} (h𝒯 : ∀ T ∈ 𝒯, H.Closed T) :
    H.Closed (⋂₀ 𝒯) := by
  intro U j hrule hU T hT
  exact h𝒯 T hT U j hrule (fun x hx => Set.mem_sInter.mp (hU hx) T hT)

theorem closed_inter {A C : Set ℕ} (hA : H.Closed A) (hC : H.Closed C) :
    H.Closed (A ∩ C) := by
  intro U j hrule hU
  exact ⟨hA U j hrule (fun x hx => (hU hx).1),
         hC U j hrule (fun x hx => (hU hx).2)⟩

/-- 空集规则闭（前提非空），故 `c(∅) = ∅`。 -/
theorem closed_empty : H.Closed (∅ : Set ℕ) := by
  intro U j hrule hU
  obtain ⟨⟨u, hu⟩, -, -⟩ := H.active_spec U j hrule
  exact absurd (hU (Finset.mem_coe.mpr hu)) (Set.notMem_empty u)

theorem closure_empty : H.closure (∅ : Set ℕ) = ∅ :=
  H.closed_iff.mp H.closed_empty

/-- 初始段规则闭：规则不引入更晚的块。 -/
theorem closed_initial (n : ℕ) : H.Closed {j : ℕ | B.b j ≤ n} := by
  intro U j hrule hU
  obtain ⟨-, -, hjb⟩ := H.active_spec U j hrule
  refine hjb.trans ?_
  refine Finset.sup_le ?_
  intro u hu
  exact hU (Finset.mem_coe.mpr hu)

/-- 有限集的闭包落在有限初始段内，故有限。 -/
theorem closure_finset_subset_initial (S : Finset ℕ) :
    H.closure ↑S ⊆ {j : ℕ | B.b j ≤ S.sup B.b} := by
  refine H.closure_min ?_ (H.closed_initial _)
  intro x hx
  exact Finset.le_sup (f := B.b) (Finset.mem_coe.mp hx)

theorem closure_finset_finite (S : Finset ℕ) :
    (H.closure ↑S).Finite :=
  (B.finite_initial _).subset (H.closure_finset_subset_initial S)

/-- 有限集闭包打包为有限集。 -/
noncomputable def closureFinset (S : Finset ℕ) : Finset ℕ :=
  (H.closure_finset_finite S).toFinset

theorem coe_closureFinset (S : Finset ℕ) :
    ↑(H.closureFinset S) = H.closure ↑S :=
  Set.Finite.coe_toFinset _

theorem subset_closureFinset (S : Finset ℕ) : S ⊆ H.closureFinset S := by
  intro x hx
  have hx' : x ∈ H.closure ↑S :=
    H.subset_closure ↑S (Finset.mem_coe.mpr hx)
  rw [← H.coe_closureFinset] at hx'
  exact Finset.mem_coe.mp hx'

/-- 闭包族 `𝒰`：有限闭集。 -/
def family : Set (Finset ℕ) :=
  {S | H.closure ↑S = ↑S}

theorem mem_family {S : Finset ℕ} :
    S ∈ H.family ↔ H.Closed ↑S :=
  H.closed_iff.symm

theorem empty_mem_family : (∅ : Finset ℕ) ∈ H.family := by
  rw [H.mem_family]
  simpa using H.closed_empty

theorem family_countable : H.family.Countable :=
  Set.to_countable _

theorem family_inter_mem {A C : Finset ℕ}
    (hA : A ∈ H.family) (hC : C ∈ H.family) : A ∩ C ∈ H.family := by
  rw [H.mem_family] at hA hC ⊢
  rw [Finset.coe_inter]
  exact H.closed_inter hA hC

theorem closureFinset_mem_family (S : Finset ℕ) :
    H.closureFinset S ∈ H.family := by
  show H.closure ↑(H.closureFinset S) = ↑(H.closureFinset S)
  rw [H.coe_closureFinset, H.closure_idem]

theorem family_directed {A C : Finset ℕ}
    (_hA : A ∈ H.family) (_hC : C ∈ H.family) :
    ∃ D ∈ H.family, A ⊆ D ∧ C ⊆ D :=
  ⟨H.closureFinset (A ∪ C), H.closureFinset_mem_family _,
   Finset.subset_union_left.trans (H.subset_closureFinset _),
   Finset.subset_union_right.trans (H.subset_closureFinset _)⟩

theorem family_union_eq_univ :
    ⋃₀ {S : Set ℕ | ∃ A ∈ H.family, ↑A = S} = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro n
  refine Set.mem_sUnion.mpr ⟨↑(H.closureFinset {n}),
    ⟨H.closureFinset {n}, H.closureFinset_mem_family {n}, rfl⟩, ?_⟩
  exact Finset.mem_coe.mpr
    (H.subset_closureFinset {n} (Finset.mem_singleton_self n))

/-- 对应的有限闭包系统（固定点集即 `𝒰`）。 -/
noncomputable def system : System ℕ where
  cl := H.closureFinset
  subset_cl := H.subset_closureFinset
  cl_mono := by
    intro U V hUV x hx
    have hx' : x ∈ H.closure ↑U := by
      rw [← H.coe_closureFinset]; exact Finset.mem_coe.mpr hx
    have := H.closure_mono (Finset.coe_subset.mpr hUV) hx'
    rw [← H.coe_closureFinset] at this
    exact Finset.mem_coe.mp this
  cl_idem := by
    intro S
    apply Finset.coe_injective
    rw [H.coe_closureFinset, H.coe_closureFinset, H.closure_idem]
  cl_empty := by
    apply Finset.coe_injective
    rw [H.coe_closureFinset]
    simp [H.closure_empty]

theorem system_cl (S : Finset ℕ) : H.system.cl S = H.closureFinset S := rfl

/-- 确定性结论汇总（原文构造段，对每个激活结果成立）。 -/
theorem deterministic_properties :
    H.closure (∅ : Set ℕ) = ∅ ∧
    (∀ S : Finset ℕ, (H.closure ↑S).Finite ∧
      H.closure ↑S ⊆ {j : ℕ | B.b j ≤ S.sup B.b}) ∧
    H.family.Countable ∧ (∅ : Finset ℕ) ∈ H.family ∧
    (∀ A ∈ H.family, ∀ C ∈ H.family, A ∩ C ∈ H.family) ∧
    (∀ A ∈ H.family, ∀ C ∈ H.family,
      ∃ D ∈ H.family, A ⊆ D ∧ C ⊆ D) ∧
    ⋃₀ {S : Set ℕ | ∃ A ∈ H.family, ↑A = S} = Set.univ :=
  ⟨H.closure_empty,
   fun S => ⟨H.closure_finset_finite S, H.closure_finset_subset_initial S⟩,
   H.family_countable, H.empty_mem_family,
   fun _ hA _ hC => H.family_inter_mem hA hC,
   fun _ hA _ hC => H.family_directed hA hC,
   H.family_union_eq_univ⟩

end Horn

/-- 有限扩张任务：旧集 `A`、顶集 `X`、模式族 `ℱ`（有限编码，故任务可数）。 -/
structure Task where
  A : Finset ℕ
  X : Finset ℕ
  F : Finset (Finset ℕ)
  hAX : A ⊆ X
  hFsub : ∀ T ∈ F, T ⊆ X
  hFempty : ∅ ∈ F
  hFX : X ∈ F
  hFinter : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ∩ T₂ ∈ F

instance : Countable Task :=
  Function.Injective.countable (f := fun t : Task => (t.A, t.X, t.F)) (by
    intro t₁ t₂ h
    have hA : t₁.A = t₂.A := congrArg Prod.fst h
    have hX : t₁.X = t₂.X := congrArg (Prod.fst ∘ Prod.snd) h
    have hF : t₁.F = t₂.F := congrArg (Prod.snd ∘ Prod.snd) h
    cases t₁; cases t₂
    simp only [] at hA hX hF
    subst hA; subst hX; subst hF
    rfl)

namespace Task

variable (t : Task)

/-- 模式闭包：`ℱ` 中含 `V` 的成员之交。 -/
def pat (V : Finset ℕ) : Finset ℕ :=
  t.X.filter (fun x => ∀ T ∈ t.F, V ⊆ T → x ∈ T)

theorem mem_pat {V : Finset ℕ} {x : ℕ} :
    x ∈ t.pat V ↔ x ∈ t.X ∧ ∀ T ∈ t.F, V ⊆ T → x ∈ T := by
  simp [pat]

theorem pat_subset (V : Finset ℕ) : t.pat V ⊆ t.X :=
  Finset.filter_subset _ _

theorem subset_pat {V : Finset ℕ} (hV : V ⊆ t.X) : V ⊆ t.pat V := by
  intro x hx
  rw [t.mem_pat]
  exact ⟨hV hx, fun T _ hVT => hVT hx⟩

theorem pat_mono {V W : Finset ℕ} (h : V ⊆ W) : t.pat V ⊆ t.pat W := by
  intro x hx
  rw [t.mem_pat] at hx ⊢
  exact ⟨hx.1, fun T hT hWT => hx.2 T hT (h.trans hWT)⟩

theorem pat_idem (V : Finset ℕ) : t.pat (t.pat V) = t.pat V := by
  apply Finset.Subset.antisymm _ (t.subset_pat (t.pat_subset V))
  intro x hx
  rw [t.mem_pat] at hx ⊢
  refine ⟨hx.1, fun T hT hVT => hx.2 T hT ?_⟩
  intro y hy
  exact (t.mem_pat.mp hy).2 T hT hVT

theorem pat_empty : t.pat ∅ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  exact Finset.notMem_empty x
    ((t.mem_pat.mp hx).2 ∅ t.hFempty (Finset.empty_subset _))

theorem pat_pattern : System.Pattern t.pat t.X :=
  ⟨fun V hV => t.subset_pat hV, fun V _ W _ h => t.pat_mono h,
   fun V _ => t.pat_idem V, t.pat_empty, fun V _ => t.pat_subset V⟩

end Task

/-- 任一模式可编码为任务，且任务模式在顶集子集上恢复原模式。 -/
theorem exists_task_of_pattern {A X : Finset ℕ} (hAX : A ⊆ X)
    {p : Finset ℕ → Finset ℕ} (hp : System.Pattern p X) :
    ∃ t : Task, t.A = A ∧ t.X = X ∧ ∀ V ⊆ X, t.pat V = p V := by
  classical
  obtain ⟨hext, hmono, hidem, hempty, hsub⟩ := hp
  set F := X.powerset.filter (fun T => p T = T) with hF
  have hmemF : ∀ T, T ∈ F ↔ T ⊆ X ∧ p T = T := by
    intro T; simp [hF]
  refine ⟨⟨A, X, F, hAX, fun T hT => (hmemF T).mp hT |>.1,
    (hmemF ∅).mpr ⟨Finset.empty_subset _, hempty⟩,
    (hmemF X).mpr ⟨Finset.Subset.refl X,
      Finset.Subset.antisymm (hsub X (Finset.Subset.refl X))
        (hext X (Finset.Subset.refl X))⟩,
    fun T₁ hT₁ T₂ hT₂ => ?_⟩, rfl, rfl, ?_⟩
  · obtain ⟨hT₁X, hpT₁⟩ := (hmemF T₁).mp hT₁
    obtain ⟨hT₂X, hpT₂⟩ := (hmemF T₂).mp hT₂
    refine (hmemF _).mpr ⟨(Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂)).trans hT₁X, ?_⟩
    apply Finset.Subset.antisymm _ (hext _ ((Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂)).trans hT₁X))
    refine Finset.subset_inter ?_ ?_
    · have := hmono _ ((Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂)).trans hT₁X) _ hT₁X
        Finset.inter_subset_left
      rwa [hpT₁] at this
    · have := hmono _ ((Finset.inter_subset_left (s₁ := T₁) (s₂ := T₂)).trans hT₁X) _ hT₂X
        Finset.inter_subset_right
      rwa [hpT₂] at this
  · intro V hV
    ext x
    constructor
    · intro hx
      have hx' := (Task.mem_pat _).mp hx
      exact hx'.2 (p V) ((hmemF _).mpr ⟨hsub V hV, hidem V hV⟩) (hext V hV)
    · intro hx
      rw [Task.mem_pat]
      refine ⟨hsub V hV hx, fun T hT hVT => ?_⟩
      obtain ⟨hTX, hpT⟩ := (hmemF T).mp hT
      have := hmono V hV T hTX hVT
      rw [hpT] at this
      exact this hx

/-- 交换引理：固定 `A` 的双射把 `X` 送到 `A ∪ Q`（`|X ∖ A| = |Q|`，
`Q` 与 `A` 不交）。 -/
theorem exists_bijection_map {A X Q : Finset ℕ} (hAX : A ⊆ X)
    (hcard : (X \ A).card = Q.card) (hdisj : Disjoint A Q) :
    ∃ g : ℕ → ℕ, Function.Bijective g ∧ (∀ a ∈ A, g a = a) ∧
      (∀ x ∈ X, g x ∈ A ∪ Q) ∧
      (∀ y ∈ A ∪ Q, Function.invFun g y ∈ X) := by
  classical
  set P := X \ A with hP
  have hPA : Disjoint P A := Finset.sdiff_disjoint
  have hXeq : X = A ∪ P := by
    rw [hP, Finset.union_sdiff_of_subset hAX]
  obtain ⟨e⟩ : Nonempty (P ≃ Q) := ⟨Finset.equivOfCardEq hcard⟩
  -- 余集之间的双射
  have hcompl : ∀ R : Finset ℕ, Infinite {x : ℕ // x ∉ R} := by
    intro R
    have hinf : {x : ℕ | x ∉ R}.Infinite := by
      have heq : {x : ℕ | x ∉ R} = (↑R : Set ℕ)ᶜ := by ext x; simp
      rw [heq]
      exact (Finset.finite_toSet R).infinite_compl
    exact hinf.to_subtype
  haveI := hcompl (A ∪ P)
  haveI := hcompl (A ∪ Q)
  obtain ⟨e₁⟩ := Cardinal.eq.mp (Cardinal.mk_eq_aleph0 {x : ℕ // x ∉ A ∪ P})
  obtain ⟨e₂⟩ := Cardinal.eq.mp (Cardinal.mk_eq_aleph0 {x : ℕ // x ∉ A ∪ Q})
  set eRest := e₁.trans (Equiv.ulift.trans (Equiv.ulift.symm.trans e₂.symm)) with heRest
  set φ : ℕ → ℕ := fun x => if h : x ∈ P then (e ⟨x, h⟩).1 else x with hφ
  set ψ : ℕ → ℕ := fun y => if h : y ∈ Q then (e.symm ⟨y, h⟩).1 else y with hψ
  set ρ : ℕ → ℕ := fun x => if h : x ∉ A ∪ P then (eRest ⟨x, h⟩).1 else x with hρ
  set σ : ℕ → ℕ := fun y => if h : y ∉ A ∪ Q then (eRest.symm ⟨y, h⟩).1 else y with hσ
  set g : ℕ → ℕ := fun x => if x ∈ P then φ x else if x ∈ A then x else ρ x with hg
  set ginv : ℕ → ℕ := fun y => if y ∈ Q then ψ y else if y ∈ A then y else σ y with hginv
  have hφP : ∀ x ∈ P, φ x ∈ Q := by
    intro x hx; rw [hφ]; simp only [dif_pos hx]; exact (e ⟨x, hx⟩).2
  have hψQ : ∀ y ∈ Q, ψ y ∈ P := by
    intro y hy; rw [hψ]; simp only [dif_pos hy]; exact (e.symm ⟨y, hy⟩).2
  have hψφ : ∀ x ∈ P, ψ (φ x) = x := by
    intro x hx
    show (if h : φ x ∈ Q then (e.symm ⟨φ x, h⟩).1 else φ x) = x
    rw [dif_pos (hφP x hx)]
    have h2 : e.symm ⟨φ x, hφP x hx⟩ = ⟨x, hx⟩ := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      show φ x = (e ⟨x, hx⟩).1
      rw [hφ]; simp only [dif_pos hx]
    exact congrArg Subtype.val h2
  have hφψ : ∀ y ∈ Q, φ (ψ y) = y := by
    intro y hy
    show (if h : ψ y ∈ P then (e ⟨ψ y, h⟩).1 else ψ y) = y
    rw [dif_pos (hψQ y hy)]
    have h2 : e ⟨ψ y, hψQ y hy⟩ = ⟨y, hy⟩ := by
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      show ψ y = (e.symm ⟨y, hy⟩).1
      rw [hψ]; simp only [dif_pos hy]
    exact congrArg Subtype.val h2
  have hρmem : ∀ x ∉ A ∪ P, ρ x ∉ A ∪ Q := by
    intro x hx; rw [hρ]; simp only [dif_pos hx]; exact (eRest ⟨x, hx⟩).2
  have hσmem : ∀ y ∉ A ∪ Q, σ y ∉ A ∪ P := by
    intro y hy; rw [hσ]; simp only [dif_pos hy]; exact (eRest.symm ⟨y, hy⟩).2
  have hσρ : ∀ x ∉ A ∪ P, σ (ρ x) = x := by
    intro x hx
    show (if h : ρ x ∉ A ∪ Q then (eRest.symm ⟨ρ x, h⟩).1 else ρ x) = x
    rw [dif_pos (hρmem x hx)]
    have h2 : eRest.symm ⟨ρ x, hρmem x hx⟩ = ⟨x, hx⟩ := by
      apply eRest.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      show ρ x = (eRest ⟨x, hx⟩).1
      rw [hρ]; simp only [dif_pos hx]
    exact congrArg Subtype.val h2
  have hρσ : ∀ y ∉ A ∪ Q, ρ (σ y) = y := by
    intro y hy
    show (if h : σ y ∉ A ∪ P then (eRest ⟨σ y, h⟩).1 else σ y) = y
    rw [dif_pos (hσmem y hy)]
    have h2 : eRest ⟨σ y, hσmem y hy⟩ = ⟨y, hy⟩ := by
      apply eRest.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      show σ y = (eRest.symm ⟨y, hy⟩).1
      rw [hσ]; simp only [dif_pos hy]
    exact congrArg Subtype.val h2
  have hleft : Function.LeftInverse ginv g := by
    intro x
    by_cases hxP : x ∈ P
    · have hgx : g x = φ x := by rw [hg]; simp only [if_pos hxP]
      rw [hgx, hginv]
      simp only [if_pos (hφP x hxP)]
      exact hψφ x hxP
    · by_cases hxA : x ∈ A
      · have hgx : g x = x := by rw [hg]; simp only [if_neg hxP, if_pos hxA]
        have hxQ : x ∉ Q := fun h => Finset.disjoint_left.mp hdisj hxA h
        rw [hgx, hginv]
        simp only [if_neg hxQ, if_pos hxA]
      · have hxAP : x ∉ A ∪ P := by
          simp [Finset.mem_union, hxA, hxP]
        have hgx : g x = ρ x := by rw [hg]; simp only [if_neg hxP, if_neg hxA]
        rw [hgx, hginv]
        simp only [if_neg (fun h => hρmem x hxAP (Finset.mem_union_right A h)),
          if_neg (fun h => hρmem x hxAP (Finset.mem_union_left Q h))]
        exact hσρ x hxAP
  have hright : Function.RightInverse ginv g := by
    intro y
    by_cases hyQ : y ∈ Q
    · have hgy : ginv y = ψ y := by rw [hginv]; simp only [if_pos hyQ]
      rw [hgy, hg]
      simp only [if_pos (hψQ y hyQ)]
      exact hφψ y hyQ
    · by_cases hyA : y ∈ A
      · have hgy : ginv y = y := by rw [hginv]; simp only [if_neg hyQ, if_pos hyA]
        have hyP : y ∉ P := fun h => Finset.disjoint_left.mp hPA h hyA
        rw [hgy, hg]
        simp only [if_neg hyP, if_pos hyA]
      · have hyAQ : y ∉ A ∪ Q := by
          simp [Finset.mem_union, hyA, hyQ]
        have hgy : ginv y = σ y := by rw [hginv]; simp only [if_neg hyQ, if_neg hyA]
        rw [hgy, hg]
        simp only [if_neg (fun h => hσmem y hyAQ (Finset.mem_union_right A h)),
          if_neg (fun h => hσmem y hyAQ (Finset.mem_union_left P h))]
        exact hρσ y hyAQ
  have hbij : Function.Bijective g :=
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  refine ⟨g, hbij, ?_, ?_, ?_⟩
  · intro a ha
    have haP : a ∉ P := fun h => Finset.disjoint_left.mp hPA h ha
    rw [hg]; simp only [if_neg haP, if_pos ha]
  · intro x hx
    rw [hXeq] at hx
    rcases Finset.mem_union.mp hx with hxA | hxP
    · have hxP' : x ∉ P := fun h => Finset.disjoint_left.mp hPA h hxA
      have : g x = x := by rw [hg]; simp only [if_neg hxP', if_pos hxA]
      rw [this]; exact Finset.mem_union_left Q hxA
    · have : g x = φ x := by rw [hg]; simp only [if_pos hxP]
      rw [this]; exact Finset.mem_union_right A (hφP x hxP)
  · intro y hy
    have hinv : Function.invFun g y = ginv y := by
      apply hbij.injective
      rw [Function.rightInverse_invFun hbij.2 y, hright y]
    rw [hinv]
    rcases Finset.mem_union.mp hy with hyA | hyQ
    · have hyQ' : y ∉ Q := fun h => Finset.disjoint_left.mp hdisj hyA h
      have : ginv y = y := by rw [hginv]; simp only [if_neg hyQ', if_pos hyA]
      rw [this, hXeq]; exact Finset.mem_union_left P hyA
    · have : ginv y = ψ y := by rw [hginv]; simp only [if_pos hyQ]
      rw [this, hXeq]; exact Finset.mem_union_right A (hψQ y hyQ)


/-- 合格规则指标：有限非空前提 `U`、结论 `j ∉ U`、`b j ≤ b(U)`。 -/
def Eligible (B : Blocks) (r : Finset ℕ × ℕ) : Prop :=
  r.1.Nonempty ∧ r.2 ∉ r.1 ∧ B.b r.2 ≤ r.1.sup B.b

/-- 硬币指标集（可数）。 -/
abbrev Coin (B : Blocks) : Type := {r : Finset ℕ × ℕ // Eligible B r}

/-- 激活概率：同块 `1/2`，旧点 `2^{-j-2}`。 -/
noncomputable def coinProb (B : Blocks) (r : Coin B) : ℝ≥0 :=
  if B.b r.1.2 = r.1.1.sup B.b then 1 / 2 else (1 / 2) ^ (r.1.2 + 2)

theorem coinProb_le_half (B : Blocks) (r : Coin B) : coinProb B r ≤ 1 / 2 := by
  unfold coinProb
  split_ifs with h
  · exact le_rfl
  · have h := pow_le_pow_right_of_le_one' (a := (1 / 2 : ℝ≥0))
      (by norm_num) (show 1 ≤ r.1.2 + 2 by omega)
    simpa using h

theorem coinProb_le_one (B : Blocks) (r : Coin B) : coinProb B r ≤ 1 :=
  (coinProb_le_half B r).trans (by norm_num)

theorem coinProb_pos (B : Blocks) (r : Coin B) : 0 < coinProb B r := by
  unfold coinProb
  split_ifs <;> positivity

/-- 单枚硬币的 Bernoulli 测度。 -/
noncomputable def coinMeasure (B : Blocks) (r : Coin B) : Measure Bool :=
  (PMF.ofFintype (fun v => cond v (coinProb B r : ℝ≥0∞)
    ((1 - coinProb B r : ℝ≥0) : ℝ≥0∞)) (by
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
        ENNReal.coe_sub, ENNReal.coe_one]
      have hsum1 : ((coinProb B r + (1 - coinProb B r) : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [add_tsub_cancel_of_le (coinProb_le_one B r)]
        simp
      simpa [ENNReal.coe_add, ENNReal.coe_sub, ENNReal.coe_one] using hsum1)).toMeasure

instance (B : Blocks) (r : Coin B) : IsProbabilityMeasure (coinMeasure B r) := by
  unfold coinMeasure
  infer_instance

theorem coinMeasure_singleton (B : Blocks) (r : Coin B) (v : Bool) :
    coinMeasure B r {v} =
      cond v (coinProb B r : ℝ≥0∞) ((1 - coinProb B r : ℝ≥0) : ℝ≥0∞) := by
  unfold coinMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    PMF.ofFintype_apply]

noncomputable instance (B : Blocks) : Encodable (Coin B) :=
  Encodable.ofCountable _

/-- 全部硬币的乘积概率空间。 -/
noncomputable def outcomeMeasure (B : Blocks) : Measure (Coin B → Bool) :=
  Measure.infinitePi (coinMeasure B)

instance (B : Blocks) : IsProbabilityMeasure (outcomeMeasure B) := by
  unfold outcomeMeasure
  infer_instance

/-- 结果 `ω` 给出的 Horn 系统。 -/
def hornOf (B : Blocks) (ω : Coin B → Bool) : Horn B where
  active U j := ∃ h : Eligible B (U, j), ω ⟨(U, j), h⟩ = true
  active_spec _ _ h := h.choose

/-- 结果 `ω` 给出的有限闭包系统。 -/
noncomputable def systemOf (B : Blocks) (ω : Coin B → Bool) : System ℕ :=
  (hornOf B ω).system

/-- 候选块：大小恰为新点数，且在旧集之后。 -/
def Candidate (B : Blocks) (t : Task) (n : ℕ) : Prop :=
  (B.block n).card = t.X.card - t.A.card ∧ t.A.sup B.b < n

theorem disjoint_A_block {B : Blocks} {t : Task} {n : ℕ}
    (h : Candidate B t n) : Disjoint t.A (B.block n) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have h1 : B.b a ≤ t.A.sup B.b := Finset.le_sup ha
  rw [B.mem_block] at hb
  have h2 := h.2
  omega

/-- 成功块上的实现双射（固定旧集，把顶集送到旧集并候选块）。 -/
theorem exists_gOf (B : Blocks) (t : Task) (n : ℕ) :
    ∃ g : ℕ → ℕ, Function.Bijective g ∧ (Candidate B t n →
      (∀ a ∈ t.A, g a = a) ∧ (∀ x ∈ t.X, g x ∈ t.A ∪ B.block n) ∧
      (∀ y ∈ t.A ∪ B.block n, Function.invFun g y ∈ t.X)) := by
  by_cases h : Candidate B t n
  · obtain ⟨g, hg, h1, h2, h3⟩ := exists_bijection_map t.hAX
      (by rw [Finset.card_sdiff_of_subset t.hAX]; exact h.1.symm)
      (disjoint_A_block h)
    exact ⟨g, hg, fun _ => ⟨h1, h2, h3⟩⟩
  · exact ⟨id, Function.bijective_id, fun hc => absurd hc h⟩

noncomputable def gOf (B : Blocks) (t : Task) (n : ℕ) : ℕ → ℕ :=
  Classical.choose (exists_gOf B t n)

theorem gOf_spec {B : Blocks} {t : Task} {n : ℕ} (h : Candidate B t n) :
    Function.Bijective (gOf B t n) ∧ (∀ a ∈ t.A, gOf B t n a = a) ∧
    (∀ x ∈ t.X, gOf B t n x ∈ t.A ∪ B.block n) ∧
    (∀ y ∈ t.A ∪ B.block n, Function.invFun (gOf B t n) y ∈ t.X) :=
  ⟨(Classical.choose_spec (exists_gOf B t n)).1,
   (Classical.choose_spec (exists_gOf B t n)).2 h⟩

theorem gOf_bijective (B : Blocks) (t : Task) (n : ℕ) :
    Function.Bijective (gOf B t n) :=
  (Classical.choose_spec (exists_gOf B t n)).1

theorem invFun_gOf_injective (B : Blocks) (t : Task) (n : ℕ) :
    Function.Injective (Function.invFun (gOf B t n)) := by
  intro a b hab
  have h2 := congrArg (gOf B t n) hab
  rwa [Function.rightInverse_invFun (gOf_bijective B t n).2,
    Function.rightInverse_invFun (gOf_bijective B t n).2] at h2

/-- 成功块事件所指定的硬币坐标：前提在旧集并候选块内且与候选块相交，
结论在初始段内。 -/
noncomputable def coords (B : Blocks) (t : Task) (n : ℕ) : Finset (Coin B) := by
  classical
  exact (((t.A ∪ B.block n).powerset ×ˢ B.initial n).filter
    (fun r : Finset ℕ × ℕ => (r.1 ∩ B.block n).Nonempty ∧ r.2 ∉ r.1 ∧ Eligible B r)).attach.image
    (fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2.2.2⟩)

theorem mem_coords {B : Blocks} {t : Task} {n : ℕ} {r : Coin B} :
    r ∈ coords B t n ↔ r.1.1 ⊆ t.A ∪ B.block n ∧ r.1.2 ∈ B.initial n ∧
      (r.1.1 ∩ B.block n).Nonempty ∧ r.1.2 ∉ r.1.1 := by
  classical
  constructor
  · intro hr
    unfold coords at hr
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hr
    have hsr : s.1 = r.1 := congrArg Subtype.val hs
    obtain ⟨hmem, hne, hnot, -⟩ := Finset.mem_filter.mp s.2
    obtain ⟨hU, hj⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_powerset] at hU
    rw [← hsr]
    exact ⟨hU, hj, hne, hnot⟩
  · rintro ⟨hU, hj, hne, hnot⟩
    unfold coords
    refine Finset.mem_image.mpr
      ⟨⟨r.1, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hU, hj⟩,
         hne, hnot, r.2⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

/-- 成功块上每枚指定硬币的 prescribed 值：规则激活当且仅当结论在
搬运后的模式闭包内。 -/
noncomputable def valOf (B : Blocks) (t : Task) (n : ℕ) (r : Coin B) : Bool :=
  decide (r.1.2 ∈ (t.pat (r.1.1.map
    ⟨Function.invFun (gOf B t n), invFun_gOf_injective B t n⟩)).map
    ⟨gOf B t n, (gOf_bijective B t n).injective⟩)

/-- 成功块事件。 -/
def success (B : Blocks) (t : Task) (n : ℕ) : Set (Coin B → Bool) :=
  {ω | ∀ r ∈ coords B t n, ω r = valOf B t n r}

theorem measurableSet_success (B : Blocks) (t : Task) (n : ℕ) :
    MeasurableSet (success B t n) := by
  have heq : success B t n =
      ⋂ r ∈ coords B t n, {ω : Coin B → Bool | ω r = valOf B t n r} := by
    ext ω
    simp [success]
  rw [heq]
  apply MeasurableSet.biInter (Finset.countable_toSet _)
  intro r _
  exact measurable_pi_apply r (measurableSet_singleton _)

/-- 成功块事件是有限柱集，概率为指定值概率之积。 -/
theorem measure_success (B : Blocks) (t : Task) (n : ℕ) :
    outcomeMeasure B (success B t n) =
      ∏ r ∈ coords B t n, coinMeasure B r {valOf B t n r} := by
  have heq : success B t n =
      (↑(coords B t n) : Set (Coin B)).pi (fun r => {valOf B t n r}) := by
    ext ω
    simp [success, Set.pi]
  rw [outcomeMeasure, heq, Measure.infinitePi_pi _ (fun r _ => measurableSet_singleton _)]

/-- 坐标前提的最高块恰为候选块指标。 -/
theorem sup_eq_of_mem_coords {B : Blocks} {t : Task} {n : ℕ}
    (h : Candidate B t n) {r : Coin B} (hr : r ∈ coords B t n) :
    r.1.1.sup B.b = n := by
  obtain ⟨hU, -, hne, -⟩ := mem_coords.mp hr
  have hcand := h.2
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro u hu
    rcases Finset.mem_union.mp (hU hu) with huA | huB
    · have h1 : B.b u ≤ t.A.sup B.b := Finset.le_sup huA
      omega
    · rw [B.mem_block] at huB
      omega
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨huU, huB⟩ := Finset.mem_inter.mp hu
    rw [B.mem_block] at huB
    have h1 : B.b u ≤ r.1.1.sup B.b := Finset.le_sup huU
    omega

/-- 每枚指定硬币概率的逐点下界（只依赖结论 `j` 的类别）。 -/
noncomputable def boundJ (B : Blocks) (t : Task) (n j : ℕ) : ℝ≥0 :=
  if j ∈ t.A then (1 / 2) ^ (j + 2)
  else if j ∈ B.block n then 1 / 2
  else 1 - (1 / 2) ^ (j + 2)

theorem boundJ_le_one (B : Blocks) (t : Task) (n j : ℕ) :
    boundJ B t n j ≤ 1 := by
  unfold boundJ
  split_ifs
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · norm_num
  · exact tsub_le_self

theorem factor_ge {B : Blocks} {t : Task} {n : ℕ} (h : Candidate B t n)
    {r : Coin B} (hr : r ∈ coords B t n) :
    boundJ B t n r.1.2 ≤
      cond (valOf B t n r) (coinProb B r) (1 - coinProb B r) := by
  obtain ⟨hU, hjinit, hne, hnot⟩ := mem_coords.mp hr
  have hcand := h.2
  have hsup : r.1.1.sup B.b = n := sup_eq_of_mem_coords h hr
  have hdisj : Disjoint t.A (B.block n) := disjoint_A_block h
  -- 结论在旧集内时概率为旧点概率
  have hprob_old : ∀ {j : ℕ}, B.b j < n →
      (if B.b j = r.1.1.sup B.b then (1 / 2 : ℝ≥0) else (1 / 2) ^ (j + 2)) =
        (1 / 2) ^ (j + 2) := by
    intro j hj
    rw [if_neg]
    omega
  by_cases hjA : r.1.2 ∈ t.A
  · have hbj : B.b r.1.2 < n := by
      have h1 : B.b r.1.2 ≤ t.A.sup B.b := Finset.le_sup hjA
      omega
    have hprob : coinProb B r = (1 / 2) ^ (r.1.2 + 2) := hprob_old hbj
    unfold boundJ; rw [if_pos hjA, hprob]
    cases hv : valOf B t n r with
    | true => simp
    | false =>
      simp only [Bool.cond_false]
      have hq : (1 / 2 : ℝ≥0) ^ (r.1.2 + 2) ≤ 1 / 2 := by
        have h := pow_le_pow_right_of_le_one' (a := (1 / 2 : ℝ≥0))
          (by norm_num) (show 1 ≤ r.1.2 + 2 by omega)
        simpa using h
      have : (1 / 2 : ℝ≥0) ^ (r.1.2 + 2) + (1 / 2) ^ (r.1.2 + 2) ≤ 1 := by
        have h2 : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by norm_num
        linarith
      exact le_tsub_of_add_le_left this
  · by_cases hjB : r.1.2 ∈ B.block n
    · have hbj : B.b r.1.2 = n := B.mem_block.mp hjB
      have hprob : coinProb B r = 1 / 2 := by
        unfold coinProb; rw [if_pos]
        omega
      unfold boundJ; rw [if_neg hjA, if_pos hjB, hprob]
      cases hv : valOf B t n r with
      | true => simp
      | false =>
        simp only [Bool.cond_false]
        rw [le_tsub_iff_left (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
        norm_num
    · -- 结论在旧集与候选块之外时，prescribed 值必为假
      have hval : valOf B t n r = false := by
        rw [valOf, decide_eq_false_iff_not]
        intro hmem
        obtain ⟨x, hx, hgx⟩ := Finset.mem_map.mp hmem
        have hxX : x ∈ t.X := t.pat_subset _ hx
        have := (gOf_spec h).2.2.1 x hxX
        have hgx' : gOf B t n x = r.1.2 := hgx
        rw [hgx'] at this
        rcases Finset.mem_union.mp this with h1 | h1
        · exact hjA h1
        · exact hjB h1
      have hbj : B.b r.1.2 < n := by
        rw [B.mem_initial] at hjinit
        have hne' : B.b r.1.2 ≠ n := fun he =>
          hjB (B.mem_block.mpr he)
        omega
      have hprob : coinProb B r = (1 / 2) ^ (r.1.2 + 2) := hprob_old hbj
      unfold boundJ; rw [if_neg hjA, if_neg hjB, hval, hprob]
      simp

/-- `∏ (1 - 2^{-j-2}) ≥ 1/2`（原文的无穷乘积正性，有限版）。 -/
theorem prod_one_sub_ge_half (F : Finset ℕ) :
    (1 / 2 : ℝ≥0) ≤ ∏ j ∈ F, (1 - (1 / 2 : ℝ≥0) ^ (j + 2)) := by
  have key : ∀ (F : Finset ℕ) (a : ℕ → ℝ),
      (∀ j ∈ F, 0 ≤ a j ∧ a j ≤ 1) →
      1 - ∑ j ∈ F, a j ≤ ∏ j ∈ F, (1 - a j) := by
    intro F
    induction F using Finset.induction with
    | empty => intro a _; simp
    | insert j F hjF ih =>
      intro a ha
      have haj := ha j (Finset.mem_insert_self j F)
      have ih' := ih a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert hjF, Finset.sum_insert hjF]
      by_cases hsum : ∑ i ∈ F, a i ≤ 1
      · have h1 : (1 - a j) * (1 - ∑ i ∈ F, a i) ≤
            (1 - a j) * ∏ i ∈ F, (1 - a i) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
        have h2 : (0 : ℝ) ≤ a j * ∑ i ∈ F, a i :=
          mul_nonneg haj.1 (Finset.sum_nonneg (fun i hi => (ha i
            (Finset.mem_insert_of_mem hi)).1))
        nlinarith
      · push_neg at hsum
        have hprod : (0 : ℝ) ≤ ∏ i ∈ F, (1 - a i) :=
          Finset.prod_nonneg (fun i hi => by
            have := ha i (Finset.mem_insert_of_mem hi); linarith)
        have h1 : (0 : ℝ) ≤ (1 - a j) * ∏ i ∈ F, (1 - a i) :=
          mul_nonneg (by linarith) hprod
        linarith
  have hsum : ∑ j ∈ F, (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2 := by
    have hsumm : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 2)) := by
      apply Summable.of_norm_bounded (g := fun j => (1 / 2 : ℝ) ^ j)
      · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      · intro j
        rw [Real.norm_eq_abs, abs_pow]
        simp only [abs_of_pos (show (0:ℝ) < 1 / 2 by norm_num)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) = 1 / 2 := by
      have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 2)) =
          fun j => (1 / 4) * (1 / 2) ^ j := by
        funext j
        rw [pow_add]
        norm_num
        ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc ∑ j ∈ F, (1 / 2 : ℝ) ^ (j + 2)
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) :=
          hsumm.sum_le_tsum F (fun j _ => by positivity)
      _ = 1 / 2 := htsum
  have hreal : (1 / 2 : ℝ) ≤ ∏ j ∈ F, (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
    have h := key F (fun j => (1 / 2 : ℝ) ^ (j + 2)) (fun j _ =>
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    linarith
  have hcoe : ((∏ j ∈ F, (1 - (1 / 2 : ℝ≥0) ^ (j + 2)) : ℝ≥0) : ℝ) =
      ∏ j ∈ F, (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
    rw [NNReal.coe_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [NNReal.coe_sub (pow_le_one₀ (by norm_num) (by norm_num))]
    simp
  exact_mod_cast hcoe ▸ hreal

/-- 原文下界 `ε(A,m)` 的正下界版本。 -/
noncomputable def eps (t : Task) : ℝ≥0 :=
  ((∏ j ∈ t.A, (1 / 2 : ℝ≥0) ^ (j + 2)) *
    (1 / 2) ^ (t.X.card - t.A.card) * (1 / 2)) ^
    (2 ^ (t.A.card + (t.X.card - t.A.card)))

theorem eps_pos (t : Task) : 0 < eps t := by
  unfold eps
  positivity

theorem coe_prod_nnreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∏ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∏ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has,
      ENNReal.coe_mul, ih]

/-- 成功块概率有与块指标无关的正下界。 -/
theorem measure_success_ge {B : Blocks} {t : Task} {n : ℕ}
    (h : Candidate B t n) :
    (eps t : ℝ≥0∞) ≤ outcomeMeasure B (success B t n) := by
  classical
  set m := t.X.card - t.A.card with hm
  set N := 2 ^ (t.A.card + m) with hN
  have hdisj : Disjoint t.A (B.block n) := disjoint_A_block h
  -- 化为 NNReal 乘积下界
  rw [measure_success]
  have hfactor : ∀ r ∈ coords B t n,
      coinMeasure B r {valOf B t n r} =
        ((cond (valOf B t n r) (coinProb B r) (1 - coinProb B r) : ℝ≥0) : ℝ≥0∞) := by
    intro r _
    rw [coinMeasure_singleton]
    cases valOf B t n r <;> simp
  rw [Finset.prod_congr rfl hfactor, ← coe_prod_nnreal]
  apply ENNReal.coe_le_coe.mpr
  refine le_trans ?_ (Finset.prod_le_prod (fun r hr => factor_ge h hr))
  -- 按结论 j 分组
  have hfiber : ∏ r ∈ coords B t n, boundJ B t n r.1.2 =
      ∏ j ∈ B.initial n,
        ∏ r ∈ (coords B t n).filter (fun r => r.1.2 = j), boundJ B t n r.1.2 := by
    exact (Finset.prod_fiberwise_of_maps_to
      (g := fun r : Coin B => r.1.2)
      (fun r hr => (mem_coords.mp hr).2.1)
      (fun r : Coin B => boundJ B t n r.1.2)).symm
  rw [hfiber]
  have hinner : ∀ j ∈ B.initial n,
      (boundJ B t n j) ^ N ≤
        ∏ r ∈ (coords B t n).filter (fun r => r.1.2 = j), boundJ B t n r.1.2 := by
    intro j _
    have hprod : ∏ r ∈ (coords B t n).filter (fun r => r.1.2 = j),
        boundJ B t n r.1.2 =
        (boundJ B t n j) ^ ((coords B t n).filter (fun r => r.1.2 = j)).card := by
      calc ∏ r ∈ (coords B t n).filter (fun r => r.1.2 = j),
            boundJ B t n r.1.2
          = ∏ _r ∈ (coords B t n).filter (fun r => r.1.2 = j),
            boundJ B t n j := by
            apply Finset.prod_congr rfl
            intro r hr
            rw [(Finset.mem_filter.mp hr).2]
        _ = (boundJ B t n j) ^
            ((coords B t n).filter (fun r => r.1.2 = j)).card :=
            Finset.prod_const _
    rw [hprod]
    apply pow_le_pow_right_of_le_one' (boundJ_le_one B t n j)
    -- 纤维大小 ≤ 前提个数 ≤ N
    calc ((coords B t n).filter (fun r => r.1.2 = j)).card
        ≤ ((t.A ∪ B.block n).powerset).card := by
          apply Finset.card_le_card_of_injOn (fun r : Coin B => r.1.1)
          · intro r hr
            show r.1.1 ∈ (t.A ∪ B.block n).powerset
            rw [Finset.mem_powerset]
            exact (mem_coords.mp (Finset.mem_filter.mp hr).1).1
          · intro r hr r' hr' hU
            have hj : r.1.2 = j := (Finset.mem_filter.mp hr).2
            have hj' : r'.1.2 = j := (Finset.mem_filter.mp hr').2
            apply Subtype.ext
            apply Prod.ext hU
            rw [hj, hj']
      _ = N := by
          rw [Finset.card_powerset, Finset.card_union_of_disjoint hdisj, h.1, hN]
  refine le_trans ?_ (Finset.prod_le_prod hinner)
  rw [Finset.prod_pow]
  unfold eps
  rw [← hm, ← hN]
  apply pow_le_pow_left₀ bot_le _ N
  -- 初始段上 boundJ 之积的下界：拆为旧集、候选块、其余
  have hAinit : t.A ⊆ B.initial n := by
    intro a ha
    rw [B.mem_initial]
    have h1 : B.b a ≤ t.A.sup B.b := Finset.le_sup ha
    have hcand := h.2
    omega
  have hBinit : B.block n ⊆ B.initial n := B.block_subset_initial n
  have hunion : t.A ∪ B.block n ⊆ B.initial n :=
    Finset.union_subset hAinit hBinit
  have hsplit : ∏ j ∈ B.initial n, boundJ B t n j =
      (∏ j ∈ t.A, boundJ B t n j) * (∏ j ∈ B.block n, boundJ B t n j) *
        ∏ j ∈ B.initial n \ (t.A ∪ B.block n), boundJ B t n j := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hunion]
    rw [Finset.prod_union (Finset.disjoint_sdiff),
      Finset.prod_union hdisj]
  rw [hsplit]
  have hprodA : ∏ j ∈ t.A, boundJ B t n j =
      ∏ j ∈ t.A, (1 / 2 : ℝ≥0) ^ (j + 2) := by
    apply Finset.prod_congr rfl
    intro j hj
    unfold boundJ; rw [if_pos hj]
  have hprodB : ∏ j ∈ B.block n, boundJ B t n j = (1 / 2 : ℝ≥0) ^ m := by
    calc ∏ j ∈ B.block n, boundJ B t n j
        = ∏ _j ∈ B.block n, (1 / 2 : ℝ≥0) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hjA : j ∉ t.A := fun hja =>
            Finset.disjoint_left.mp hdisj hja hj
          unfold boundJ; rw [if_neg hjA, if_pos hj]
      _ = (1 / 2 : ℝ≥0) ^ (B.block n).card := Finset.prod_const _
      _ = (1 / 2 : ℝ≥0) ^ m := by rw [h.1, hm]
  have hprodRest : (1 / 2 : ℝ≥0) ≤
      ∏ j ∈ B.initial n \ (t.A ∪ B.block n), boundJ B t n j := by
    have heq : ∏ j ∈ B.initial n \ (t.A ∪ B.block n), boundJ B t n j =
        ∏ j ∈ B.initial n \ (t.A ∪ B.block n),
          (1 - (1 / 2 : ℝ≥0) ^ (j + 2)) := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨-, hjnot⟩ := Finset.mem_sdiff.mp hj
      have hjA : j ∉ t.A := fun hja =>
        hjnot (Finset.mem_union_left _ hja)
      have hjB : j ∉ B.block n := fun hjb =>
        hjnot (Finset.mem_union_right _ hjb)
      unfold boundJ; rw [if_neg hjA, if_neg hjB]
    rw [heq]
    exact prod_one_sub_ge_half _
  rw [hprodA, hprodB]
  gcongr


/-- 不同候选块的成功事件独立（坐标集不交：坐标决定块指标）。 -/
theorem success_indep {B : Blocks} {t : Task} {seq : ℕ → ℕ}
    (hseq : ∀ k, Candidate B t (seq k)) (hinj : Function.Injective seq) :
    iIndepSet (fun k => success B t (seq k)) (outcomeMeasure B) := by
  classical
  rw [iIndepSet_iff_meas_biInter (fun k => measurableSet_success B t (seq k))]
  intro s
  have hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' →
      Disjoint (coords B t (seq k)) (coords B t (seq k')) := by
    intro k _ k' _ hkk'
    rw [Finset.disjoint_left]
    intro r hr hr'
    apply hkk'
    apply hinj
    rw [← sup_eq_of_mem_coords (hseq k) hr,
      sup_eq_of_mem_coords (hseq k') hr']
  have heq : (⋂ k ∈ s, success B t (seq k)) =
      (↑(s.biUnion fun k => coords B t (seq k)) : Set (Coin B)).pi
        (fun r => {valOf B t (r.1.1.sup B.b) r}) := by
    ext ω
    constructor
    · intro hω r hr
      obtain ⟨k, hk, hrk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hr)
      have h1 := Set.mem_iInter₂.mp hω k hk r hrk
      show ω r ∈ {valOf B t (r.1.1.sup B.b) r}
      rw [sup_eq_of_mem_coords (hseq k) hrk]
      exact h1
    · intro hω
      rw [Set.mem_iInter₂]
      intro k hk r hr
      have h1 := hω r (Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨k, hk, hr⟩))
      have h2 : ω r ∈ {valOf B t (r.1.1.sup B.b) r} := h1
      rw [sup_eq_of_mem_coords (hseq k) hr] at h2
      exact h2
  rw [heq, outcomeMeasure,
    Measure.infinitePi_pi _ (fun r _ => measurableSet_singleton _),
    Finset.prod_biUnion hdisj]
  apply Finset.prod_congr rfl
  intro k _
  symm
  show outcomeMeasure B (success B t (seq k)) = _
  rw [measure_success]
  apply Finset.prod_congr rfl
  intro r hr
  rw [sup_eq_of_mem_coords (hseq k) hr]

/-- 候选块指标的严格递增序列。 -/
theorem exists_candidate_seq {B : Blocks} {t : Task}
    (hm : 0 < t.X.card - t.A.card) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ k, Candidate B t (seq k) := by
  have hnext : ∀ N : ℕ, ∃ n, N ≤ n ∧ Candidate B t n := by
    intro N
    obtain ⟨n, hn, hcard⟩ := B.size_often _ hm (max N (t.A.sup B.b + 1))
    exact ⟨n, le_trans (le_max_left _ _) hn,
      hcard, by have := le_trans (le_max_right N (t.A.sup B.b + 1)) hn; omega⟩
  choose next hnext using hnext
  set seq : ℕ → ℕ := fun k => Nat.rec (next 0) (fun _ m => next (m + 1)) k with hseq
  have hseq_succ : ∀ k, seq (k + 1) = next (seq k + 1) := fun k => rfl
  have hseq0 : seq 0 = next 0 := rfl
  have hcand : ∀ k, Candidate B t (seq k) := by
    intro k
    cases k with
    | zero => rw [hseq0]; exact (hnext 0).2
    | succ k => rw [hseq_succ]; exact (hnext _).2
  refine ⟨seq, strictMono_nat_of_lt_succ (fun k => ?_), hcand⟩
  rw [hseq_succ]
  have := (hnext (seq k + 1)).1
  omega

/-- 每个新点数非零的任务，几乎必然有无穷多个成功块
（第二 Borel–Cantelli 引理）。 -/
theorem ae_frequently_success {B : Blocks} {t : Task}
    (hm : 0 < t.X.card - t.A.card) :
    ∀ᵐ ω ∂outcomeMeasure B, ∀ N, ∃ n, N ≤ n ∧ Candidate B t n ∧
      ω ∈ success B t n := by
  obtain ⟨seq, hmono, hcand⟩ := exists_candidate_seq hm
  have hindep := success_indep hcand hmono.injective
  have htsum : ∑' k, outcomeMeasure B (success B t (seq k)) = ∞ := by
    apply eq_top_iff.mpr
    calc ∞ = ∑' _k : ℕ, (eps t : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero
            (by exact_mod_cast (eps_pos t).ne')).symm
      _ ≤ ∑' k, outcomeMeasure B (success B t (seq k)) :=
          ENNReal.tsum_le_tsum (fun k => measure_success_ge (hcand k))
  have hlim := measure_limsup_eq_one
    (fun k => measurableSet_success B t (seq k)) hindep htsum
  have hae : ∀ᵐ ω ∂outcomeMeasure B,
      ω ∈ limsup (fun k => success B t (seq k)) atTop := by
    rw [ae_iff]
    have hmeas : MeasurableSet (limsup (fun k => success B t (seq k)) atTop) :=
      MeasurableSet.measurableSet_limsup (fun k => measurableSet_success B t (seq k))
    rw [show {a | a ∉ limsup (fun k => success B t (seq k)) atTop} =
        (limsup (fun k => success B t (seq k)) atTop)ᶜ from rfl,
      measure_compl hmeas (measure_ne_top _ _), hlim]
    simp
  filter_upwards [hae] with ω hω N
  have hfreq : ∃ᶠ k in atTop, ω ∈ success B t (seq k) :=
    Filter.mem_limsup_iff_frequently_mem.mp hω
  have hev : ∀ᶠ k in atTop, N ≤ seq k :=
    eventually_atTop.mpr ⟨N, fun k hk => le_trans hk (hmono.id_le k)⟩
  obtain ⟨k, hkω, hkN⟩ := (hfreq.and_eventually hev).exists
  exact ⟨seq k, hkN, hcand k, hkω⟩

/-- 成功块实现模式：闭包与搬运后的模式闭包一致（原文成功块论证）。 -/
theorem ext_of_success {B : Blocks} {t : Task} {n : ℕ}
    (h : Candidate B t n) {ω : Coin B → Bool} (hω : ω ∈ success B t n)
    (hAclosed : (systemOf B ω).Closed t.A)
    (hagree : ∀ V ⊆ t.A, t.pat V = (systemOf B ω).cl V) :
    ∃ g : ℕ → ℕ, ∃ hg : Function.Bijective g, (∀ a ∈ t.A, g a = a) ∧
      ∀ V ⊆ t.X, (systemOf B ω).cl (V.map ⟨g, hg.injective⟩) =
        (t.pat V).map ⟨g, hg.injective⟩ := by
  classical
  set g := gOf B t n with hg_def
  have hg : Function.Bijective g := gOf_bijective B t n
  obtain ⟨-, hgid, hgX, -⟩ := gOf_spec h
  set gemb : ℕ ↪ ℕ := ⟨g, hg.injective⟩ with hgemb
  set invemb : ℕ ↪ ℕ := ⟨Function.invFun g, invFun_gOf_injective B t n⟩ with hinvemb
  have hinv_id : ∀ a ∈ t.A, Function.invFun g a = a := by
    intro a ha
    have hga : g a = a := hgid a ha
    conv_lhs => rw [← hga]
    exact Function.leftInverse_invFun hg.injective a
  have hAclosedH : (hornOf B ω).Closed ↑t.A := by
    rw [Horn.closed_iff]
    have h1 : (hornOf B ω).closureFinset t.A = t.A := hAclosed
    have h2 := congrArg (fun S : Finset ℕ => (↑S : Set ℕ)) h1
    rwa [Horn.coe_closureFinset] at h2
  -- 成功块指定的规则刻画
  have hspec_active : ∀ U ⊆ t.A ∪ B.block n, (U ∩ B.block n).Nonempty →
      ∀ j ∈ B.initial n, j ∉ U →
      ((hornOf B ω).active U j ↔ j ∈ (t.pat (U.map invemb)).map gemb) := by
    intro U hU hmeet j hjinit hjU
    have hsup : U.sup B.b = n := by
      apply le_antisymm
      · refine Finset.sup_le ?_
        intro u hu
        rcases Finset.mem_union.mp (hU hu) with huA | huB
        · have h1 : B.b u ≤ t.A.sup B.b := Finset.le_sup huA
          have hcand := h.2
          omega
        · rw [B.mem_block] at huB
          omega
      · obtain ⟨u, hu⟩ := hmeet
        obtain ⟨huU, huB⟩ := Finset.mem_inter.mp hu
        rw [B.mem_block] at huB
        have h1 : B.b u ≤ U.sup B.b := Finset.le_sup huU
        omega
    have hUne : U.Nonempty := by
      obtain ⟨u, hu⟩ := hmeet
      exact ⟨u, (Finset.mem_inter.mp hu).1⟩
    have helig : Eligible B (U, j) :=
      ⟨hUne, hjU, by rw [hsup]; exact B.mem_initial.mp hjinit⟩
    set r : Coin B := ⟨(U, j), helig⟩ with hr_def
    have hr : r ∈ coords B t n := mem_coords.mpr ⟨hU, hjinit, hmeet, hjU⟩
    have hωr : ω r = valOf B t n r := hω r hr
    constructor
    · rintro ⟨h', hh⟩
      have htrue : ω r = true := hh
      rw [hωr] at htrue
      have : j ∈ (t.pat (U.map invemb)).map gemb := by
        have hdec : decide (j ∈ (t.pat (U.map invemb)).map gemb) = true :=
          htrue
        exact of_decide_eq_true hdec
      exact this
    · intro hj
      refine ⟨helig, ?_⟩
      show ω r = true
      rw [hωr]
      have hdec : decide (j ∈ (t.pat (U.map invemb)).map gemb) = true :=
        decide_eq_true hj
      exact hdec
  refine ⟨g, hg, hgid, ?_⟩
  intro V hV
  set S' := V.map gemb with hS'
  set target := (t.pat V).map gemb with htarget
  have hS'sub : S' ⊆ t.A ∪ B.block n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hgX x (hV hx)
  have htargetsub : target ⊆ t.A ∪ B.block n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hgX x (t.pat_subset V hx)
  have hUinv : ∀ U ⊆ target, U.map invemb ⊆ t.pat V := by
    intro U hU
    have h1 : U.map invemb ⊆ ((t.pat V).map gemb).map invemb :=
      Finset.map_subset_map.mpr hU
    rwa [System.map_map_eq _ _ Function.injective_id
      (fun x _ => Function.leftInverse_invFun hg.injective x),
      System.map_id_emb] at h1
  -- 搬运后的模式闭包规则闭
  have htarget_closed : (hornOf B ω).Closed ↑target := by
    intro U j hactive hUsub
    have hUtarget : U ⊆ target := Finset.coe_subset.mp hUsub
    have hUsub' : U ⊆ t.A ∪ B.block n := hUtarget.trans htargetsub
    obtain ⟨hUne, hjU, hjb⟩ := (hornOf B ω).active_spec U j hactive
    by_cases hmeet : (U ∩ B.block n).Nonempty
    · have hsup_le : U.sup B.b ≤ n := by
        refine Finset.sup_le ?_
        intro u hu
        rcases Finset.mem_union.mp (hUsub' hu) with huA | huB
        · have h1 : B.b u ≤ t.A.sup B.b := Finset.le_sup huA
          have hcand := h.2
          omega
        · rw [B.mem_block] at huB
          omega
      have hjinit : j ∈ B.initial n :=
        B.mem_initial.mpr (le_trans hjb hsup_le)
      have hjmem := (hspec_active U hUsub' hmeet j hjinit hjU).mp hactive
      have hpat : t.pat (U.map invemb) ⊆ t.pat V := by
        have := t.pat_mono (hUinv U hUtarget)
        rwa [t.pat_idem] at this
      exact Finset.mem_coe.mpr (Finset.map_subset_map.mpr hpat hjmem)
    · -- 前提落在旧集内
      have hUA : U ⊆ t.A := by
        intro u hu
        rcases Finset.mem_union.mp (hUsub' hu) with huA | huB
        · exact huA
        · exact absurd ⟨u, Finset.mem_inter.mpr ⟨hu, huB⟩⟩ hmeet
      have hjA : j ∈ t.A :=
        hAclosedH U j hactive (Finset.coe_subset.mpr hUA)
      have hjpatU : j ∈ t.pat U := by
        rw [hagree U hUA]
        show j ∈ (hornOf B ω).closureFinset U
        rw [← Finset.mem_coe, Horn.coe_closureFinset]
        exact (hornOf B ω).closure_closed U U j hactive
          ((hornOf B ω).subset_closure ↑U)
      have hUpatV : U ⊆ t.pat V := by
        have hUeq : U.map invemb = U := by
          calc U.map invemb = U.map ⟨id, Function.injective_id⟩ :=
                System.map_congr_emb _ _ (fun a ha => hinv_id a (hUA ha))
            _ = U := System.map_id_emb
        rw [← hUeq]
        exact hUinv U hUtarget
      have hpat : t.pat U ⊆ t.pat V := by
        have := t.pat_mono hUpatV
        rwa [t.pat_idem] at this
      exact Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨j, hpat hjpatU, hgid j hjA⟩)
  have hle1 : (systemOf B ω).cl S' ⊆ target := by
    have h1 : ((hornOf B ω).closureFinset S' : Set ℕ) ⊆ (target : Set ℕ) := by
      rw [Horn.coe_closureFinset]
      refine (hornOf B ω).closure_min ?_ htarget_closed
      exact Finset.coe_subset.mpr
        (Finset.map_subset_map.mpr (t.subset_pat hV))
    exact Finset.coe_subset.mp h1
  have hle2 : target ⊆ (systemOf B ω).cl S' := by
    intro y hy
    by_cases hyS' : y ∈ S'
    · exact (systemOf B ω).subset_cl S' hyS'
    · by_cases hVA : V ⊆ t.A
      · have hS'eq : S' = V := by
          calc S' = V.map ⟨id, Function.injective_id⟩ :=
                System.map_congr_emb _ _ (fun a ha => hgid a (hVA ha))
            _ = V := System.map_id_emb
        have hpatA : t.pat V ⊆ t.A := by
          rw [hagree V hVA]
          have h1 := (systemOf B ω).cl_mono hVA
          rwa [hAclosed] at h1
        have htargeteq : target = t.pat V := by
          calc target = (t.pat V).map ⟨id, Function.injective_id⟩ :=
                System.map_congr_emb _ _ (fun a ha => hgid a (hpatA ha))
            _ = t.pat V := System.map_id_emb
        rw [htargeteq, hagree V hVA, ← hS'eq] at hy
        exact hy
      · -- 前提 S' 与候选块相交，规则直接给出 y
        obtain ⟨x, hxV, hxA⟩ : ∃ x ∈ V, x ∉ t.A := by
          by_contra hcon
          push_neg at hcon
          exact hVA hcon
        have hgxS' : g x ∈ S' := Finset.mem_map.mpr ⟨x, hxV, rfl⟩
        have hgxB : g x ∈ B.block n := by
          rcases Finset.mem_union.mp (hgX x (hV hxV)) with h1 | h1
          · exfalso
            apply hxA
            have h2 : Function.invFun g (g x) = x :=
              Function.leftInverse_invFun hg.injective x
            rw [hinv_id _ h1] at h2
            rw [← h2]
            exact h1
          · exact h1
        have hmeet : (S' ∩ B.block n).Nonempty :=
          ⟨g x, Finset.mem_inter.mpr ⟨hgxS', hgxB⟩⟩
        have hyinit : y ∈ B.initial n := by
          rw [B.mem_initial]
          rcases Finset.mem_union.mp (htargetsub hy) with hyA | hyB
          · have h1 : B.b y ≤ t.A.sup B.b := Finset.le_sup hyA
            have hcand := h.2
            omega
          · rw [B.mem_block] at hyB
            omega
        have hactive : (hornOf B ω).active S' y := by
          rw [hspec_active S' hS'sub hmeet y hyinit hyS']
          have hS'inv : S'.map invemb = V := by
            calc S'.map invemb
                = V.map ⟨id, Function.injective_id⟩ := by
                  rw [hS']
                  exact System.map_map_eq _ _ Function.injective_id
                    (fun a _ => Function.leftInverse_invFun hg.injective a)
              _ = V := System.map_id_emb
          rw [hS'inv]
          exact hy
        show y ∈ (hornOf B ω).closureFinset S'
        rw [← Finset.mem_coe, Horn.coe_closureFinset]
        exact (hornOf B ω).closure_closed S' S' y hactive
          ((hornOf B ω).subset_closure ↑S')
  exact Finset.Subset.antisymm hle1 hle2

/-- 扩张性质几乎必然成立：任务可数，逐任务成功块无穷多。 -/
theorem ae_ext (B : Blocks) :
    ∀ᵐ ω ∂outcomeMeasure B, (systemOf B ω).Ext := by
  have hae : ∀ᵐ ω ∂outcomeMeasure B, ∀ t : Task,
      t.X.card - t.A.card = 0 ∨ ∀ N, ∃ n, N ≤ n ∧ Candidate B t n ∧
        ω ∈ success B t n := by
    rw [ae_all_iff]
    intro t
    by_cases hm : t.X.card - t.A.card = 0
    · filter_upwards with ω
      exact Or.inl hm
    · filter_upwards [ae_frequently_success (Nat.pos_of_ne_zero hm)] with ω hω
      exact Or.inr hω
  filter_upwards [hae] with ω hω A X p hAX hAclosed hpattern hagree
  obtain ⟨t, htA, htX, htpat⟩ := exists_task_of_pattern hAX hpattern
  have hagree' : ∀ V ⊆ t.A, t.pat V = (systemOf B ω).cl V := by
    intro V hV
    rw [htpat V (by rw [← htX]; exact hV.trans t.hAX),
      hagree V (by rw [← htA]; exact hV)]
  have hAclosed' : (systemOf B ω).Closed t.A := htA ▸ hAclosed
  rcases hω t with hm | hsucc
  · -- 新点数为零：顶集即旧集，恒等映射实现
    have hXA : X = A := by
      have hcard : t.X.card ≤ t.A.card := by omega
      rw [htX, htA] at hcard
      exact (Finset.eq_of_subset_of_card_le hAX hcard).symm
    refine ⟨id, Function.bijective_id, fun a _ => rfl, ?_⟩
    intro V hV
    have hVA : V ⊆ A := hXA ▸ hV
    have hmap : V.map ⟨id, Function.bijective_id.injective⟩ = V :=
      System.map_id_emb
    have hmap2 : (p V).map ⟨id, Function.bijective_id.injective⟩ = p V :=
      System.map_id_emb
    rw [hmap, hmap2, hagree V hVA]
  · obtain ⟨n, -, hcand, hωn⟩ := hsucc 0
    obtain ⟨g, hg, hgid, hreal⟩ := ext_of_success hcand hωn hAclosed' hagree'
    refine ⟨g, hg, htA ▸ hgid, ?_⟩
    intro V hV
    rw [← htpat V hV]
    exact hreal V (htX ▸ hV)

/-- 主定理：几乎每个随机结果给出通用、超齐性的闭包族，
且与任一满足扩张性质的可数无限系统、任一其他此类结果点诱导同构。 -/
theorem main_ae (B : Blocks) :
    ∀ᵐ ω ∂outcomeMeasure B,
      (hornOf B ω).closure (∅ : Set ℕ) = ∅ ∧
      (hornOf B ω).family.Countable ∧
      (∅ : Finset ℕ) ∈ (hornOf B ω).family ∧
      (∀ A ∈ (hornOf B ω).family, ∀ C ∈ (hornOf B ω).family,
        A ∩ C ∈ (hornOf B ω).family) ∧
      (∀ A ∈ (hornOf B ω).family, ∀ C ∈ (hornOf B ω).family,
        ∃ D ∈ (hornOf B ω).family, A ⊆ D ∧ C ⊆ D) ∧
      ⋃₀ {S : Set ℕ | ∃ A ∈ (hornOf B ω).family, ↑A = S} = Set.univ ∧
      (systemOf B ω).Ext ∧
      (∀ (X : Finset ℕ) (p : Finset ℕ → Finset ℕ), System.Pattern p X →
        ∃ g : ℕ → ℕ, ∃ hg : Function.Bijective g,
          ∀ V ⊆ X, (systemOf B ω).cl (V.map ⟨g, hg.injective⟩) =
            (p V).map ⟨g, hg.injective⟩) ∧
      (∀ (A : Finset ℕ), (systemOf B ω).Closed A →
        ∀ (f : ℕ → ℕ) (hf : Function.Bijective f),
        (systemOf B ω).Preserves (systemOf B ω) hf A →
        ∃ g : ℕ → ℕ, ∃ hg : Function.Bijective g, (∀ a ∈ A, g a = f a) ∧
          (systemOf B ω).GlobalPreserves (systemOf B ω) hg) ∧
      (∀ (β : Type) [DecidableEq β] [Countable β] [Infinite β]
        (T : System β), T.Ext →
        ∃ g : ℕ → β, ∃ hg : Function.Bijective g,
          (systemOf B ω).GlobalPreserves T hg) ∧
      (∀ ω' : Coin B → Bool, (systemOf B ω').Ext →
        ∃ g : ℕ → ℕ, ∃ hg : Function.Bijective g,
          (systemOf B ω).GlobalPreserves (systemOf B ω') hg) := by
  filter_upwards [ae_ext B] with ω hExt
  obtain ⟨h1, -, h2, h3, h4, h5, h6⟩ := (hornOf B ω).deterministic_properties
  refine ⟨h1, h2, h3, h4, h5, h6, hExt, ?_, ?_, ?_, ?_⟩
  · intro X p hp
    obtain ⟨g, hg, -, hreal⟩ := hExt ∅ X p (Finset.empty_subset X)
      (systemOf B ω).closed_empty hp (fun V hV => by
        have hV0 : V = ∅ := Finset.eq_empty_of_forall_notMem
          (fun a ha => Finset.notMem_empty a (hV ha))
        simp [hV0, hp.2.2.2.1, (systemOf B ω).cl_empty])
    exact ⟨g, hg, hreal⟩
  · intro A hA f hf hpres
    exact (systemOf B ω).exists_iso_of_ext (systemOf B ω) hExt hExt hA hf hpres
  · intro β _ _ _ T hT
    exact (systemOf B ω).exists_iso_of_ext' T hExt hT
  · intro ω' hExt'
    exact (systemOf B ω).exists_iso_of_ext' (systemOf B ω') hExt hExt'



end Rif
