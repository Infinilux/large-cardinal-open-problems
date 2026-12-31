/-
形式化范围：Kaplan 普通 Ketonen 滤子障碍（PaperProof.md）§1 对角捕获核心。
原文在有限正规迭代 M_m 内，用正规测度 U 的对角交捕获内部 ν 分划（ν<κ）
的一个胞腔。此处抽取与迭代无关的组合核心：线性序 α 上超滤子 U 具
对角交封闭性与 |α|-完备性时，对每个严格递增 s 元组（s≥1）给出的
ν 胞腔分划族，存在逐元组指标 n 与 A∈U，使 β∈A 且元组各元 <β 时
β 落入该元组的 n 胞腔。原文以 max a⃗=η 分组，此处以各元 ≤η 分组，
捕获论证相同（取 η 为元组末元）。
未做：有限正规迭代、种子表示、迹条件、Ketonen 序比较与强迫应用（§2、§3）；
正规测度的存在性亦未做——假设非空由主超滤子实例见证（见文末）。
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.Common

namespace Kdc

variable {α ν : Type} [LinearOrder α] {s : ℕ}

/-- 对角交封闭性：U 的正规性在此实际用到的形式。 -/
def Kdc_diag (U : Ultrafilter α) : Prop :=
  ∀ A : α → Set α, (∀ η, A η ∈ U) → {β | ∀ η < β, β ∈ A η} ∈ U

/-- |α|-完备性：指标基数小于 |α| 的交封闭。 -/
def Kdc_comp (U : Ultrafilter α) : Prop :=
  ∀ (ι : Type) (_ : Cardinal.mk ι < Cardinal.mk α) (S : ι → Set α),
    (∀ i, S i ∈ U) → ⋂ i, S i ∈ U

/-- 严格递增 s 元组全体。 -/
abbrev Kdc_tup (α : Type) [LinearOrder α] (s : ℕ) := {a : Fin s → α // StrictMono a}

/-- 主定理（对角捕获）：分划族 f 逐元组把 α 分成 ν 个两两不交胞腔、
并为全集，|ν|<|α|，且有界元组数 <|α|，则存在指标函数 n 与 A∈U，
A 捕获每个元组的 n 胞腔于其各元之上。 -/
theorem kdc_capture (U : Ultrafilter α) (hdiag : Kdc_diag U) (hcomp : Kdc_comp U)
    (hs : 0 < s) (hν : Cardinal.mk ν < Cardinal.mk α)
    (hsmall : ∀ η : α, Cardinal.mk {a : Kdc_tup α s // ∀ i, a.1 i ≤ η} < Cardinal.mk α)
    (f : Kdc_tup α s → ν → Set α)
    (hdisj : ∀ a, Pairwise fun ξ η => Disjoint (f a ξ) (f a η)) (hcover : ∀ a, ⋃ ξ, f a ξ = Set.univ) :
    ∃ (n : Kdc_tup α s → ν) (A : Set α), A ∈ U ∧
      (∀ (a : Kdc_tup α s) (ξ : ν), f a ξ ∈ U → ξ = n a) ∧
      ∀ (a : Kdc_tup α s) (β : α), β ∈ A → (∀ i, a.1 i < β) → β ∈ f a (n a) := by
  -- 第一步：每元组恰有一胞腔属于 U（完备性 + 不交性，原文 n(a⃗) 的定义）
  have hex : ∀ a, ∃ ξ, f a ξ ∈ U := by
    intro a
    by_contra h
    push Not at h
    have hcompl : ⋂ ξ, (f a ξ)ᶜ ∈ U :=
      hcomp ν hν _ fun ξ => Ultrafilter.compl_mem_iff_notMem.mpr (h ξ)
    have hempty : ⋂ ξ, (f a ξ)ᶜ = ∅ := by
      rw [← Set.compl_iUnion, hcover a, Set.compl_univ]
    rw [hempty] at hcompl
    exact (Filter.empty_notMem (U : Filter α)).elim hcompl
  choose n hn using hex
  -- 第二步：逐 η 对有界元组的捕获胞腔取交，完备性给出 A_η∈U
  set A : α → Set α := fun η => ⋂ a : {a : Kdc_tup α s // ∀ i, a.1 i ≤ η}, f a.1 (n a.1)
  have hA : ∀ η, A η ∈ U := fun η => hcomp _ (hsmall η) _ fun (a : {a : Kdc_tup α s // ∀ i, a.1 i ≤ η}) => hn a.1
  -- 第三步：对角交 D∈U 即捕获集
  refine ⟨n, {β | ∀ η < β, β ∈ A η}, hdiag A hA, ?_, ?_⟩
  · -- 唯一性：两胞腔同属 U 则交非空，与不交矛盾
    intro a ξ hξ
    by_contra hne
    obtain ⟨β, hβ⟩ := Filter.nonempty_of_mem (Filter.inter_mem hξ (hn a))
    exact Set.disjoint_left.mp (hdisj a hne) hβ.1 hβ.2
  intro a β hβ hlt
  -- 取 η 为元组末元：η<β 且各元 ≤η，故 β∈A_η⊆f a (n a)
  have hη : a.1 ⟨s - 1, by omega⟩ < β := hlt _
  have hmem := hβ _ hη
  exact Set.mem_iInter.mp hmem ⟨a, fun i => by
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.2) with h | h
    · exact le_of_eq (congrArg a.1 (Fin.ext h))
    · exact le_of_lt (a.2 (Fin.mk_lt_mk.mpr h))⟩

/-- 实例见证：主超滤子满足对角交封闭性，假设非空。 -/
theorem kdc_diag_pure (x : α) : Kdc_diag (pure x : Ultrafilter α) := by
  intro A hA
  rw [Ultrafilter.mem_pure]
  exact fun η _ => Ultrafilter.mem_pure.mp (hA η)

omit [LinearOrder α] in
/-- 实例见证：主超滤子满足任意指标的交封闭，特别地 |α|-完备。 -/
theorem kdc_comp_pure (x : α) : Kdc_comp (pure x : Ultrafilter α) := by
  intro ι _ S hS
  rw [Ultrafilter.mem_pure]
  exact Set.mem_iInter.mpr fun i => Ultrafilter.mem_pure.mp (hS i)

end Kdc
