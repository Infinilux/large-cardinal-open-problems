import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Order.Basic

/-!
# Galvin 失败谱在短共尾极限处封闭（整题）

原文 `problems/galvin-failure-short-cofinality-closure/PaperProof.md` 全文形式化，
覆盖两部分结论，无省略：

1. **一般滤子引理** `gf_exists_isBad`：κ 无限正则、F 为含一切尾段的真滤子，
   μ>κ 为共尾 θ≤κ 的极限基数，共尾多个 σ<μ 有大小 σ 的坏族，
   则有大小恰 μ 的坏族。编码说明：原文滤子 F 在此抽取证明实际用到的
   最弱形式「大集」谓词 L（向上封闭、空集不大、尾段大、与尾段交保持大），
   真滤子与 club 滤子都满足；共尾集合以指标族 σ:ι→Cardinal、#ι≤κ 呈现
   （θ=#ι），κ 以线性序 α（#α=κ、初始段基数 <κ）呈现，尾段为 `Set.Ici a`。
   两种情形都证：#ι<κ 平凡并 + 正则鸽巢；#ι=κ 逐族以尾段截断
   （纤维 <κ 故基数保留）再按最小指标有界/无界分情形。
   附带谓词 P（截断下保持，如「是 club」）：各族成员皆 P 则结论族成员皆 P，
   即原文「证明保持实际 club」。
2. **应用** `gf_galvin_number_bad_family`：κ=ω₁（以满足 #α=ℵ₁、初始段 <ℵ₁ 的
   线性序 α 呈现）、club 滤子。若 gp=μ（μ 为 Galvin 性质的最小基数）、
   ℵ₁<μ、μ 为极限基数且共尾 ≤ω₁（原文 cf(μ)=ω₁ 以共尾族编码），
   则存在大小 μ 的实际 club 坏族：每 ω₁ 大小子族交有界。
   这正是原文展示的蕴含式，否定 Alouf 问题的非达到场景。

原文明确不主张的（gp=μ 且 cf=ω₁ 的相容性、计数共尾情形）不在结论之列。
-/

open Cardinal Set

universe u

namespace Gf

variable {α ι : Type u} [LinearOrder α] {κ μ : Cardinal.{u}}
  {L : Set α → Prop}

/-- 坏族：成员皆大，每 κ 大小子族的交不大。 -/
def gf_IsBad (L : Set α → Prop) (κ : Cardinal.{u}) (A : Set (Set α)) : Prop :=
  (∀ C ∈ A, L C) ∧ ∀ B ⊆ A, #B = κ → ¬ L (⋂₀ B)

/-- 基数 ≥c 的集合有基数恰 c 的子集。 -/
theorem gf_exists_subset_mk_eq {β : Type u} {s : Set β} {c : Cardinal.{u}}
    (h : c ≤ #s) : ∃ t ⊆ s, #t = c := by
  have hc : #(c.ord.ToType) = c := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨f⟩ : Nonempty (c.ord.ToType ↪ s) := by
    rw [← Cardinal.le_def, hc]; exact h
  refine ⟨Subtype.val '' Set.range f, ?_, ?_⟩
  · rintro x ⟨⟨y, hy⟩, -, rfl⟩; exact hy
  · rw [Cardinal.mk_image_eq Subtype.val_injective,
      Cardinal.mk_range_eq f f.injective, hc]

/-- 坏性对基数 ≥κ 的子族也成立：取 κ 大小子子族，其交更大。 -/
theorem gf_IsBad.sInter_not_large_of_le
    (hLup : ∀ {s t : Set α}, s ⊆ t → L s → L t)
    {A B : Set (Set α)} (hA : gf_IsBad L κ A)
    (hB : B ⊆ A) (hcard : κ ≤ #B) : ¬ L (⋂₀ B) := by
  obtain ⟨t, htB, htcard⟩ := gf_exists_subset_mk_eq hcard
  intro hmem
  exact hA.2 t (htB.trans hB) htcard
    (hLup (sInter_subset_sInter htB) hmem)

/-- 并的某块与 B 交至少 κ 个、每块坏，则 ⋂₀B 不大。 -/
theorem gf_sInter_not_large_of_exists_le_mk_inter
    (hLup : ∀ {s t : Set α}, s ⊆ t → L s → L t)
    {A : ι → Set (Set α)} {B : Set (Set α)}
    (hbad : ∀ i, gf_IsBad L κ (A i))
    (h : ∃ i, κ ≤ #↥(B ∩ A i)) : ¬ L (⋂₀ B) := by
  obtain ⟨i, hi⟩ := h
  intro hmem
  exact (hbad i).sInter_not_large_of_le hLup Set.inter_subset_right hi
    (hLup (sInter_subset_sInter Set.inter_subset_left) hmem)

/-- 正则鸽巢：κ 大小的 B 被 <κ 块覆盖，则某块交至少 κ 个。 -/
theorem gf_exists_le_mk_inter_of_mk_lt (hκ : κ.IsRegular) (hι : #ι < κ)
    {A : ι → Set (Set α)} {B : Set (Set α)} (hB : B ⊆ ⋃ i, A i)
    (hcard : #B = κ) : ∃ i, κ ≤ #↥(B ∩ A i) := by
  by_contra h
  push Not at h
  have hB' : B = ⋃ i, B ∩ A i := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hB]
  have hlt : #(⋃ i, B ∩ A i) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hι).mpr h
  rw [← hB', hcard] at hlt
  exact lt_irrefl _ hlt

/-- 共尾大小 σ i<μ 的坏族（指标 ≤κ 个）之并基数恰 μ。 -/
theorem gf_mk_iUnion_eq_of_cofinal (hκ : κ.IsRegular) (hκμ : κ < μ)
    (hι : #ι ≤ κ) {σ : ι → Cardinal.{u}} (hσlt : ∀ i, σ i < μ)
    (hcof : ∀ ν < μ, ∃ i, ν < σ i)
    {A : ι → Set (Set α)} (hsize : ∀ i, #(A i) = σ i) :
    #(⋃ i, A i) = μ := by
  obtain ⟨i₀, -⟩ := hcof κ hκμ
  haveI : Nonempty ι := ⟨i₀⟩
  apply le_antisymm
  · calc #(⋃ i, A i) ≤ #ι * ⨆ i, #(A i) := Cardinal.mk_iUnion_le A
      _ ≤ κ * μ := by
          apply mul_le_mul' hι
          apply ciSup_le
          intro i; rw [hsize i]; exact (hσlt i).le
      _ = μ := Cardinal.mul_eq_right (hκ.aleph0_le.trans hκμ.le) hκμ.le
          (ne_of_gt hκ.pos)
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, hi⟩ := hcof _ hlt
    have hle : #(A i) ≤ #(⋃ i, A i) :=
      Cardinal.mk_le_mk_of_subset (Set.subset_iUnion A i)
    rw [hsize i] at hle
    exact not_lt.mpr hle hi

/-- 以尾段截断坏族仍坏（成员大性由与尾段交保持）。 -/
theorem gf_IsBad.truncate
    (hLup : ∀ {s t : Set α}, s ⊆ t → L s → L t)
    (hLtail : ∀ {s : Set α} {a : α}, L s → L (s ∩ Set.Ici a))
    {A : Set (Set α)} (hA : gf_IsBad L κ A) {a : α} :
    gf_IsBad L κ ((fun C => C ∩ Set.Ici a) '' A) := by
  constructor
  · rintro _ ⟨C, hC, rfl⟩
    exact hLtail (hA.1 C hC)
  · intro B' hB' hcard hmem
    -- 每截断成员选一原像；像不同故原像不同。
    have hrep : ∀ C' : B', ∃ C, C ∈ A ∧ C ∩ Set.Ici a = C'.1 := by
      intro C'
      obtain ⟨C, hC, hC'⟩ := hB' C'.2
      exact ⟨C, hC, hC'⟩
    choose rep hrep_mem hrep_eq using hrep
    have hinj : Function.Injective rep := by
      intro x y hxy
      apply Subtype.ext
      rw [← hrep_eq x, ← hrep_eq y, hxy]
    -- 原像构成 A 的 κ 大小子族，其交包含 ⋂₀B'。
    apply hA.2 (Set.range rep) (by rintro _ ⟨C', rfl⟩; exact hrep_mem C')
      (by rw [Cardinal.mk_range_eq rep hinj]; exact hcard)
    apply hLup _ hmem
    intro x hx
    simp only [Set.mem_sInter] at hx ⊢
    rintro _ ⟨C', rfl⟩
    have hxC' : x ∈ C'.1 := hx C'.1 C'.2
    rw [← hrep_eq C'] at hxC'
    exact hxC'.1

/-- 截断保留基数：每纤维 <κ（κ 个同截断成员的交含该截断、大，矛盾）。 -/
theorem gf_mk_truncate_eq (hκ : κ.IsRegular)
    (hLup : ∀ {s t : Set α}, s ⊆ t → L s → L t)
    (hLtail : ∀ {s : Set α} {a : α}, L s → L (s ∩ Set.Ici a))
    {A : Set (Set α)} (hA : gf_IsBad L κ A) (hsize : κ ≤ #A) {a : α} :
    #((fun C => C ∩ Set.Ici a) '' A) = #A := by
  set A' := (fun C => C ∩ Set.Ici a) '' A with hA'def
  apply le_antisymm Cardinal.mk_image_le
  have hfiber : ∀ C' : Set α, #{C ∈ A | C ∩ Set.Ici a = C'} < κ := by
    intro C'
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, htcard⟩ := gf_exists_subset_mk_eq hge
    have hC'F : L C' := by
      obtain ⟨C, hC⟩ : ∃ C, C ∈ t := by
        by_contra hempty
        push Not at hempty
        rw [Set.eq_empty_of_forall_notMem hempty] at htcard
        simp at htcard
        exact absurd htcard.symm (ne_of_gt hκ.pos)
      have hCmem : C ∈ A ∧ C ∩ Set.Ici a = C' := ht hC
      rw [← hCmem.2]
      exact hLtail (hA.1 C hCmem.1)
    apply hA.2 t (fun C hC => (ht hC).1) htcard
    apply hLup _ hC'F
    intro x hx
    simp only [Set.mem_sInter]
    intro C hC
    have hCeq : C ∩ Set.Ici a = C' := (ht hC).2
    rw [← hCeq] at hx
    exact hx.1
  have hcover : A = ⋃ C' ∈ A', {C ∈ A | C ∩ Set.Ici a = C'} := by
    ext C
    constructor
    · intro hC
      exact Set.mem_biUnion ⟨C, hC, rfl⟩ ⟨hC, rfl⟩
    · intro hC
      obtain ⟨C', -, hCmem⟩ := Set.mem_iUnion₂.mp hC
      exact hCmem.1
  by_cases hsmall : #A' < κ
  · -- <κ 个大小 <κ 的纤维覆盖 A，则 #A<κ，矛盾（σ_i=κ 边界情形）。
    have hlt : #A < κ := by
      rw [hcover, Set.biUnion_eq_iUnion]
      exact (card_iUnion_lt_iff_forall_of_isRegular hκ hsmall).mpr
        (fun C' => hfiber C'.1)
    exact absurd (hsize.trans_lt hlt) (lt_irrefl κ)
  · -- 否则 #A ≤ #A'·κ = #A'。
    push Not at hsmall
    have hAne : A.Nonempty := by
      have hpos : 0 < #A := hκ.pos.trans_le hsize
      obtain ⟨C⟩ := Cardinal.mk_ne_zero_iff.mp hpos.ne'
      exact ⟨C.1, C.2⟩
    obtain ⟨C, hC⟩ := hAne
    haveI : Nonempty A' := ⟨⟨C ∩ Set.Ici a, C, hC, rfl⟩⟩
    calc #A ≤ #A' * κ := by
            rw [hcover]
            refine (Cardinal.mk_biUnion_le _ _).trans ?_
            apply mul_le_mul' le_rfl
            exact ciSup_le (fun C' => (hfiber C'.1).le)
      _ = #A' := Cardinal.mul_eq_left (hκ.aleph0_le.trans hsmall) hsmall
            (ne_of_gt hκ.pos)

/-- **一般滤子引理**：κ 正则、α 呈现 κ、大集谓词 L 向上封闭且与尾段交
保持大、空集不大；共尾大小（指标 ≤κ）皆有坏族且成员皆 P（P 截断下保持），
则有大小恰 μ 的坏族且成员皆 P。 -/
theorem gf_exists_isBad (hκ : κ.IsRegular) (hα : #α = κ)
    (hinit : ∀ a : α, #(Set.Iic a) < κ)
    (hLup : ∀ {s t : Set α}, s ⊆ t → L s → L t)
    (hLtail : ∀ {s : Set α} {a : α}, L s → L (s ∩ Set.Ici a))
    (hLempty : ¬ L (∅ : Set α))
    (hκμ : κ < μ) (hι : #ι ≤ κ) {σ : ι → Cardinal.{u}}
    (hσge : ∀ i, κ ≤ σ i) (hσlt : ∀ i, σ i < μ)
    (hcof : ∀ ν < μ, ∃ i, ν < σ i)
    {A : ι → Set (Set α)} (hbad : ∀ i, gf_IsBad L κ (A i))
    (hsize : ∀ i, #(A i) = σ i)
    {P : Set α → Prop} (hP : ∀ i, ∀ C ∈ A i, P C)
    (hPtrunc : ∀ {C : Set α} {a : α}, P C → P (C ∩ Set.Ici a)) :
    ∃ A₀ : Set (Set α), gf_IsBad L κ A₀ ∧ #A₀ = μ ∧ ∀ C ∈ A₀, P C := by
  rcases eq_or_lt_of_le hι with hιeq | hιlt
  · -- 情形 #ι=κ：第 i 族以第 i 点的尾段截断。
    obtain ⟨e⟩ : Nonempty (ι ≃ α) := Cardinal.eq.mp (hιeq.trans hα.symm)
    set A' : ι → Set (Set α) :=
      fun i => (fun C => C ∩ Set.Ici (e i)) '' A i with hA'def
    have hbad' : ∀ i, gf_IsBad L κ (A' i) :=
      fun i => (hbad i).truncate hLup hLtail
    have hsize' : ∀ i, #(A' i) = σ i := by
      intro i
      rw [hA'def]
      simp only []
      rw [gf_mk_truncate_eq hκ hLup hLtail (hbad i)
        (by rw [hsize i]; exact hσge i), hsize i]
    have hP' : ∀ i, ∀ C ∈ A' i, P C := by
      intro i C hC
      obtain ⟨D, hD, rfl⟩ := hC
      exact hPtrunc (hP i D hD)
    refine ⟨⋃ i, A' i, ⟨?_, ?_⟩,
      gf_mk_iUnion_eq_of_cofinal hκ hκμ hι hσlt hcof hsize', ?_⟩
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact (hbad' i).1 C hi
    · intro B hB hcard
      have hchoice : ∀ C : B, ∃ i, C.1 ∈ A' i := by
        intro C
        exact Set.mem_iUnion.mp (hB C.2)
      choose idx hidx using hchoice
      by_cases hbounded : ∃ a : α, ∀ C : B, e (idx C) ≤ a
      · -- 指标有界：出现的指标 <κ 个，鸽巢。
        obtain ⟨a, ha⟩ := hbounded
        have hsub : B ⊆ ⋃ i : {i // e i ≤ a}, A' i.1 := by
          intro C hC
          exact Set.mem_iUnion.mpr ⟨⟨idx ⟨C, hC⟩, ha ⟨C, hC⟩⟩, hidx ⟨C, hC⟩⟩
        have hindex_lt : #{i // e i ≤ a} < κ := by
          apply lt_of_le_of_lt _ (hinit a)
          apply Cardinal.mk_le_of_injective (f := fun i : {i // e i ≤ a} =>
            (⟨e i.1, i.2⟩ : Set.Iic a))
          intro i j hij
          apply Subtype.ext
          apply e.injective
          exact Subtype.ext_iff.mp hij
        obtain ⟨i, hi⟩ := gf_exists_le_mk_inter_of_mk_lt hκ hindex_lt hsub hcard
        exact gf_sInter_not_large_of_exists_le_mk_inter hLup
          (fun i => hbad' i.1) ⟨i, hi⟩
      · -- 指标无界：每点被某成员排除，⋂₀B=∅ 不大。
        push Not at hbounded
        have hempty : ⋂₀ B = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨C, hC⟩ := hbounded x
          have hxC : x ∈ C.1 := by
            have := hx
            simp only [Set.mem_sInter] at this
            exact this C.1 C.2
          obtain ⟨D, hD, hDeq⟩ := hidx C
          rw [← hDeq] at hxC
          exact not_lt.mpr hxC.2 hC
        rw [hempty]
        exact hLempty
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact hP' i C hi
  · -- 情形 #ι<κ：平凡并，鸽巢。
    refine ⟨⋃ i, A i, ⟨?_, ?_⟩,
      gf_mk_iUnion_eq_of_cofinal hκ hκμ hι hσlt hcof hsize, ?_⟩
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact (hbad i).1 C hi
    · intro B hB hcard
      exact gf_sInter_not_large_of_exists_le_mk_inter hLup hbad
        (gf_exists_le_mk_inter_of_mk_lt hκ hιlt hB hcard)
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact hP i C hi

/-! ## 应用：ω₁ 的 club 与 Galvin 数 -/

variable [TopologicalSpace α] [OrderTopology α]

/-- club：闭且无界（共尾）。 -/
def gf_Club (C : Set α) : Prop :=
  IsClosed C ∧ ∀ x : α, ∃ y ∈ C, x ≤ y

/-- club 滤子成员：包含一个 club。 -/
def gf_Large (s : Set α) : Prop :=
  ∃ C, gf_Club C ∧ C ⊆ s

/-- #α=ℵ₁ 且初始段 <ℵ₁ 时 α 无最大元。 -/
theorem gf_exists_gt (hα : #α = ℵ₁)
    (hinit : ∀ a : α, #(Set.Iic a) < ℵ₁) (x : α) : ∃ y, x < y := by
  by_contra h
  push Not at h
  have : Set.Iic x = Set.univ := by
    ext y
    simp [h y]
  have hlt := hinit x
  rw [this] at hlt
  simp [hα] at hlt

/-- 尾段是 club。 -/
theorem gf_club_Ici (hα : #α = ℵ₁)
    (hinit : ∀ a : α, #(Set.Iic a) < ℵ₁) (a : α) :
    gf_Club (Set.Ici a) := by
  refine ⟨isClosed_Ici, fun x => ?_⟩
  obtain ⟨y, hy⟩ := gf_exists_gt hα hinit (max x a)
  exact ⟨y, le_trans (le_max_right x a) hy.le,
    le_trans (le_max_left x a) hy.le⟩

/-- club 以尾段截断仍是 club（原文保持实际 club 的关键一步）。 -/
theorem gf_Club.truncate (hα : #α = ℵ₁)
    (hinit : ∀ a : α, #(Set.Iic a) < ℵ₁)
    {C : Set α} (hC : gf_Club C) (a : α) :
    gf_Club (C ∩ Set.Ici a) := by
  refine ⟨hC.1.inter isClosed_Ici, fun x => ?_⟩
  obtain ⟨y, hyC, hy⟩ := hC.2 (max x a)
  exact ⟨y, ⟨hyC, le_trans (le_max_right x a) hy⟩,
    le_trans (le_max_left x a) hy⟩

/-- 闭集大（在 club 滤子中）当且仅当无界，即本身是 club：
原文「club 族的交闭，故在滤子中恰当无界」。 -/
theorem gf_club_of_isClosed_large {s : Set α} (hs : IsClosed s)
    (hlarge : gf_Large s) : gf_Club s := by
  obtain ⟨C, hC, hCs⟩ := hlarge
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨y, hyC, hy⟩ := hC.2 x
  exact ⟨y, hCs hyC, hy⟩

/-- Galvin 性质：每 ν⁺ 个 club 的族有 ω₁ 大小子族交为 club。
gp 是满足此性质的最小基数 ν（原文定义）。 -/
def gf_GpProp (α : Type u) [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (ν : Cardinal.{u}) : Prop :=
  ∀ A : Set (Set α), (∀ C ∈ A, gf_Club C) → #A = Order.succ ν →
    ∃ B ⊆ A, #B = ℵ₁ ∧ gf_Club (⋂₀ B)

/-- **应用主定理**（原文展示的蕴含式）：gp=μ、ℵ₁<μ、μ 极限基数、
共尾 ≤ω₁（cf(μ)=ω₁ 的编码：指标 ≤ℵ₁ 的共尾族），则存在大小 μ 的
实际 club 坏族，每 ω₁ 大小子族交有界。 -/
theorem gf_galvin_number_bad_family (hα : #α = ℵ₁)
    (hinit : ∀ a : α, #(Set.Iic a) < ℵ₁)
    {μ : Cardinal.{u}} (hμ : ℵ₁ < μ)
    (hμlim : ∀ ν < μ, Order.succ ν < μ)
    {ι : Type u} (hι : #ι ≤ ℵ₁) {τ : ι → Cardinal.{u}}
    (hτlt : ∀ i, τ i < μ) (hcof : ∀ ν < μ, ∃ i, ν < τ i)
    (hgp : gf_GpProp α μ) (hmin : ∀ ν < μ, ¬ gf_GpProp α ν) :
    ∃ A : Set (Set α), (∀ C ∈ A, gf_Club C) ∧ #A = μ ∧
      ∀ B ⊆ A, #B = ℵ₁ → ∃ a : α, ∀ x ∈ ⋂₀ B, x ≤ a := by
  -- 每 i 取 ν i = max (τ i) ℵ₁ < μ；最小性给大小 (ν i)⁺ 的 club 坏族。
  set ν : ι → Cardinal.{u} := fun i => max (τ i) ℵ₁ with hνdef
  have hνlt : ∀ i, ν i < μ := fun i => max_lt (hτlt i) hμ
  have hνge : ∀ i, ℵ₁ ≤ ν i := fun i => le_max_right _ _
  have hwit : ∀ i, ∃ A : Set (Set α), (∀ C ∈ A, gf_Club C) ∧
      #A = Order.succ (ν i) ∧
      ∀ B ⊆ A, #B = ℵ₁ → ¬ gf_Club (⋂₀ B) := by
    intro i
    by_contra h
    push Not at h
    apply hmin (ν i) (hνlt i)
    intro A hAclub hAsize
    exact h A hAclub hAsize
  choose A hAclub hAsize hAbad using hwit
  -- club 坏族即 club 滤子意义的坏族：交大且闭则为 club。
  have hbad : ∀ i, gf_IsBad gf_Large ℵ₁ (A i) := by
    intro i
    refine ⟨fun C hC => ⟨C, hAclub i C hC, Subset.rfl⟩, ?_⟩
    intro B hB hcard hlarge
    have hclosed : IsClosed (⋂₀ B) :=
      isClosed_sInter (fun C hC => (hAclub i C (hB hC)).1)
    exact hAbad i B hB hcard (gf_club_of_isClosed_large hclosed hlarge)
  -- σ i = (ν i)⁺ 共尾、ℵ₁≤σ i<μ，套用一般引理，P = club。
  have hLup : ∀ {s t : Set α}, s ⊆ t → gf_Large s → gf_Large t := by
    intro s t hsub hlarge
    obtain ⟨C, hC, hCs⟩ := hlarge
    exact ⟨C, hC, hCs.trans hsub⟩
  have hLtail : ∀ {s : Set α} {a : α}, gf_Large s →
      gf_Large (s ∩ Set.Ici a) := by
    intro s a hlarge
    obtain ⟨C, hC, hCs⟩ := hlarge
    exact ⟨C ∩ Set.Ici a, hC.truncate hα hinit a,
      Set.inter_subset_inter hCs Subset.rfl⟩
  have hLempty : ¬ gf_Large (∅ : Set α) := by
    rintro ⟨C, hC, hCs⟩
    obtain ⟨x⟩ : Nonempty α := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : #α = 0 := Cardinal.mk_eq_zero_iff.mpr hempty
      rw [h0] at hα
      have hpos : (0 : Cardinal.{u}) < ℵ₁ :=
        lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_aleph_one
      rw [← hα] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨y, hyC, -⟩ := hC.2 x
    exact hCs hyC
  obtain ⟨A₀, hA₀bad, hA₀size, hA₀club⟩ := gf_exists_isBad
    (κ := ℵ₁) (μ := μ) (L := gf_Large) (P := gf_Club)
    isRegular_aleph_one hα hinit hLup hLtail hLempty
    hμ hι
    (σ := fun i => Order.succ (ν i))
    (fun i => (hνge i).trans (Order.le_succ (ν i)))
    (fun i => hμlim (ν i) (hνlt i))
    (fun ν' hν' => by
      obtain ⟨i, hi⟩ := hcof ν' hν'
      exact ⟨i, lt_trans (lt_of_lt_of_le hi (le_max_left _ _))
        (Order.lt_succ (ν i))⟩)
    hbad hAsize hAclub
    (fun hC => hC.truncate hα hinit _)
  refine ⟨A₀, hA₀club, hA₀size, ?_⟩
  intro B hB hcard
  -- 交若无界则闭+无界=club、大，与坏性矛盾；故有界。
  by_contra h
  push Not at h
  have hclub : gf_Club (⋂₀ B) := by
    refine ⟨isClosed_sInter (fun C hC => (hA₀club C (hB hC)).1), fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h x
    exact ⟨y, hy, hxy.le⟩
  exact hA₀bad.2 B hB hcard ⟨⋂₀ B, hclub, Subset.rfl⟩

end Gf
