/-
二项边理想 v-数两公式整题形式化 · 公式层。
覆盖：§4 类 𝒰(S) 与公式 (5)、原子/上横截与公式 (7) 两方向、
可行性（全原子集为上横截、V∖S 为下横截）、§5 边界情形
（S=∅ 非完全时两公式均为连通支配数；G 完全时均为 0）。
未形式化：§5 剖面清单的复杂度计数估计（算法分析，非公式结论）
与 §6 有限机检（诊断性计算）。原文引用的 Liwski 定义已在 §1
复述并在此直接采用，无外部定理假设。
-/
import BevnProfiles
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace BinomialEdgeIdealVNumbers

open SimpleGraph Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (σ : BevnSetup V ι)

namespace BevnSetup

/-- 类 `𝒰(S)`（§4）：局部可容许且交每个 nice 保留剖面 `R ≠ S`。 -/
def ClassU (U : Finset V) : Prop :=
  σ.LocalAdm U ∧ ∀ p : BevnProfile σ, p.Retained → p.Nice → p.R ≠ σ.S →
    (p.R ∩ U).Nonempty

/-- `v_S^-(G)`（§1 式 (1)）。 -/
noncomputable def vMinus : ℕ :=
  sInf {n | ∃ U : Finset V, σ.LowerTransversal U ∧ U.card = n}

/-- 公式 (5) 右端。 -/
noncomputable def vMinusFormula : ℕ :=
  sInf {n | ∃ U : Finset V, σ.ClassU U ∧ U.card = n}

/-- `𝒰(S)` 恰为下横截类（§4 公式 (5) 的证明）。 -/
theorem classU_iff_lowerTransversal {U : Finset V} :
    σ.ClassU U ↔ σ.LowerTransversal U := by
  constructor
  · rintro ⟨hU, hmeet⟩
    refine ⟨hU.1, fun R hR hnice hRS => ?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint R U := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    obtain ⟨p, hp, hpR, hpnice⟩ := σ.exists_profile_of_localAdm_disjoint hU hR hdisj
    obtain ⟨x, hx⟩ := hmeet p hp (hpnice.mpr hnice) (by rw [hpR]; exact hRS)
    rw [hpR] at hx
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1
      (Finset.mem_inter.mp hx).2
  · intro hU
    refine ⟨σ.localAdm_of_lowerTransversal hU, fun p hp hpnice hpRS => ?_⟩
    exact hU.2 p.R (p.isCutset_R hp) ((p.nice_iff hp).mp hpnice) hpRS

/-- 公式 (5)：`v_S^-(G) = min_{U ∈ 𝒰(S)} |U|`。 -/
theorem vMinus_eq_formula : σ.vMinus = σ.vMinusFormula := by
  unfold vMinus vMinusFormula
  congr 1
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, σ.classU_iff_lowerTransversal.mpr hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, σ.classU_iff_lowerTransversal.mp hU, rfl⟩

/-- 可行性（§4 末）：`V∖S` 是下横截。nice 的 `R ≠ S` 不能含于 `S`。 -/
theorem lowerTransversal_compl : σ.LowerTransversal σ.Sᶜ := by
  refine ⟨Finset.Subset.rfl, fun R hR hnice hRS => ?_⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hRSsub : R ⊆ σ.S := by
    intro x hx
    by_contra hxS
    have : x ∈ R ∩ σ.Sᶜ :=
      Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hxS⟩
    rw [hempty] at this
    exact Finset.notMem_empty x this
  obtain ⟨s, hsS, hsR⟩ : ∃ s ∈ σ.S, s ∉ R := by
    by_contra hc
    push_neg at hc
    exact hRS (Finset.Subset.antisymm hRSsub hc)
  obtain ⟨y, z, hyS, hzS, hadjy, hadjz, hnr⟩ := σ.hS.2 s hsS
  obtain ⟨i, hi⟩ := σ.hcomp_cover y hyS
  obtain ⟨j, hj⟩ := σ.hcomp_cover z hzS
  have hij : i ≠ j := by
    rintro rfl
    exact hnr ((σ.hcomp_conn i y hi z hj).mono (fun w hw =>
      σ.not_mem_S_of_mem_comp hw))
  exact hnice i j hij y hi (fun h => hyS (hRSsub h)) z hj
    (fun h => hzS (hRSsub h))
    ((Reach.of_adj (by simpa using fun h => hyS (hRSsub h))
      (by simpa using hsR) hadjy.symm).trans
      (Reach.of_adj (by simpa using hsR)
        (by simpa using fun h => hzS (hRSsub h)) hadjz))

theorem exists_lowerTransversal_card_eq_vMinus :
    ∃ U : Finset V, σ.LowerTransversal U ∧ U.card = σ.vMinus := by
  have hne : {n | ∃ U : Finset V, σ.LowerTransversal U ∧ U.card = n}.Nonempty :=
    ⟨σ.Sᶜ.card, σ.Sᶜ, σ.lowerTransversal_compl, rfl⟩
  have := Nat.sInf_mem hne
  exact this

/-- 原子（§1）：单点 `{x}`（`x ∉ S`）或跨分量点对 `{x,y}`。 -/
def Atom (a : Finset V) : Prop :=
  (∃ x ∉ σ.S, a = {x}) ∨
    ∃ x y i j, i ≠ j ∧ x ∈ σ.comp i ∧ y ∈ σ.comp j ∧ a = {x, y}

/-- 原子在 `M(R)` 中依赖（§1 的组合刻画）。 -/
def Dependent (R : Finset V) (a : Finset V) : Prop :=
  (a ∩ R).Nonempty ∨
    (a.card = 2 ∧ ∀ x ∈ a, x ∉ R ∧ ∀ y ∈ a, Reach σ.G (↑R)ᶜ x y)

/-- 上横截（§1 式 (2)）。 -/
def UpperTransversal (F : Finset (Finset V)) : Prop :=
  (∀ a ∈ F, σ.Atom a) ∧ ∀ R : Finset V, IsCutset σ.G R → R ≠ σ.S →
    ∃ a ∈ F, σ.Dependent R a

/-- 原子集总权重 `∑_{a∈ℱ}|a|`。 -/
def weight (F : Finset (Finset V)) : ℕ := ∑ a ∈ F, a.card

/-- 支撑 `⋃ℱ`。 -/
def support (F : Finset (Finset V)) : Finset V := F.biUnion id

/-- `v_S^+(G)`（§1 式 (2)）。 -/
noncomputable def vPlus : ℕ :=
  sInf {n | ∃ F : Finset (Finset V), σ.UpperTransversal F ∧ weight F = n}

/-- 辅助图度数（邻居数）。 -/
noncomputable def deg (L : SimpleGraph ι) (i : ι) : ℕ :=
  (@Finset.filter ι (L.Adj i) (Classical.decPred _) Finset.univ).card

/-- 合并检测辅助图（§4 式 (6)）：边只在有支撑的分量间，
每个与支撑不交的保留剖面都合并某条边的两端。 -/
def MergeDetecting (U : Finset V) (L : SimpleGraph ι) : Prop :=
  (∀ i, U ∩ σ.comp i = ∅ → ∀ j, ¬ L.Adj i j) ∧
  ∀ p : BevnProfile σ, p.Retained → p.R ≠ σ.S → Disjoint p.R U →
    ∃ i j, L.Adj i j ∧ p.label (Sum.inl i) = p.label (Sum.inl j)

/-- 公式 (7) 右端。 -/
noncomputable def vPlusFormula : ℕ :=
  sInf {n | ∃ U : Finset V, ∃ L : SimpleGraph ι, σ.ClassU U ∧
    σ.MergeDetecting U L ∧
    (∑ i, max (U ∩ σ.comp i).card (deg L i)) = n}

/-- 原子基数按分量分解（权重双计数）。 -/
theorem card_atom_eq_sum {a : Finset V} (ha : σ.Atom a) :
    a.card = ∑ i, (a ∩ σ.comp i).card := by
  classical
  rcases ha with ⟨x, hxS, rfl⟩ | ⟨x, y, i₀, j₀, hij, hx, hy, rfl⟩
  · obtain ⟨i₀, hi₀⟩ := σ.hcomp_cover x hxS
    symm
    have h1 : ({x} ∩ σ.comp i₀).card = ({x} : Finset V).card := by
      rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi₀)]
    rw [← h1]
    apply Finset.sum_eq_single i₀
    · intro i _ hii₀
      have : {x} ∩ σ.comp i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        rw [Finset.mem_singleton] at hw1
        subst hw1
        exact hii₀ (σ.comp_unique hw2 hi₀)
      rw [this, Finset.card_empty]
    · simp
  · have hxy : x ≠ y := fun h =>
      hij (σ.comp_unique hx (h ▸ hy))
    symm
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀}) (fun i _ hi => ?_)]
    · rw [Finset.sum_pair hij]
      have h1 : {x, y} ∩ σ.comp i₀ = {x} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hw⟩
          · rfl
          · exact absurd (σ.comp_unique hw hy) hij
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      have h2 : {x, y} ∩ σ.comp j₀ = {y} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hw⟩
          · exact absurd (σ.comp_unique hw hx) (Ne.symm hij)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hy⟩
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton,
        Finset.card_pair hxy]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have : {x, y} ∩ σ.comp i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
        rcases hw1 with rfl | rfl
        · exact hi.1 (σ.comp_unique hw2 hx)
        · exact hi.2 (σ.comp_unique hw2 hy)
      rw [this, Finset.card_empty]

/-- 权重 = 各分量入射数之和。 -/
theorem weight_eq_sum_inc {F : Finset (Finset V)}
    (hF : ∀ a ∈ F, σ.Atom a) :
    weight F = ∑ i, ∑ a ∈ F, (a ∩ σ.comp i).card := by
  unfold weight
  rw [Finset.sum_congr rfl (fun a ha => σ.card_atom_eq_sum (hF a ha))]
  exact Finset.sum_comm


/-- 公式 (7) 下界（§4）：上横截的支撑属于 `𝒰(S)`，其点对原子给出
合并检测图，权重不小于右端。 -/
theorem exists_classU_merge_le_weight {F : Finset (Finset V)}
    (hF : σ.UpperTransversal F) :
    ∃ U : Finset V, ∃ L : SimpleGraph ι, σ.ClassU U ∧
      σ.MergeDetecting U L ∧
      (∑ i, max (U ∩ σ.comp i).card (deg L i)) ≤ weight F := by
  classical
  obtain ⟨v₀, -⟩ : ∃ v, v ∉ σ.S := by
    by_contra hc
    push_neg at hc
    exact σ.hS.1 (Finset.eq_univ_of_forall hc)
  set U := support F with hU
  -- 支撑含于 Sᶜ 且为下横截
  have hUsub : U ⊆ σ.Sᶜ := by
    intro x hx
    rw [hU, support, Finset.mem_biUnion] at hx
    obtain ⟨a, haF, hxa⟩ := hx
    simp only [id] at hxa
    rcases hF.1 a haF with ⟨y, hyS, rfl⟩ | ⟨y, z, i, j, -, hy, hz, rfl⟩
    · rw [Finset.mem_singleton] at hxa
      exact Finset.mem_compl.mpr (hxa ▸ hyS)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
      rcases hxa with rfl | rfl
      · exact Finset.mem_compl.mpr (σ.not_mem_S_of_mem_comp hy)
      · exact Finset.mem_compl.mpr (σ.not_mem_S_of_mem_comp hz)
  have hmem_support : ∀ {a : Finset V} {x : V}, a ∈ F → x ∈ a → x ∈ U := by
    intro a x haF hxa
    rw [hU, support, Finset.mem_biUnion]
    exact ⟨a, haF, hxa⟩
  have hUlower : σ.LowerTransversal U := by
    refine ⟨hUsub, fun R hR hnice hRS => ?_⟩
    obtain ⟨a, haF, hdep⟩ := hF.2 R hR hRS
    rcases hdep with ⟨x, hx⟩ | ⟨hcard, hdep⟩
    · obtain ⟨hxa, hxR⟩ := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hxR, hmem_support haF hxa⟩⟩
    · rcases hF.1 a haF with ⟨x, -, rfl⟩ | ⟨x, y, i, j, hij, hx, hy, rfl⟩
      · simp at hcard
      · have hxR : x ∉ R := (hdep x (by simp)).1
        have hyR : y ∉ R := (hdep y (by simp)).1
        have hr : Reach σ.G (↑R)ᶜ x y :=
          (hdep x (by simp)).2 y (by simp)
        exact absurd hr (hnice i j hij x hx hxR y hy hyR)
  -- 辅助图 L：边 = 点对原子的分量对
  set L : SimpleGraph ι :=
    { Adj := fun i j => i ≠ j ∧ ∃ a ∈ F, ∃ x y, a = {x, y} ∧
        x ∈ σ.comp i ∧ y ∈ σ.comp j
      symm := ⟨fun {i j} h => by
        obtain ⟨hij, c, haF, x, y, rfl, hx, hy⟩ := h
        exact ⟨hij.symm, {x, y}, haF, y, x, Finset.pair_comm x y, hy, hx⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ } with hL
  have hmerge : σ.MergeDetecting U L := by
    constructor
    · intro i hi j hadj
      obtain ⟨-, a, haF, x, y, rfl, hx, -⟩ := hadj
      have : x ∈ U ∩ σ.comp i :=
        Finset.mem_inter.mpr ⟨hmem_support haF (by simp), hx⟩
      rw [hi] at this
      exact Finset.notMem_empty x this
    · intro p hp hpRS hdisj
      obtain ⟨a, haF, hdep⟩ := hF.2 p.R (p.isCutset_R hp) hpRS
      rcases hdep with ⟨x, hx⟩ | ⟨hcard, hdep⟩
      · obtain ⟨hxa, hxR⟩ := Finset.mem_inter.mp hx
        exact absurd (hmem_support haF hxa)
          (Finset.disjoint_left.mp hdisj hxR)
      · rcases hF.1 a haF with ⟨x, -, rfl⟩ | ⟨x, y, i, j, hij, hx, hy, rfl⟩
        · simp at hcard
        · have hxR : x ∉ p.R := (hdep x (by simp)).1
          have hyR : y ∉ p.R := (hdep y (by simp)).1
          have hr : Reach σ.G (↑p.R)ᶜ x y :=
            (hdep x (by simp)).2 y (by simp)
          have hi : i ∈ p.I := by
            by_contra hi
            exact hxR (p.comp_subset_R_of_not_mem_I hp hi hx)
          have hj : j ∈ p.I := by
            by_contra hj
            exact hyR (p.comp_subset_R_of_not_mem_I hp hj hy)
          have hxF : x ∈ p.F i := by
            rw [p.F_eq_comp_sdiff_R hp hi]
            exact Finset.mem_sdiff.mpr ⟨hx, hxR⟩
          have hyF : y ∈ p.F j := by
            rw [p.F_eq_comp_sdiff_R hp hj]
            exact Finset.mem_sdiff.mpr ⟨hy, hyR⟩
          exact ⟨i, j, ⟨hij, {x, y}, haF, x, y, rfl, hx, hy⟩,
            p.label_eq_of_reach_mem_Y hp hr (p.mem_Y_label_inl hi hxF)
              (p.mem_Y_label_inl hj hyF)⟩
  refine ⟨U, L, σ.classU_iff_lowerTransversal.mpr hUlower, hmerge, ?_⟩
  -- 入射计数：|U_i| 与 d_L(i) 均不超过分量 i 的入射数
  have hinc : ∀ i, max (U ∩ σ.comp i).card (deg L i) ≤
      ∑ a ∈ F, (a ∩ σ.comp i).card := by
    intro i
    refine max_le_iff.mpr ⟨?_, ?_⟩
    · -- 每个支撑点至少被一个原子使用
      have hchoice : ∀ u : V, ∃ a : Finset V,
          u ∈ U ∩ σ.comp i → a ∈ F ∧ u ∈ a := by
        intro u
        by_cases hu : u ∈ U ∩ σ.comp i
        · have huU : u ∈ U := (Finset.mem_inter.mp hu).1
          rw [hU, support, Finset.mem_biUnion] at huU
          obtain ⟨a, haF, hua⟩ := huU
          exact ⟨a, fun _ => ⟨haF, hua⟩⟩
        · exact ⟨∅, fun h => absurd h hu⟩
      choose aOf haOf using hchoice
      calc (U ∩ σ.comp i).card
          ≤ (F.sigma (fun a => a ∩ σ.comp i)).card := by
            apply Finset.card_le_card_of_injOn (fun u => ⟨aOf u, u⟩)
            · intro u hu
              simp only [Finset.mem_coe, Finset.mem_sigma]
              exact ⟨(haOf u hu).1,
                Finset.mem_inter.mpr ⟨(haOf u hu).2,
                  (Finset.mem_inter.mp hu).2⟩⟩
            · intro u _ v _ h
              exact congrArg Sigma.snd h
        _ = ∑ a ∈ F, (a ∩ σ.comp i).card := Finset.card_sigma _ _
    · -- 每条入射边对应一个点对原子
      set N := Finset.univ.filter (L.Adj i) with hN
      have hchoice : ∀ j : ι, ∃ a : Finset V, ∃ x y : V,
          j ∈ N → a ∈ F ∧ x ∈ σ.comp i ∧ y ∈ σ.comp j ∧ a = {x, y} := by
        intro j
        by_cases hj : j ∈ N
        · have hadj : L.Adj i j := (Finset.mem_filter.mp hj).2
          obtain ⟨-, a, haF, x, y, rfl, hx, hy⟩ := hadj
          exact ⟨{x, y}, x, y, fun _ => ⟨haF, hx, hy, rfl⟩⟩
        · exact ⟨∅, v₀, v₀, fun h => absurd h hj⟩
      choose aOf xOf yOf hOf using hchoice
      calc deg L i = N.card := by unfold deg; rw [hN]; congr 1; ext j; simp
        _ ≤ (F.sigma (fun a => a ∩ σ.comp i)).card := by
            apply Finset.card_le_card_of_injOn (fun j => ⟨aOf j, xOf j⟩)
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_sigma]
              obtain ⟨haF, hx, -, heq⟩ := hOf j hj
              refine ⟨haF, Finset.mem_inter.mpr ⟨?_, hx⟩⟩
              rw [heq]; simp
            · intro j hj k hk h
              obtain ⟨haj, hxj, hyj, haj'⟩ := hOf j hj
              obtain ⟨hak, hxk, hyk, hak'⟩ := hOf k hk
              have haa : aOf j = aOf k := congrArg Sigma.fst h
              have hxx : xOf j = xOf k := congrArg Sigma.snd h
              rw [haj', hak', hxx] at haa
              have hymem : yOf j ∈ ({xOf k, yOf k} : Finset V) := by
                rw [← haa]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
              rcases hymem with hyx | hyy
              · have hij : i ≠ j := ((Finset.mem_filter.mp hj).2).1
                exact absurd (σ.comp_unique (hyx ▸ hyj) hxk) (Ne.symm hij)
              · exact σ.comp_unique (hyy ▸ hyj) hyk
        _ = ∑ a ∈ F, (a ∩ σ.comp i).card := Finset.card_sigma _ _
  calc (∑ i, max (U ∩ σ.comp i).card (deg L i))
      ≤ ∑ i, ∑ a ∈ F, (a ∩ σ.comp i).card :=
        Finset.sum_le_sum (fun i _ => hinc i)
    _ = weight F := (σ.weight_eq_sum_inc hF.1).symm


/-- 端点指派（§4 上界）：从邻居集到 `U_i` 的映射恰用
`min(|U_i|, d_L(i))` 个不同顶点。 -/
theorem exists_assign {s : Finset ι} {t : Finset V} (ht : t.Nonempty) :
    ∃ f : ι → V, (∀ j ∈ s, f j ∈ t) ∧
      (s.image f).card = min s.card t.card := by
  classical
  induction s using Finset.induction with
  | empty =>
      exact ⟨fun _ => ht.choose, by simp, by simp⟩
  | @insert a s has ih =>
      obtain ⟨f, hf, hcard⟩ := ih
      by_cases hsub : s.image f ⊂ t
      · obtain ⟨w, hwt, hwimg⟩ := Finset.exists_of_ssubset hsub
        refine ⟨Function.update f a w, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · rw [Function.update_self]; exact hwt
          · rw [Function.update_of_ne (a := j) (a' := a) (by intro h; subst h; exact has hj)]
            exact hf j hj
        · have himg : (insert a s).image (Function.update f a w) =
              insert w (s.image f) := by
            rw [Finset.image_insert, Function.update_self]
            congr 1
            apply Finset.image_congr
            intro j hj
            exact Function.update_of_ne (a := j) (a' := a) (by intro h; subst h; exact has hj) w f
          rw [himg, Finset.card_insert_of_notMem hwimg, hcard,
            Finset.card_insert_of_notMem has]
          have hlt : (s.image f).card < t.card := Finset.card_lt_card hsub
          omega
      · have himg_eq : s.image f = t := by
          apply Finset.Subset.antisymm
          · intro u hu
            rw [Finset.mem_image] at hu
            obtain ⟨j, hj, rfl⟩ := hu
            exact hf j hj
          · intro w hw
            by_contra hwimg
            exact hsub (Finset.ssubset_iff_subset_ne.mpr
              ⟨fun u hu => by
                rw [Finset.mem_image] at hu
                obtain ⟨j, hj, rfl⟩ := hu
                exact hf j hj,
               fun h => hwimg (h.symm ▸ hw)⟩)
        refine ⟨Function.update f a ht.choose, ?_, ?_⟩
        · intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · rw [Function.update_self]; exact ht.choose_spec
          · rw [Function.update_of_ne (a := j) (a' := a) (by intro h; subst h; exact has hj)]
            exact hf j hj
        · have himg : (insert a s).image (Function.update f a ht.choose) =
              insert ht.choose (s.image f) := by
            rw [Finset.image_insert, Function.update_self]
            congr 1
            apply Finset.image_congr
            intro j hj
            exact Function.update_of_ne (a := j) (a' := a) (by intro h; subst h; exact has hj) ht.choose f
          have hmem : ht.choose ∈ s.image f := by rw [himg_eq]; exact ht.choose_spec
          rw [himg, Finset.insert_eq_of_mem hmem, hcard,
            Finset.card_insert_of_notMem has]
          have : min s.card t.card = t.card := by
            rw [← hcard, himg_eq]
          omega


/-- 公式 (7) 上界（§4）：每条边选一个点对原子、端点指派恰用
`min(|U_i|,d_L(i))` 个顶点，未用顶点补单点原子。 -/
theorem exists_upper_weight_eq {U : Finset V} {L : SimpleGraph ι}
    (hU : σ.ClassU U) (hL : σ.MergeDetecting U L) :
    ∃ F : Finset (Finset V), σ.UpperTransversal F ∧
      weight F = ∑ i, max (U ∩ σ.comp i).card (deg L i) := by
  classical
  obtain ⟨v₀, -⟩ : ∃ v, v ∉ σ.S := by
    by_contra hc
    push_neg at hc
    exact σ.hS.1 (Finset.eq_univ_of_forall hc)
  set N : ι → Finset ι := fun i => Finset.univ.filter (L.Adj i) with hN
  have hdeg : ∀ i, deg L i = (N i).card := fun i => rfl
  -- 端点指派 f i : 邻居 → U_i
  have hchoice : ∀ i, ∃ f : ι → V,
      (∀ j ∈ N i, f j ∈ U ∩ σ.comp i) ∧
      ((N i).image f).card = min (U ∩ σ.comp i).card (deg L i) := by
    intro i
    by_cases hUi : (U ∩ σ.comp i).Nonempty
    · obtain ⟨f, hf, hcard⟩ := exists_assign (s := N i) hUi
      exact ⟨f, hf, by rw [hcard, hdeg, min_comm]⟩
    · have hNempty : N i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hadj : L.Adj i j := (Finset.mem_filter.mp hj).2
        have hUi' : U ∩ σ.comp i = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hUi
        exact hL.1 i hUi' j hadj
      refine ⟨fun _ => v₀, by simp [hNempty], ?_⟩
      rw [hNempty, hdeg]
      simp [Finset.not_nonempty_iff_eq_empty.mp hUi]
  choose f hf_maps hf_card using hchoice
  -- 边原子与单点原子
  set atomOfEdge : Sym2 ι → Finset V :=
    Sym2.lift ⟨fun i j => {f i j, f j i}, fun i j => Finset.pair_comm _ _⟩
    with hatom
  have hatom_mk : ∀ i j, atomOfEdge s(i, j) = {f i j, f j i} :=
    fun i j => rfl
  set pairs := L.edgeFinset.image atomOfEdge with hpairs
  set singles := Finset.univ.biUnion
    (fun i => ((U ∩ σ.comp i) \ (N i).image (f i)).image (fun x => ({x} : Finset V))) with hsingles
  refine ⟨pairs ∪ singles, ⟨?_, ?_⟩, ?_⟩
  · -- 全部为原子
    intro a ha
    rw [Finset.mem_union] at ha
    rcases ha with ha | ha
    · rw [hpairs, Finset.mem_image] at ha
      obtain ⟨e, he, rfl⟩ := ha
      induction e using Sym2.ind with
      | _ i j =>
          replace he : L.Adj i j := by simpa using he
          rw [hatom_mk]
          refine Or.inr ⟨f i j, f j i, i, j, fun h => L.irrefl (h ▸ he),
            (Finset.mem_inter.mp (hf_maps i j (by
              rw [hN]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩))).2,
            (Finset.mem_inter.mp (hf_maps j i (by
              rw [hN]; exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, he.symm⟩))).2, rfl⟩
    · rw [hsingles, Finset.mem_biUnion] at ha
      obtain ⟨i, -, ha⟩ := ha
      rw [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have hxU : x ∈ U ∩ σ.comp i := (Finset.mem_sdiff.mp hx).1
      exact Or.inl ⟨x, σ.not_mem_S_of_mem_comp
        (Finset.mem_inter.mp hxU).2, rfl⟩
  · -- 上横截
    intro R hR hRS
    by_cases hmeet : ∃ x ∈ R, x ∈ U
    · obtain ⟨x, hxR, hxU⟩ := hmeet
      obtain ⟨i, hi⟩ := σ.hcomp_cover x (by
        have := hU.1.1 hxU
        simpa using this)
      by_cases hximg : x ∈ (N i).image (f i)
      · rw [Finset.mem_image] at hximg
        obtain ⟨j, hjN, hjx⟩ := hximg
        have hadj : L.Adj i j := (Finset.mem_filter.mp hjN).2
        refine ⟨atomOfEdge s(i, j), Finset.mem_union_left _ ?_,
          Or.inl ⟨x, Finset.mem_inter.mpr ⟨?_, hxR⟩⟩⟩
        · rw [hpairs, Finset.mem_image]
          exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
        · rw [hatom_mk, ← hjx]; simp
      · refine ⟨{x}, Finset.mem_union_right _ ?_,
          Or.inl ⟨x, Finset.mem_inter.mpr ⟨by simp, hxR⟩⟩⟩
        rw [hsingles, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨hxU, hi⟩, hximg⟩, rfl⟩⟩
    · push_neg at hmeet
      have hdisj : Disjoint R U :=
        Finset.disjoint_left.mpr (fun x hxR hxU => hmeet x hxR hxU)
      obtain ⟨p, hp, hpR, -⟩ :=
        σ.exists_profile_of_localAdm_disjoint hU.1 hR hdisj
      obtain ⟨i, j, hadj, hlabel⟩ := hL.2 p hp (by rw [hpR]; exact hRS)
        (by rw [hpR]; exact hdisj)
      have hfi : f i j ∈ U ∩ σ.comp i :=
        hf_maps i j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩)
      have hfj : f j i ∈ U ∩ σ.comp j :=
        hf_maps j i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj.symm⟩)
      have hfiR : f i j ∉ R := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_inter.mp hfi).1
      have hfjR : f j i ∉ R := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_inter.mp hfj).1
      have hiI : i ∈ p.I := by
        by_contra hi
        exact hfiR (hpR ▸ p.comp_subset_R_of_not_mem_I hp hi
          (Finset.mem_inter.mp hfi).2)
      have hjI : j ∈ p.I := by
        by_contra hj
        exact hfjR (hpR ▸ p.comp_subset_R_of_not_mem_I hp hj
          (Finset.mem_inter.mp hfj).2)
      have hreach : Reach σ.G (↑R)ᶜ (f i j) (f j i) := by
        have h1 : f i j ∈ p.Y (p.label (Sum.inl i)) := by
          apply p.mem_Y_label_inl hiI
          rw [p.F_eq_comp_sdiff_R hp hiI, hpR]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hfi).2, hfiR⟩
        have h2 : f j i ∈ p.Y (p.label (Sum.inl i)) := by
          rw [hlabel]
          apply p.mem_Y_label_inl hjI
          rw [p.F_eq_comp_sdiff_R hp hjI, hpR]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hfj).2, hfjR⟩
        have := p.reach_of_mem_Y hp h1 h2
        rwa [hpR] at this
      refine ⟨atomOfEdge s(i, j), Finset.mem_union_left _ ?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [hpairs, Finset.mem_image]
        exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
      · rw [hatom_mk, Finset.card_pair]
        intro h
        have hij : i = j := σ.comp_unique (Finset.mem_inter.mp hfi).2
          (h ▸ (Finset.mem_inter.mp hfj).2)
        exact L.irrefl (hij ▸ hadj)
      · intro x hx
        rw [hatom_mk] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨hfiR, fun y hy => by
            rw [hatom_mk] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Reach.refl hfiR
            · exact hreach⟩
        · exact ⟨hfjR, fun y hy => by
            rw [hatom_mk] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hreach.symm
            · exact Reach.refl hfjR⟩
  · -- 权重计数
    have hdisj_ps : Disjoint pairs singles := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [hpairs, Finset.mem_image] at ha
      obtain ⟨e, he, rfl⟩ := ha
      rw [hsingles, Finset.mem_biUnion] at hb
      obtain ⟨i, -, hb⟩ := hb
      rw [Finset.mem_image] at hb
      obtain ⟨x, -, hx⟩ := hb
      induction e using Sym2.ind with
      | _ i' j' =>
          replace he : L.Adj i' j' := by simpa using he
          rw [hatom_mk] at hx
          have hfi : f i' j' ∈ σ.comp i' :=
            (Finset.mem_inter.mp (hf_maps i' j'
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j', he⟩))).2
          have hfj : f j' i' ∈ σ.comp j' :=
            (Finset.mem_inter.mp (hf_maps j' i'
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i', he.symm⟩))).2
          have hcard : ({f i' j', f j' i'} : Finset V).card = 2 := by
            rw [Finset.card_pair]
            intro h
            exact L.irrefl ((σ.comp_unique hfi (h ▸ hfj)) ▸ he)
          rw [← hx, Finset.card_singleton] at hcard
          omega
    have hpairs_weight : ∑ a ∈ pairs, a.card = 2 * L.edgeFinset.card := by
      rw [hpairs, Finset.sum_image]
      · rw [Finset.sum_const_nat (fun e he => ?_), mul_comm]
        · induction e using Sym2.ind with
          | _ i j =>
              replace he : L.Adj i j := by simpa using he
              rw [hatom_mk, Finset.card_pair]
              intro h
              have hfi : f i j ∈ σ.comp i :=
                (Finset.mem_inter.mp (hf_maps i j
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩))).2
              have hfj : f j i ∈ σ.comp j :=
                (Finset.mem_inter.mp (hf_maps j i
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he.symm⟩))).2
              exact L.irrefl ((σ.comp_unique hfi (h ▸ hfj)) ▸ he)
      · -- 边原子单射：端点分量回收边
        intro e he e' he' heq
        induction e using Sym2.ind with
        | _ i j =>
          induction e' using Sym2.ind with
          | _ i' j' =>
              replace he : L.Adj i j := by simpa using he
              replace he' : L.Adj i' j' := by simpa using he'
              rw [hatom_mk, hatom_mk] at heq
              have hfi : f i j ∈ σ.comp i :=
                (Finset.mem_inter.mp (hf_maps i j
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩))).2
              have hfj : f j i ∈ σ.comp j :=
                (Finset.mem_inter.mp (hf_maps j i
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he.symm⟩))).2
              have hfi' : f i' j' ∈ σ.comp i' :=
                (Finset.mem_inter.mp (hf_maps i' j'
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j', he'⟩))).2
              have hfj' : f j' i' ∈ σ.comp j' :=
                (Finset.mem_inter.mp (hf_maps j' i'
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ i', he'.symm⟩))).2
              have hm1 : f i j ∈ ({f i' j', f j' i'} : Finset V) := by
                rw [← heq]; simp
              have hm2 : f j i ∈ ({f i' j', f j' i'} : Finset V) := by
                rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              have hij : i ≠ j := fun h => L.irrefl (h ▸ he)
              rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
              · exact absurd ((σ.comp_unique hfi (h1 ▸ hfi')).trans
                  (σ.comp_unique hfj (h2 ▸ hfi')).symm) hij
              · rw [σ.comp_unique hfi (h1 ▸ hfi'),
                  σ.comp_unique hfj (h2 ▸ hfj')]
              · rw [σ.comp_unique hfi (h1 ▸ hfj'),
                  σ.comp_unique hfj (h2 ▸ hfi'), Sym2.eq_swap]
              · exact absurd ((σ.comp_unique hfi (h1 ▸ hfj')).trans
                  (σ.comp_unique hfj (h2 ▸ hfj')).symm) hij
    have hsingles_weight : ∑ a ∈ singles, a.card =
        ∑ i, ((U ∩ σ.comp i).card - min (U ∩ σ.comp i).card (deg L i)) := by
      rw [hsingles, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_image (fun x _ y _ h => by
          simpa using h)]
        simp only [Finset.card_singleton, Finset.sum_const, smul_eq_mul,
          mul_one]
        have hsub : (N i).image (f i) ⊆ U ∩ σ.comp i := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          exact hf_maps i j hj
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hf_card i]
      · intro i _ j _ hij
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha hb
        rw [Finset.mem_image] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, hxy⟩ := hb
        simp only [Finset.singleton_inj] at hxy
        subst hxy
        exact hij (σ.comp_unique
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hy).1).2)
    have hdeg_sum : ∑ i, deg L i = 2 * L.edgeFinset.card := by
      classical
      have : ∀ i, deg L i = L.degree i := by
        intro i
        unfold deg SimpleGraph.degree
        rw [SimpleGraph.neighborFinset_eq_filter]
      rw [Finset.sum_congr rfl (fun i _ => this i)]
      exact L.sum_degrees_eq_twice_card_edges
    unfold weight
    rw [Finset.sum_union hdisj_ps, hpairs_weight, hsingles_weight]
    have hmax : ∀ i, max (U ∩ σ.comp i).card (deg L i) =
        deg L i + ((U ∩ σ.comp i).card -
          min (U ∩ σ.comp i).card (deg L i)) := fun i => by omega
    rw [Finset.sum_congr rfl (fun i _ => hmax i), Finset.sum_add_distrib,
      hdeg_sum]


/-- 可行性（§4 末）：全部原子组成的集合是上横截。 -/
theorem upperTransversal_allAtoms :
    σ.UpperTransversal (@Finset.filter (Finset V) σ.Atom
      (Classical.decPred _) Finset.univ) := by
  classical
  refine ⟨fun a ha => (Finset.mem_filter.mp ha).2, fun R hR hRS => ?_⟩
  by_cases hmeet : ∃ x ∈ R, x ∉ σ.S
  · obtain ⟨x, hxR, hxS⟩ := hmeet
    exact ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inl ⟨x, hxS, rfl⟩⟩,
      Or.inl ⟨x, Finset.mem_inter.mpr ⟨by simp, hxR⟩⟩⟩
  · push_neg at hmeet
    have hRSsub : R ⊆ σ.S := fun x hx => hmeet x hx
    obtain ⟨s, hsS, hsR⟩ : ∃ s ∈ σ.S, s ∉ R := by
      by_contra hc
      push_neg at hc
      exact hRS (Finset.Subset.antisymm hRSsub hc)
    obtain ⟨y, z, hyS, hzS, hadjy, hadjz, hnr⟩ := σ.hS.2 s hsS
    obtain ⟨i, hi⟩ := σ.hcomp_cover y hyS
    obtain ⟨j, hj⟩ := σ.hcomp_cover z hzS
    have hij : i ≠ j := by
      rintro rfl
      exact hnr ((σ.hcomp_conn i y hi z hj).mono (fun w hw =>
        σ.not_mem_S_of_mem_comp hw))
    have hyR : y ∉ R := fun h => hyS (hRSsub h)
    have hzR : z ∉ R := fun h => hzS (hRSsub h)
    have hreach : Reach σ.G (↑R)ᶜ y z :=
      (Reach.of_adj (by simpa using hyR) (by simpa using hsR)
        hadjy.symm).trans
        (Reach.of_adj (by simpa using hsR) (by simpa using hzR) hadjz)
    refine ⟨{y, z}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inr ⟨y, z, i, j, hij, hi, hj, rfl⟩⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [Finset.card_pair]
      intro h
      exact hij (σ.comp_unique hi (h ▸ hj))
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hyR, fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Reach.refl (by simpa using hyR)
          · exact hreach⟩
      · exact ⟨hzR, fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hreach.symm
          · exact Reach.refl (by simpa using hzR)⟩

/-- 公式 (7)：`v_S^+(G)` 等于支撑/辅助图优化右端。 -/
theorem vPlus_eq_formula : σ.vPlus = σ.vPlusFormula := by
  classical
  apply le_antisymm
  · -- 上界方向：每个可行 (U,L) 给出上横截
    apply le_csInf
    · obtain ⟨U, L, hU, hL, -⟩ :=
        σ.exists_classU_merge_le_weight σ.upperTransversal_allAtoms
      refine ⟨∑ i, max (U ∩ σ.comp i).card (deg L i), ?_⟩
      show ∃ U' : Finset V, ∃ L' : SimpleGraph ι, σ.ClassU U' ∧
        σ.MergeDetecting U' L' ∧
        (∑ i, max (U' ∩ σ.comp i).card (deg L' i)) =
          ∑ i, max (U ∩ σ.comp i).card (deg L i)
      exact ⟨U, L, hU, hL, rfl⟩
    · rintro n ⟨U, L, hU, hL, rfl⟩
      obtain ⟨F, hF, hweight⟩ := σ.exists_upper_weight_eq hU hL
      exact Nat.sInf_le ⟨F, hF, hweight⟩
  · -- 下界方向：每个上横截给出可行 (U,L)
    apply le_csInf
    · exact ⟨weight _, _, σ.upperTransversal_allAtoms, rfl⟩
    · rintro n ⟨F, hF, rfl⟩
      obtain ⟨U, L, hU, hL, hle⟩ := σ.exists_classU_merge_le_weight hF
      exact le_trans (Nat.sInf_le ⟨U, L, hU, hL, rfl⟩) hle

theorem exists_upperTransversal_weight_eq_vPlus :
    ∃ F : Finset (Finset V), σ.UpperTransversal F ∧ weight F = σ.vPlus := by
  have hne : {n | ∃ F : Finset (Finset V), σ.UpperTransversal F ∧
      weight F = n}.Nonempty :=
    ⟨weight _, _, σ.upperTransversal_allAtoms, rfl⟩
  exact Nat.sInf_mem hne

/-- §5 边界：`G` 完全时 `S = ∅` 且两公式均为 0。 -/
theorem eq_zero_of_complete
    (hcomp : ∀ x y : V, x ≠ y → σ.G.Adj x y) :
    σ.S = ∅ ∧ σ.vMinus = 0 ∧ σ.vPlus = 0 := by
  have hcut_empty : ∀ R : Finset V, IsCutset σ.G R → R = ∅ := by
    intro R hR
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, z, hyR, hzR, -, -, hnr⟩ := hR.2 x hx
    apply hnr
    by_cases hyz : y = z
    · subst hyz
      exact Reach.refl (by simpa using hyR)
    · exact Reach.of_adj (by simpa using hyR) (by simpa using hzR)
        (hcomp y z hyz)
  have hS : σ.S = ∅ := hcut_empty σ.S σ.hS
  refine ⟨hS, ?_, ?_⟩
  · apply le_antisymm _ (Nat.zero_le _)
    apply Nat.sInf_le
    refine ⟨∅, ⟨by simp, fun R hR _ hRS => ?_⟩, by simp⟩
    exact absurd (hcut_empty R hR) (by rw [hS] at hRS; exact hRS)
  · apply le_antisymm _ (Nat.zero_le _)
    apply Nat.sInf_le
    refine ⟨∅, ⟨by simp, fun R hR hRS => ?_⟩, by simp [weight]⟩
    exact absurd (hcut_empty R hR) (by rw [hS] at hRS; exact hRS)

/-- 连通支配数（§5，`S = ∅` 时的共同值）。 -/
noncomputable def cdNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ U : Finset V, IsCDSWithin G Set.univ U ∧ U.card = n}

/-- §5 边界：`S = ∅`、`G` 连通非完全时，两公式均为连通支配数。 -/
theorem eq_cdNumber_of_S_empty (hS : σ.S = ∅)
    (hconn : Conn σ.G Set.univ)
    (hnoncomp : ∃ a b : V, a ≠ b ∧ ¬ σ.G.Adj a b) :
    σ.vMinus = cdNumber σ.G ∧ σ.vPlus = cdNumber σ.G := by
  classical
  -- 指标集为单点：分量覆盖全集且分量间无边、G 连通
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∉ σ.S := by
    by_contra hc
    push_neg at hc
    exact σ.hS.1 (Finset.eq_univ_of_forall hc)
  obtain ⟨i₀, hi₀⟩ := σ.hcomp_cover s₀ hs₀
  have hsub : ∀ i : ι, i = i₀ := by
    intro i
    obtain ⟨x, hx⟩ := σ.hcomp_ne i
    obtain ⟨y, hy⟩ := σ.hcomp_ne i₀
    have hr := hconn x (Set.mem_univ x) y (Set.mem_univ y)
    obtain ⟨hyi, -⟩ := σ.reach_comp_of_avoid_S hr hx (fun w _ hwS => by
      rw [hS] at hwS
      exact Finset.notMem_empty w hwS)
    exact (σ.comp_unique hy hyi).symm
  have hcomp_univ : σ.comp i₀ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hxS : x ∈ σ.S
    · rw [hS] at hxS
      exact absurd hxS (Finset.notMem_empty x)
    · obtain ⟨i, hi⟩ := σ.hcomp_cover x hxS
      rw [hsub i] at hi
      exact hi
  have hnotcomplete : ¬ σ.completeComp i₀ := by
    intro hc
    obtain ⟨a, b, hab, hna⟩ := hnoncomp
    exact hna (hc a (hcomp_univ ▸ Finset.mem_univ a) b
      (hcomp_univ ▸ Finset.mem_univ b) hab)
  -- 𝒰(S) 恰为连通支配集
  have hclass : ∀ U : Finset V, σ.ClassU U ↔ IsCDSWithin σ.G Set.univ U := by
    intro U
    constructor
    · intro hU
      have h := hU.1.2 i₀ hnotcomplete
      rw [hcomp_univ, Finset.inter_univ] at h
      obtain ⟨-, hne, hconnU, hdom⟩ := h
      exact ⟨Set.subset_univ _, hne, hconnU, fun v _ hv => hdom v
        (Finset.mem_univ v) hv⟩
    · intro hU
      apply σ.classU_iff_lowerTransversal.mpr
      refine ⟨by rw [hS]; simp, fun R hR _ hRS => ?_⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint R U := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hRcut : IsCutsetWithin σ.G Set.univ R :=
        isCutsetWithin_univ.mpr hR
      have : R = ∅ := eq_empty_of_cutsetWithin_disjoint_cds hU hRcut hdisj
      exact hRS (by rw [this, hS])
  have hvMinus : σ.vMinus = cdNumber σ.G := by
    rw [σ.vMinus_eq_formula]
    unfold vMinusFormula cdNumber
    congr 1
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U, (hclass U).mp hU, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U, (hclass U).mpr hU, rfl⟩
  refine ⟨hvMinus, ?_⟩
  rw [σ.vPlus_eq_formula, ← hvMinus, σ.vMinus_eq_formula]
  -- 右端优化中 L 度数为 0（指标单点），和式化为 |U|
  apply le_antisymm
  · apply le_csInf
    · obtain ⟨U, hU, -⟩ := σ.exists_lowerTransversal_card_eq_vMinus
      exact ⟨U.card, U, σ.classU_iff_lowerTransversal.mpr hU, rfl⟩
    · rintro n ⟨U, hU, rfl⟩
      -- 取 L 为空图：单指标下剖面必 nice，与 𝒰(S) 定义矛盾于不交
      have hmerge : σ.MergeDetecting U (⊥ : SimpleGraph ι) := by
        refine ⟨fun i _ j hadj => hadj, fun p hp hpRS hdisj => ?_⟩
        obtain ⟨x, hx⟩ := hU.2 p hp
          (fun i _ j _ _ => (hsub i).trans (hsub j).symm) hpRS
        exact absurd (Finset.mem_inter.mp hx).2
          (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1)
      have hsum : (∑ i, max (U ∩ σ.comp i).card
          (deg (⊥ : SimpleGraph ι) i)) = U.card := by
        rw [Finset.sum_eq_single i₀]
        · rw [hcomp_univ, Finset.inter_univ]
          have hdeg0 : deg (⊥ : SimpleGraph ι) i₀ = 0 := by
            unfold deg
            simp
          rw [hdeg0, max_zero]
        · intro i _ hi
          exact absurd (hsub i) hi
        · simp
      have hmem : ∃ U' : Finset V, ∃ L : SimpleGraph ι, σ.ClassU U' ∧
          σ.MergeDetecting U' L ∧
          (∑ i, max (U' ∩ σ.comp i).card (deg L i)) =
            ∑ i, max (U ∩ σ.comp i).card (deg (⊥ : SimpleGraph ι) i) :=
          ⟨U, ⊥, hU, hmerge, rfl⟩
      exact hsum ▸ Nat.sInf_le hmem
  · apply le_csInf
    · obtain ⟨U, L, hU, hL, -⟩ :=
        σ.exists_classU_merge_le_weight σ.upperTransversal_allAtoms
      refine ⟨∑ i, max (U ∩ σ.comp i).card (deg L i), ?_⟩
      show ∃ U' : Finset V, ∃ L' : SimpleGraph ι, σ.ClassU U' ∧
        σ.MergeDetecting U' L' ∧
        (∑ i, max (U' ∩ σ.comp i).card (deg L' i)) =
          ∑ i, max (U ∩ σ.comp i).card (deg L i)
      exact ⟨U, L, hU, hL, rfl⟩
    · rintro n ⟨U, L, hU, hL, rfl⟩
      have hsum : (∑ i, max (U ∩ σ.comp i).card (deg L i)) = U.card := by
        rw [Finset.sum_eq_single i₀]
        · rw [hcomp_univ, Finset.inter_univ]
          have hdeg0 : deg L i₀ = 0 := by
            unfold deg
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have hadj : L.Adj i₀ j := (Finset.mem_filter.mp hj).2
            rw [hsub j] at hadj
            exact L.irrefl hadj
          rw [hdeg0, max_zero]
        · intro i _ hi
          exact absurd (hsub i) hi
        · simp
      exact le_trans (Nat.sInf_le (show ∃ U' : Finset V, σ.ClassU U' ∧
          U'.card = U.card from ⟨U, hU, rfl⟩)) (le_of_eq hsum.symm)

end BevnSetup

end BinomialEdgeIdealVNumbers
