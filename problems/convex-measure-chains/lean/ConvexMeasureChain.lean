/-
整题完整形式化：`problems/convex-measure-chains/paper/ConvexMeasureChainCounterexample.md`
（MathOverflow 484175）全部结论。

覆盖范围：
- §1 反例：`X = {0,1}^((0,1)×ℕ)` 上的有限支撑代数 `Alg`、独立 Bernoulli
  乘积概率 `μ`（有限支撑集上的有限乘积和，支撑无关性逐坐标放大证明）、
  严格正、有限可加、精确可分（凸性）。
- §2 每条包含链可数：有限集 Δ-系统引理（Mathlib 无此引理，此处从零证明），
  故无链的 `μ` 像为 `[0,1]`。主打包定理 `counterexample`。
- §3 正版本（新补，仓库原文件未形式化）：抽象布尔代数上，可数序完备
  （每个可数族有上确界）+ 有限可加非负概率 `ν`（`ν ⊤ = 1`）+ 精确可分
  ⇒ 存在严格递增链 `A : [0,1] → α` 使 `ν (A t) = t`、值域恰为 `[0,1]`
  （`cmc_exists_chain_of_countable_complete`）。按原文路线：二进点递归取中点，
  `A t` 取 `t` 以下二进点的上确界，二进逼近夹逼测度；有限可加只用于单调性，
  不假设可数可加。原文以子集代数表述，此处抽象布尔代数更弱、结论同强。
-/
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Archimedean.Basic

open Set Classical
open scoped ENNReal

namespace ConvexMeasureChain

/-- Coordinates `I = (0,1) × ℕ`. -/
abbrev Coord := Set.Ioo (0 : ℝ) 1 × ℕ

/-- `X = {0,1}^I`. -/
abbrev X := Coord → Bool

/-- The bias of coordinate `i = (p, n)` is `p`. -/
def prob (i : Coord) : ℝ := i.1.1

lemma prob_pos (i : Coord) : 0 < prob i := i.1.2.1

lemma prob_lt_one (i : Coord) : prob i < 1 := i.1.2.2

/-- `A` is supported on the finite coordinate set `F`. -/
def SupportedOn (F : Finset Coord) (A : Set X) : Prop :=
  ∀ x y : X, (∀ i ∈ F, x i = y i) → (x ∈ A ↔ y ∈ A)

/-- `A` has finite support; these form the algebra `𝒜`. -/
abbrev Supported (A : Set X) : Prop := ∃ F : Finset Coord, SupportedOn F A

/-- The finite-support Boolean algebra. -/
def Alg : Set (Set X) := {A | Supported A}

lemma SupportedOn.mono {F G : Finset Coord} {A : Set X}
    (hFG : F ⊆ G) (h : SupportedOn F A) : SupportedOn G A :=
  fun x y hxy => h x y (fun i hi => hxy i (hFG hi))

lemma supported_empty : Supported (∅ : Set X) :=
  ⟨∅, fun x y _ => by simp⟩

lemma supported_univ : Supported (Set.univ : Set X) :=
  ⟨∅, fun x y _ => by simp⟩

lemma Supported.compl {A : Set X} (h : Supported A) : Supported Aᶜ := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun x y hxy => by simp [hF x y hxy]⟩

lemma Supported.union {A B : Set X} (hA : Supported A) (hB : Supported B) :
    Supported (A ∪ B) := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  refine ⟨F ∪ G, fun x y hxy => ?_⟩
  have h1 := hF.mono Finset.subset_union_left x y hxy
  have h2 := hG.mono Finset.subset_union_right x y hxy
  simp [h1, h2]

lemma Supported.inter {A B : Set X} (hA : Supported A) (hB : Supported B) :
    Supported (A ∩ B) := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  refine ⟨F ∪ G, fun x y hxy => ?_⟩
  have h1 := hF.mono Finset.subset_union_left x y hxy
  have h2 := hG.mono Finset.subset_union_right x y hxy
  simp [h1, h2]

/-- The coordinate cylinder `E_i = {x | x i = 1}`. -/
def E (i : Coord) : Set X := {x | x i = true}

lemma supported_E (i : Coord) : Supported (E i) := by
  refine ⟨{i}, fun x y hxy => ?_⟩
  have : x i = y i := hxy i (Finset.mem_singleton_self i)
  simp [E, this]

/-- Bernoulli weight of value `b` at coordinate `i`. -/
noncomputable def weight (i : Coord) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then prob i else 1 - prob i)

lemma weight_pos (i : Coord) (b : Bool) : 0 < weight i b := by
  unfold weight
  apply ENNReal.ofReal_pos.mpr
  split
  · exact prob_pos i
  · linarith [prob_lt_one i]

lemma weight_add (i : Coord) : weight i true + weight i false = 1 := by
  unfold weight
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_add (prob_pos i).le (by linarith [prob_lt_one i])]
  simp

/-- Extend a pattern on `F` by `false` outside `F`. -/
noncomputable def extend (F : Finset Coord) (z : F → Bool) : Coord → Bool :=
  fun i => if h : i ∈ F then z ⟨i, h⟩ else false

lemma extend_apply_mem {F : Finset Coord} (z : F → Bool) {i : Coord} (hi : i ∈ F) :
    extend F z i = z ⟨i, hi⟩ := dif_pos hi

/-- Patterns on `F` permitted by `A`. -/
def Permitted (F : Finset Coord) (A : Set X) (z : F → Bool) : Prop :=
  ∃ x ∈ A, ∀ i : F, x i.1 = z i

/-- The product-probability of `A` computed from the support `F`:
sum of weights of permitted patterns. -/
noncomputable def μOn (F : Finset Coord) (A : Set X) : ℝ≥0∞ :=
  ∑ z : F → Bool,
    if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0

/-- Patterns on `insert a F` are a value at `a` together with a pattern on `F`. -/
noncomputable def patternInsertEquiv {a : Coord} {F : Finset Coord} (ha : a ∉ F) :
    (↥(insert a F) → Bool) ≃ Bool × (F → Bool) where
  toFun z := (z ⟨a, Finset.mem_insert_self a F⟩,
    fun i => z ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p := fun i =>
    if h : i.1 = a then p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv z := by
    funext i
    by_cases h : i.1 = a
    · show (if h' : i.1 = a then z ⟨a, Finset.mem_insert_self a F⟩ else _) = z i
      rw [dif_pos h]
      congr 1
      exact Subtype.ext h.symm
    · show (if h' : i.1 = a then z ⟨a, Finset.mem_insert_self a F⟩
        else z ⟨i.1, Finset.mem_insert_of_mem
          ((Finset.mem_insert.mp i.2).resolve_left h)⟩) = z i
      rw [dif_neg h]
  right_inv p := by
    apply Prod.ext
    · show (if h : a = a then p.1 else _) = p.1
      rw [dif_pos rfl]
    · funext i
      have h : i.1 ≠ a := fun h => ha (h ▸ i.2)
      show (if h' : i.1 = a then p.1 else p.2 ⟨i.1, _⟩) = p.2 i
      rw [dif_neg h]

lemma sum_patterns_weight (F : Finset Coord) :
    ∑ z : F → Bool, ∏ i ∈ F, weight i (extend F z i) = 1 := by
  have h1 : ∀ z : F → Bool,
      (∏ i ∈ F, weight i (extend F z i)) = ∏ i : F, weight i.1 (z i) := by
    intro z
    rw [← Finset.prod_attach F (fun i => weight i (extend F z i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [extend_apply_mem]
  rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  exact weight_add i.1

lemma μOn_le_one (F : Finset Coord) (A : Set X) : μOn F A ≤ 1 := by
  unfold μOn
  rw [← sum_patterns_weight F]
  apply Finset.sum_le_sum
  intro z _
  split
  · exact le_rfl
  · exact bot_le

/-- Enlarging the support by one fresh coordinate does not change `μOn`. -/
lemma μOn_insert {a : Coord} {F : Finset Coord} (ha : a ∉ F) {A : Set X}
    (hA : SupportedOn F A) : μOn (insert a F) A = μOn F A := by
  classical
  unfold μOn
  rw [← Equiv.sum_comp (patternInsertEquiv ha).symm
    (fun z : ↥(insert a F) → Bool =>
      if Permitted (insert a F) A z
      then ∏ i ∈ insert a F, weight i (extend (insert a F) z i) else 0),
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro z _
  -- Inner sum over the value `b` at `a`.
  have hperm : ∀ b : Bool,
      Permitted (insert a F) A ((patternInsertEquiv ha).symm (b, z)) ↔
        Permitted F A z := by
    intro b
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨x, hx, fun i => ?_⟩
      have := hxz ⟨i.1, Finset.mem_insert_of_mem i.2⟩
      simpa [patternInsertEquiv, show i.1 ≠ a from fun h => ha (h ▸ i.2)] using this
    · rintro ⟨x, hx, hxz⟩
      -- Amalgamate: value `b` at `a`, pattern `z` on `F`, `x` elsewhere.
      set y : X := fun j => if j = a then b else x j with hy
      have hyA : y ∈ A := by
        apply (hA x y _).mp hx
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [hy, hia]
      refine ⟨y, hyA, fun i => ?_⟩
      by_cases hia : i.1 = a
      · simp [hy, hia, patternInsertEquiv]
      · have hiF : i.1 ∈ F := by
          rcases Finset.mem_insert.mp i.2 with h | h
          · exact absurd h hia
          · exact h
        have := hxz ⟨i.1, hiF⟩
        simp [hy, hia, patternInsertEquiv, this]
  have hweight : ∀ b : Bool,
      (∏ i ∈ insert a F,
          weight i (extend (insert a F) ((patternInsertEquiv ha).symm (b, z)) i)) =
        weight a b * ∏ i ∈ F, weight i (extend F z i) := by
    intro b
    rw [Finset.prod_insert ha]
    congr 1
    · congr 1
      rw [extend_apply_mem _ (Finset.mem_insert_self a F)]
      simp [patternInsertEquiv]
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      rw [extend_apply_mem _ (Finset.mem_insert_of_mem hi), extend_apply_mem _ hi]
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      simp [patternInsertEquiv, hia]
  by_cases hz : Permitted F A z
  · calc (∑ b : Bool, if Permitted (insert a F) A
            ((patternInsertEquiv ha).symm (b, z))
          then ∏ i ∈ insert a F,
            weight i (extend (insert a F) ((patternInsertEquiv ha).symm (b, z)) i)
          else 0)
        = ∑ b : Bool, weight a b * ∏ i ∈ F, weight i (extend F z i) :=
          Finset.sum_congr rfl fun b _ => by
            rw [if_pos ((hperm b).mpr hz), hweight b]
      _ = (∑ b : Bool, weight a b) * ∏ i ∈ F, weight i (extend F z i) := by
          rw [Finset.sum_mul]
      _ = ∏ i ∈ F, weight i (extend F z i) := by
          have hsum : (∑ b : Bool, weight a b) = 1 := by
            rw [Fintype.sum_bool]
            exact weight_add a
          rw [hsum, one_mul]
      _ = if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0 :=
          (if_pos hz).symm
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (fun h => hz ((hperm b).mp h))]

/-- `μOn` is independent of the chosen support. -/
lemma μOn_eq_of_subset {F G : Finset Coord} (hFG : F ⊆ G) {A : Set X}
    (hA : SupportedOn F A) : μOn G A = μOn F A := by
  have key : ∀ H : Finset Coord, Disjoint F H → μOn (F ∪ H) A = μOn F A := by
    intro H
    induction H using Finset.induction with
    | empty => intro _; simp
    | insert a H ha ih =>
      intro hdisj
      have haF : a ∉ F := fun h =>
        Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a H)
      have hdisj' : Disjoint F H :=
        hdisj.mono_right (Finset.subset_insert a H)
      have hunion : F ∪ insert a H = insert a (F ∪ H) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hunion,
        μOn_insert (by simp [haF, ha]) (hA.mono Finset.subset_union_left),
        ih hdisj']
  have hG : G = F ∪ (G \ F) := (Finset.union_sdiff_of_subset hFG).symm
  rw [hG]
  exact key (G \ F) Finset.disjoint_sdiff

/-- The product probability `μ`, defined on supported sets via any support
(and `0` elsewhere, which never occurs in the statements). -/
noncomputable def μ (A : Set X) : ℝ :=
  if h : Supported A then (μOn (Classical.choose h) A).toReal else 0

lemma μ_eq_μOn {F : Finset Coord} {A : Set X} (hA : SupportedOn F A) :
    μ A = (μOn F A).toReal := by
  show (if h : Supported A then (μOn (Classical.choose h) A).toReal else 0) =
    (μOn F A).toReal
  rw [dif_pos (⟨F, hA⟩ : Supported A)]
  congr 1
  have hchoose : SupportedOn (Classical.choose (⟨F, hA⟩ : Supported A)) A :=
    Classical.choose_spec (⟨F, hA⟩ : Supported A)
  calc μOn (Classical.choose (⟨F, hA⟩ : Supported A)) A
      = μOn (Classical.choose (⟨F, hA⟩ : Supported A) ∪ F) A :=
        (μOn_eq_of_subset Finset.subset_union_left hchoose).symm
    _ = μOn F A := μOn_eq_of_subset Finset.subset_union_right hA

lemma μ_empty : μ (∅ : Set X) = 0 := by
  rw [μ_eq_μOn (F := ∅) (fun x y _ => by simp)]
  simp [μOn, Permitted]

lemma μ_univ : μ (Set.univ : Set X) = 1 := by
  rw [μ_eq_μOn (F := ∅) (fun x y _ => by simp)]
  have hperm : ∀ z : (∅ : Finset Coord) → Bool, Permitted ∅ Set.univ z :=
    fun z => ⟨fun _ => false, Set.mem_univ _, fun i => (Finset.notMem_empty i.1 i.2).elim⟩
  simp [μOn, hperm]

lemma μ_nonneg (A : Set X) : 0 ≤ μ A := by
  unfold μ
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma μ_le_one {A : Set X} (hA : Supported A) : μ A ≤ 1 := by
  obtain ⟨F, hF⟩ := hA
  rw [μ_eq_μOn hF]
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (μOn_le_one F A)
  simpa using h

/-- Finite additivity of `μ` on the algebra. -/
lemma μ_union {A B : Set X} (hA : Supported A) (hB : Supported B)
    (hd : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨G, hG⟩ := hB
  set H := F ∪ G with hH
  have hAH : SupportedOn H A := hF.mono Finset.subset_union_left
  have hBH : SupportedOn H B := hG.mono Finset.subset_union_right
  have hABH : SupportedOn H (A ∪ B) := fun x y hxy => by
    have h1 := hAH x y hxy
    have h2 := hBH x y hxy
    simp [h1, h2]
  rw [μ_eq_μOn hABH, μ_eq_μOn hAH, μ_eq_μOn hBH,
    ← ENNReal.toReal_add
      (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one H A))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one H B))]
  congr 1
  unfold μOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hpermUnion : Permitted H (A ∪ B) z ↔ Permitted H A z ∨ Permitted H B z := by
    constructor
    · rintro ⟨x, hx, hxz⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨x, hx, hxz⟩
      · exact Or.inr ⟨x, hx, hxz⟩
    · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
      · exact ⟨x, Or.inl hx, hxz⟩
      · exact ⟨x, Or.inr hx, hxz⟩
  by_cases hAz : Permitted H A z <;> by_cases hBz : Permitted H B z
  · exfalso
    obtain ⟨x, hxA, hxz⟩ := hAz
    obtain ⟨y, hyB, hyz⟩ := hBz
    have hagree : ∀ i ∈ H, y i = x i := fun i hi => by
      rw [hyz ⟨i, hi⟩, hxz ⟨i, hi⟩]
    have hxB : x ∈ B := (hBH y x hagree).mp hyB
    exact Set.disjoint_left.mp hd hxA hxB
  · rw [if_pos (hpermUnion.mpr (Or.inl hAz)), if_pos hAz, if_neg hBz, add_zero]
  · rw [if_pos (hpermUnion.mpr (Or.inr hBz)), if_neg hAz, if_pos hBz, zero_add]
  · rw [if_neg (fun h => (hpermUnion.mp h).elim hAz hBz), if_neg hAz, if_neg hBz,
      add_zero]

/-- Strict positivity of `μ` on nonempty algebra members. -/
lemma μ_pos {A : Set X} (hA : Supported A) (hne : A.Nonempty) : 0 < μ A := by
  obtain ⟨F, hF⟩ := hA
  obtain ⟨x, hx⟩ := hne
  rw [μ_eq_μOn hF]
  apply ENNReal.toReal_pos _ (ne_top_of_le_ne_top ENNReal.one_ne_top (μOn_le_one F A))
  -- The pattern of `x` contributes a positive term.
  set z : F → Bool := fun i => x i.1 with hz
  have hperm : Permitted F A z := ⟨x, hx, fun i => rfl⟩
  have hterm : (0 : ℝ≥0∞) <
      if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0 := by
    rw [if_pos hperm]
    rw [pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr
      (fun i _ => ne_of_gt (weight_pos i (extend F z i)))
  have hle : (if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0) ≤
      μOn F A := by
    unfold μOn
    exact Finset.single_le_sum
      (f := fun z : F → Bool =>
        if Permitted F A z then ∏ i ∈ F, weight i (extend F z i) else 0)
      (fun z _ => by exact bot_le) (Finset.mem_univ z)
  exact ne_of_gt (lt_of_lt_of_le hterm hle)

/-- Exact divisibility: every `A ∈ 𝒜` has a subset in `𝒜` of measure `r μ A`,
for every `r ∈ [0,1]`. -/
theorem exists_subset_μ_eq {A : Set X} (hA : Supported A) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ B, Supported B ∧ B ⊆ A ∧ μ B = r * μ A := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · exact ⟨∅, supported_empty, Set.empty_subset A, by simp [μ_empty]⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · exact ⟨A, hA, Set.Subset.rfl, by simp⟩
  obtain ⟨F, hF⟩ := hA
  -- Fresh coordinate `i = (r, n)` outside `F`.
  obtain ⟨n, hn⟩ := (F.image Prod.snd).exists_notMem
  set i : Coord := (⟨r, hr0', hr1'⟩, n) with hi
  have hiF : i ∉ F := fun h => hn (Finset.mem_image.mpr ⟨i, h, rfl⟩)
  refine ⟨A ∩ E i, Supported.inter ⟨F, hF⟩ (supported_E i), Set.inter_subset_left, ?_⟩
  have hBsupp : SupportedOn (insert i F) (A ∩ E i) := by
    intro x y hxy
    have h1 := (hF.mono (Finset.subset_insert i F)) x y hxy
    have h2 : x i = y i := hxy i (Finset.mem_insert_self i F)
    simp [E, h1, h2]
  rw [μ_eq_μOn hBsupp, μ_eq_μOn hF]
  have hμOn : μOn (insert i F) (A ∩ E i) = ENNReal.ofReal r * μOn F A := by
    classical
    unfold μOn
    rw [← Equiv.sum_comp (patternInsertEquiv hiF).symm
      (fun z : ↥(insert i F) → Bool =>
        if Permitted (insert i F) (A ∩ E i) z
        then ∏ j ∈ insert i F, weight j (extend (insert i F) z j) else 0),
      Fintype.sum_prod_type_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hperm : ∀ b : Bool,
        Permitted (insert i F) (A ∩ E i) ((patternInsertEquiv hiF).symm (b, z)) ↔
          Permitted F A z ∧ b = true := by
      intro b
      constructor
      · rintro ⟨x, ⟨hxA, hxE⟩, hxz⟩
        constructor
        · refine ⟨x, hxA, fun j => ?_⟩
          have := hxz ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          simpa [patternInsertEquiv, show j.1 ≠ i from fun h => hiF (h ▸ j.2)] using this
        · have hxi : x i = b := by
            have := hxz ⟨i, Finset.mem_insert_self i F⟩
            simpa [patternInsertEquiv] using this
          rw [← hxi]
          exact hxE
      · rintro ⟨⟨x, hxA, hxz⟩, rfl⟩
        set y : X := fun j => if j = i then true else x j with hy
        have hyA : y ∈ A := by
          apply (hF x y _).mp hxA
          intro j hj
          have hji : j ≠ i := fun h => hiF (h ▸ hj)
          simp [hy, hji]
        refine ⟨y, ⟨hyA, by simp [E, hy]⟩, fun j => ?_⟩
        by_cases hji : j.1 = i
        · simp [hy, hji, patternInsertEquiv]
        · have hjF : j.1 ∈ F := by
            rcases Finset.mem_insert.mp j.2 with h | h
            · exact absurd h hji
            · exact h
          have := hxz ⟨j.1, hjF⟩
          simp [hy, hji, patternInsertEquiv, this]
    have hweight : ∀ b : Bool,
        (∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (b, z)) j)) =
          weight i b * ∏ j ∈ F, weight j (extend F z j) := by
      intro b
      rw [Finset.prod_insert hiF]
      congr 1
      · congr 1
        rw [extend_apply_mem _ (Finset.mem_insert_self i F)]
        simp [patternInsertEquiv]
      · apply Finset.prod_congr rfl
        intro j hj
        congr 1
        rw [extend_apply_mem _ (Finset.mem_insert_of_mem hj), extend_apply_mem _ hj]
        have hji : j ≠ i := fun h => hiF (h ▸ hj)
        simp [patternInsertEquiv, hji]
    by_cases hz : Permitted F A z
    · rw [if_pos hz, Fintype.sum_bool]
      have hfalse : (if Permitted (insert i F) (A ∩ E i)
            ((patternInsertEquiv hiF).symm (false, z))
          then ∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (false, z)) j)
          else 0) = 0 :=
        if_neg (fun h => Bool.false_ne_true ((hperm false).mp h).2)
      have htrue : (if Permitted (insert i F) (A ∩ E i)
            ((patternInsertEquiv hiF).symm (true, z))
          then ∏ j ∈ insert i F,
            weight j (extend (insert i F) ((patternInsertEquiv hiF).symm (true, z)) j)
          else 0) =
          ENNReal.ofReal r * ∏ j ∈ F, weight j (extend F z j) := by
        rw [if_pos ((hperm true).mpr ⟨hz, rfl⟩), hweight true]
        congr 1
      rw [hfalse, htrue, add_zero]
    · rw [if_neg hz, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => hz ((hperm b).mp h).1)]
  rw [hμOn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0]

/-! ## The Δ-system lemma -/

/-- Finite Δ-system lemma, uncountable form: an uncountable family of
`k`-element finsets has an uncountable Δ-subfamily. -/
lemma exists_uncountable_delta : ∀ (k : ℕ) (ℱ : Set (Finset Coord)),
    (∀ F ∈ ℱ, F.card = k) → ¬ ℱ.Countable →
    ∃ ℱ' ⊆ ℱ, ¬ ℱ'.Countable ∧
      ∃ R : Finset Coord, ∀ F ∈ ℱ', ∀ G ∈ ℱ', F ≠ G → F ∩ G = R := by
  intro k
  induction k with
  | zero =>
      intro ℱ hk hℱ
      refine ⟨ℱ, Set.Subset.rfl, hℱ, ∅, fun F hF G hG hne => ?_⟩
      exfalso
      apply hne
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (hk F hF)
      have hG0 : G = ∅ := Finset.card_eq_zero.mp (hk G hG)
      rw [hF0, hG0]
  | succ k ih =>
      intro ℱ hk hℱ
      by_cases hcase : ∃ a : Coord, ¬ {F ∈ ℱ | a ∈ F}.Countable
      · -- Some point lies in uncountably many members: strip it and induct.
        obtain ⟨a, ha⟩ := hcase
        set ℱ₁ : Set (Finset Coord) := (· \ {a}) '' {F ∈ ℱ | a ∈ F} with hℱ₁
        have hℱ₁card : ∀ F ∈ ℱ₁, F.card = k := by
          rintro F ⟨G, ⟨hGℱ, haG⟩, rfl⟩
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr haG),
            hk G hGℱ, Finset.card_singleton]
          omega
        have hℱ₁unc : ¬ ℱ₁.Countable := by
          intro hcount
          apply ha
          apply Set.countable_of_injective_of_countable_image _ hcount
          intro F hF G hG hFG
          -- `F \ {a} = G \ {a}` and `a ∈ F ∩ G` give `F = G`.
          ext i
          by_cases hi : i = a
          · subst hi
            simp [hF.2, hG.2]
          · have := congrArg (i ∈ ·) hFG
            simp only [Finset.mem_sdiff, Finset.mem_singleton, hi, not_false_eq_true,
              and_true] at this
            exact Iff.of_eq this
        obtain ⟨ℱ₁', hℱ₁'sub, hℱ₁'unc, R', hR'⟩ := ih ℱ₁ hℱ₁card hℱ₁unc
        refine ⟨{F ∈ ℱ | a ∈ F ∧ F \ {a} ∈ ℱ₁'}, ?_, ?_, insert a R', ?_⟩
        · intro F hF
          exact hF.1
        · intro hcount
          apply hℱ₁'unc
          have himage : (· \ {a}) '' {F ∈ ℱ | a ∈ F ∧ F \ {a} ∈ ℱ₁'} = ℱ₁' := by
            apply Set.Subset.antisymm
            · rintro F ⟨G, ⟨-, -, hG⟩, rfl⟩
              exact hG
            · intro F hF
              obtain ⟨G, ⟨hGℱ, haG⟩, hGF⟩ := hℱ₁'sub hF
              exact ⟨G, ⟨hGℱ, haG, by show (fun x => x \ {a}) G ∈ ℱ₁'; rw [hGF]; exact hF⟩, hGF⟩
          rw [← himage]
          exact hcount.image _
        · intro F hF G hG hne
          have hFG : F \ {a} ≠ G \ {a} := by
            intro h
            apply hne
            ext i
            by_cases hi : i = a
            · subst hi
              simp [hF.2.1, hG.2.1]
            · have := congrArg (i ∈ ·) h
              simp only [Finset.mem_sdiff, Finset.mem_singleton, hi,
                not_false_eq_true, and_true] at this
              exact Iff.of_eq this
          have hR := hR' _ hF.2.2 _ hG.2.2 hFG
          ext i
          by_cases hi : i = a
          · subst hi
            simp [hF.2.1, hG.2.1]
          · have hmem : i ∈ (F \ {a}) ∩ (G \ {a}) ↔ i ∈ R' := by rw [hR]
            simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
              hi, not_false_eq_true, and_true, Finset.mem_insert, hi,
              false_or] at hmem ⊢
            exact hmem
      · -- Every point lies in only countably many members: a maximal pairwise
        -- disjoint subfamily is uncountable (root `∅`).
        push_neg at hcase
        obtain ⟨ℋ, hℋmax⟩ := zorn_subset
          {ℋ : Set (Finset Coord) | ℋ ⊆ ℱ ∧ ℋ.PairwiseDisjoint id} (by
            intro c hc hchain
            refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
            · intro F hF
              obtain ⟨s, hs, hFs⟩ := Set.mem_sUnion.mp hF
              exact (hc hs).1 hFs
            · intro F hF G hG hne
              obtain ⟨s, hs, hFs⟩ := Set.mem_sUnion.mp hF
              obtain ⟨t, ht, hGt⟩ := Set.mem_sUnion.mp hG
              rcases hchain.total hs ht with hst | hts
              · exact (hc ht).2 (hst hFs) hGt hne
              · exact (hc hs).2 hFs (hts hGt) hne)
        obtain ⟨hℋsub, hℋdisj⟩ := hℋmax.prop
        refine ⟨ℋ, hℋsub, ?_, ∅, fun F hF G hG hne => ?_⟩
        · intro hℋcount
          apply hℱ
          -- Every member of `ℱ` meets some member of `ℋ` (maximality),
          -- so `ℱ` is covered by countably many countable fibers.
          have hcover : ℱ ⊆ ⋃ a ∈ ⋃ F ∈ ℋ, (F : Set Coord), {G ∈ ℱ | a ∈ G} := by
            intro G hG
            by_cases hGℋ : G ∈ ℋ
            · have hGne : G.Nonempty := by
                rw [← Finset.card_pos, hk G hG]
                omega
              obtain ⟨a, haG⟩ := hGne
              exact Set.mem_biUnion (Set.mem_biUnion hGℋ haG) ⟨hG, haG⟩
            · -- Otherwise `insert G ℋ` would still be pairwise disjoint.
              have hnot : ¬ (insert G ℋ).PairwiseDisjoint id := by
                intro hdisj
                have hmem : insert G ℋ ∈
                    {ℋ : Set (Finset Coord) | ℋ ⊆ ℱ ∧ ℋ.PairwiseDisjoint id} :=
                  ⟨Set.insert_subset hG hℋsub, hdisj⟩
                have hle : insert G ℋ ⊆ ℋ := hℋmax.2 hmem (Set.subset_insert G ℋ)
                exact hGℋ (hle (Set.mem_insert G ℋ))
              rw [Set.pairwiseDisjoint_insert_of_notMem hGℋ] at hnot
              -- `hnot` says some `F ∈ ℋ` is not disjoint from `G`.
              obtain ⟨F, hFℋ, hFdisj⟩ : ∃ F ∈ ℋ, ¬ Disjoint G F := by
                by_contra hcon
                push_neg at hcon
                exact hnot ⟨hℋdisj, hcon⟩
              obtain ⟨a, haG, haF⟩ : ∃ a, a ∈ G ∧ a ∈ F := by
                by_contra hcon
                push_neg at hcon
                exact hFdisj (Finset.disjoint_left.mpr hcon)
              exact Set.mem_biUnion (Set.mem_biUnion hFℋ haF) ⟨hG, haG⟩
          apply Set.Countable.mono hcover
          refine Set.Countable.biUnion ?_ (fun a _ => hcase a)
          exact hℋcount.biUnion fun F _ => Finset.countable_toSet F
        · have hdisj : Disjoint F G := hℋdisj hF hG hne
          exact Finset.disjoint_iff_inter_eq_empty.mp hdisj

/-! ## Every chain is countable -/

/-- Sets supported on a fixed finite `F` form a countable family:
each is determined by its truth table on `F`. -/
lemma countable_supportedOn (F : Finset Coord) :
    {A : Set X | SupportedOn F A}.Countable := by
  apply Set.countable_of_injective_of_countable_image
    (f := fun A => {z : F → Bool | Permitted F A z})
  · intro A hA B hB hAB
    ext x
    have key : ∀ (S : Set X), SupportedOn F S →
        (x ∈ S ↔ Permitted F S (fun i : F => x i.1)) := by
      intro S hS
      constructor
      · intro hx
        exact ⟨x, hx, fun i => rfl⟩
      · rintro ⟨y, hy, hyx⟩
        exact (hS y x (fun i hi => hyx ⟨i, hi⟩)).mp hy
    rw [key A hA, key B hB]
    have : Permitted F A (fun i : F => x i.1) ↔
        Permitted F B (fun i : F => x i.1) := by
      exact Iff.of_eq (congrArg
        (fun S : Set (F → Bool) => (fun i : F => x i.1) ∈ S) hAB)
    exact this
  · exact (Set.toFinite _).countable

/-- §2: every inclusion chain in the algebra is countable. -/
theorem chain_countable {C : Set (Set X)} (hC : C ⊆ Alg)
    (hchain : IsChain (· ⊆ ·) C) : C.Countable := by
  classical
  by_contra hCunc
  -- Choose a finite support for every member of `C`.
  have hchoice : ∀ A : Set X, ∃ F : Finset Coord, A ∈ C → SupportedOn F A := by
    intro A
    by_cases hA : A ∈ C
    · obtain ⟨F, hF⟩ := hC hA
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose supp hsupp using hchoice
  -- Some support size `k` occurs uncountably often.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ¬ {A ∈ C | (supp A).card = k}.Countable := by
    by_contra hcon
    push_neg at hcon
    apply hCunc
    apply Set.Countable.mono _ (Set.countable_iUnion hcon)
    intro A hA
    exact Set.mem_iUnion.mpr ⟨(supp A).card, hA, rfl⟩
  set C₁ : Set (Set X) := {A ∈ C | (supp A).card = k} with hC₁
  -- The supports occurring in `C₁` form an uncountable family
  -- (each fiber is countable, being supported on a fixed finset).
  have hsupp_unc : ¬ (supp '' C₁).Countable := by
    intro hcount
    apply hk
    apply Set.Countable.mono _ (hcount.biUnion
      (t := fun F _ => {A ∈ C₁ | supp A = F}) (fun F _ =>
      Set.Countable.mono (fun A hA => by
        have h1 : A ∈ C₁ := hA.1
        have h2 : supp A = F := hA.2
        show SupportedOn F A
        rw [← h2]
        exact hsupp A h1.1) (countable_supportedOn F)))
    intro A hA
    exact Set.mem_biUnion ⟨A, hA, rfl⟩ ⟨hA, rfl⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'unc, R, hR⟩ := exists_uncountable_delta k (supp '' C₁)
    (by rintro F ⟨A, hA, rfl⟩; exact hA.2) hsupp_unc
  set C₂ : Set (Set X) := {A ∈ C₁ | supp A ∈ ℱ'} with hC₂
  have hC₂unc : ¬ C₂.Countable := by
    intro hcount
    apply hℱ'unc
    have himage : supp '' C₂ = ℱ' := by
      apply Set.Subset.antisymm
      · rintro F ⟨A, hA, rfl⟩
        exact hA.2
      · intro F hF
        obtain ⟨A, hA, hAF⟩ := hℱ'sub hF
        exact ⟨A, ⟨hA, hAF ▸ hF⟩, hAF⟩
    rw [← himage]
    exact hcount.image supp
  -- The root `R` lies in every support from `C₂`; petals have common size `m`.
  have hRsub : ∀ A ∈ C₂, R ⊆ supp A := by
    intro A hA
    obtain ⟨G, hGℱ', hGne⟩ : ∃ G ∈ ℱ', G ≠ supp A := by
      by_contra hcon
      push_neg at hcon
      apply hℱ'unc
      apply Set.Countable.mono _ (Set.countable_singleton (supp A))
      intro G hG
      rw [hcon G hG]
      exact rfl
    rw [← hR _ hA.2 _ hGℱ' (Ne.symm hGne)]
    exact Finset.inter_subset_left
  set m : ℕ := k - R.card with hm
  have hpetal : ∀ A ∈ C₂, (supp A \ R).card = m := by
    intro A hA
    rw [Finset.card_sdiff_of_subset (hRsub A hA), hA.1.2]
  -- Enumerate each petal (choice depends only on the support).
  have henum : ∀ F : Finset Coord, ∃ e : Fin m → Coord,
      F ∈ ℱ' → Function.Injective e ∧ Set.range e = ↑(F \ R) := by
    intro F
    by_cases hF : F ∈ ℱ'
    · have hcard : (F \ R).card = m := by
        obtain ⟨A, hA, hAF⟩ := hℱ'sub hF
        rw [← hAF]
        exact hpetal A ⟨hA, hAF ▸ hF⟩
      obtain ⟨e⟩ : Nonempty (Fin m ≃ ↥(F \ R)) :=
        ⟨(Finset.equivFinOfCardEq hcard).symm⟩
      refine ⟨fun j => (e j).1, fun _ => ⟨?_, ?_⟩⟩
      · exact Subtype.val_injective.comp e.injective
      · ext i
        constructor
        · rintro ⟨j, rfl⟩
          exact (e j).2
        · intro hi
          obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
          exact ⟨j, congrArg Subtype.val hj⟩
    · exact ⟨fun _ => (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩, 0), fun h => absurd h hF⟩
  choose enum henuminj henumrange using henum
  -- Truth table of `A ∈ C₂` over root coordinates and enumerated petal.
  set table : Set X → Set ((R → Bool) × (Fin m → Bool)) := fun A =>
    {(u, v) | ∃ x ∈ A, (∀ i : R, x i.1 = u i) ∧ ∀ j, x (enum (supp A) j) = v j}
    with htable
  have hchar : ∀ A ∈ C₂, ∀ x : X,
      x ∈ A ↔ ((fun i : R => x i.1), (fun j => x (enum (supp A) j))) ∈ table A := by
    intro A hA x
    constructor
    · intro hx
      exact ⟨x, hx, fun i => rfl, fun j => rfl⟩
    · rintro ⟨y, hy, hu, hv⟩
      apply (hsupp A hA.1.1 y x _).mp hy
      intro i hi
      by_cases hiR : i ∈ R
      · exact hu ⟨i, hiR⟩
      · have hi' : i ∈ supp A \ R := Finset.mem_sdiff.mpr ⟨hi, hiR⟩
        have hi'' : i ∈ Set.range (enum (supp A)) := by
          rw [henumrange (supp A) hA.2]
          exact hi'
        obtain ⟨j, hj⟩ := hi''
        rw [← hj]
        exact hv j
  -- Two distinct members share a truth table (finite pigeonhole).
  obtain ⟨A, hA, B, hB, hAB, htableAB⟩ :=
    (Set.Infinite.exists_ne_map_eq_of_mapsTo
      (s := C₂) (t := Set.univ) (f := table)
      (fun hfin => hC₂unc hfin.countable)
      (fun A _ => Set.mem_univ _)
      (Set.toFinite _))
  -- Their supports differ (else the tables would force `A = B`),
  -- so the petals are disjoint.
  have hsuppne : supp A ≠ supp B := by
    intro h
    apply hAB
    ext x
    rw [hchar A hA x, hchar B hB x, htableAB, h]
  have hdisjpetal : ∀ i, i ∈ supp A \ R → i ∉ supp B \ R := by
    intro i hiA hiB
    have hiR : i ∈ R := by
      rw [← hR _ hA.2 _ hB.2 hsuppne]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hiA).1,
        (Finset.mem_sdiff.mp hiB).1⟩
    exact (Finset.mem_sdiff.mp hiA).2 hiR
  -- The involution swapping the two petals and fixing everything else.
  classical
  have hexA : ∀ i ∈ supp A \ R, ∃ j, enum (supp A) j = i := by
    intro i hi
    have : i ∈ Set.range (enum (supp A)) := by
      rw [henumrange (supp A) hA.2]
      exact hi
    exact this
  have hexB : ∀ i ∈ supp B \ R, ∃ j, enum (supp B) j = i := by
    intro i hi
    have : i ∈ Set.range (enum (supp B)) := by
      rw [henumrange (supp B) hB.2]
      exact hi
    exact this
  choose invA hinvA using hexA
  choose invB hinvB using hexB
  set τ : Coord → Coord := fun i =>
    if h : i ∈ supp A \ R then enum (supp B) (invA i h)
    else if h : i ∈ supp B \ R then enum (supp A) (invB i h)
    else i with hτ
  have hmemA : ∀ j, enum (supp A) j ∈ supp A \ R := by
    intro j
    have : enum (supp A) j ∈ Set.range (enum (supp A)) := ⟨j, rfl⟩
    rw [henumrange (supp A) hA.2] at this
    exact this
  have hmemB : ∀ j, enum (supp B) j ∈ supp B \ R := by
    intro j
    have : enum (supp B) j ∈ Set.range (enum (supp B)) := ⟨j, rfl⟩
    rw [henumrange (supp B) hB.2] at this
    exact this
  have hτA : ∀ j, τ (enum (supp A) j) = enum (supp B) j := by
    intro j
    simp only [hτ, dif_pos (hmemA j)]
    congr 1
    exact henuminj (supp A) hA.2 (hinvA _ (hmemA j))
  have hτB : ∀ j, τ (enum (supp B) j) = enum (supp A) j := by
    intro j
    have hnot : enum (supp B) j ∉ supp A \ R :=
      fun h => hdisjpetal _ h (hmemB j)
    simp only [hτ, dif_neg hnot, dif_pos (hmemB j)]
    congr 1
    exact henuminj (supp B) hB.2 (hinvB _ (hmemB j))
  have hτR : ∀ i ∈ R, τ i = i := by
    intro i hi
    have h1 : i ∉ supp A \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    have h2 : i ∉ supp B \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    simp only [hτ, dif_neg h1, dif_neg h2]
  -- Swapping coordinates by `τ` exchanges `A` and `B`.
  have hswapB : ∀ x : X, x ∈ B ↔ x ∘ τ ∈ A := by
    intro x
    rw [hchar B hB x, hchar A hA (x ∘ τ), htableAB]
    have hpair : ((fun i : R => x i.1), (fun j => x (enum (supp B) j))) =
        ((fun i : R => (x ∘ τ) i.1), (fun j => (x ∘ τ) (enum (supp A) j))) := by
      apply Prod.ext
      · funext i
        simp [Function.comp_apply, hτR i.1 i.2]
      · funext j
        simp [Function.comp_apply, hτA j]
    rw [hpair]
  have hswapA : ∀ x : X, x ∈ A ↔ x ∘ τ ∈ B := by
    intro x
    rw [hchar A hA x, hchar B hB (x ∘ τ), ← htableAB]
    have hpair : ((fun i : R => x i.1), (fun j => x (enum (supp A) j))) =
        ((fun i : R => (x ∘ τ) i.1), (fun j => (x ∘ τ) (enum (supp B) j))) := by
      apply Prod.ext
      · funext i
        simp [Function.comp_apply, hτR i.1 i.2]
      · funext j
        simp [Function.comp_apply, hτB j]
    rw [hpair]
  -- But `A, B` lie in a chain, so they must be equal: contradiction.
  rcases hchain.total hA.1.1 hB.1.1 with hABsub | hBAsub
  · apply hAB
    apply Set.Subset.antisymm hABsub
    intro y hy
    have h1 : y ∘ τ ∈ A := (hswapB y).mp hy
    have h2 : y ∘ τ ∈ B := hABsub h1
    exact (hswapA y).mpr h2
  · apply hAB
    apply Set.Subset.antisymm _ hBAsub
    intro y hy
    have h1 : y ∘ τ ∈ B := (hswapA y).mp hy
    have h2 : y ∘ τ ∈ A := hBAsub h1
    exact (hswapB y).mpr h2

/-- In particular, no chain in `𝒜` has `μ`-image `[0,1]`. -/
theorem chain_μ_image_ne_Icc {C : Set (Set X)} (hC : C ⊆ Alg)
    (hchain : IsChain (· ⊆ ·) C) : μ '' C ≠ Set.Icc 0 1 := by
  intro h
  have hcount : (μ '' C).Countable := (chain_countable hC hchain).image μ
  rw [h] at hcount
  rw [Cardinal.Real.Icc_countable_iff] at hcount
  norm_num at hcount

/-- The counterexample packaged: a Boolean algebra of subsets of `X`
(closed under complement and union, containing `∅` and `X`) with a strictly
positive, finitely additive probability `μ` satisfying exact divisibility,
yet every inclusion chain in the algebra is countable. -/
theorem counterexample :
    (∅ : Set X) ∈ Alg ∧ (Set.univ : Set X) ∈ Alg ∧
    (∀ A ∈ Alg, Aᶜ ∈ Alg) ∧ (∀ A ∈ Alg, ∀ B ∈ Alg, A ∪ B ∈ Alg) ∧
    μ ∅ = 0 ∧ μ Set.univ = 1 ∧
    (∀ A ∈ Alg, A.Nonempty → 0 < μ A) ∧
    (∀ A ∈ Alg, ∀ B ∈ Alg, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    (∀ A ∈ Alg, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∃ B ∈ Alg, B ⊆ A ∧ μ B = r * μ A) ∧
    (∀ C : Set (Set X), C ⊆ Alg → IsChain (· ⊆ ·) C → C.Countable) ∧
    (∀ C : Set (Set X), C ⊆ Alg → IsChain (· ⊆ ·) C → μ '' C ≠ Set.Icc 0 1) := by
  refine ⟨supported_empty, supported_univ, fun A hA => hA.compl,
    fun A hA B hB => hA.union hB, μ_empty, μ_univ,
    fun A hA => μ_pos hA, fun A hA B hB hd => μ_union hA hB hd,
    fun A hA r hr0 hr1 => ?_, fun C hC hc => chain_countable hC hc,
    fun C hC hc => chain_μ_image_ne_Icc hC hc⟩
  obtain ⟨B, hB, hBA, hμ⟩ := exists_subset_μ_eq hA hr0 hr1
  exact ⟨B, hB, hBA, hμ⟩

/-! ## §3 可数序完备给出正版本

抽象布尔代数版：`ν` 有限可加、非负、`ν ⊤ = 1`、精确可分（凸性），
且每个可数族有上确界，则存在严格递增链 `A : [0,1] → α` 使 `ν (A t) = t`。
按原文路线：先在二进有理点递归取中点，再对 `t` 取二进下集的上确界，
最后用二进逼近夹逼测度。 -/

section CmcPositive

variable {α : Type*} [BooleanAlgebra α] {ν : α → ℝ} {mid : α → α → α}

/-- 二进链：第 `n` 层第 `k` 个元，奇数位取相邻偶数位的中点。 -/
def cmc_dyadic (mid : α → α → α) : ℕ → ℕ → α
  | 0, k => if k = 0 then ⊥ else ⊤
  | n + 1, k => if Even k then cmc_dyadic mid n (k / 2)
      else mid (cmc_dyadic mid n (k / 2)) (cmc_dyadic mid n (k / 2 + 1))

variable (hmid : ∀ a b : α, a ≤ b →
  a ≤ mid a b ∧ mid a b ≤ b ∧ ν (mid a b) = (ν a + ν b) / 2)

include hmid in
/-- 二进链相邻单调。 -/
lemma cmc_dyadic_succ_le (n k : ℕ) (hk : k < 2 ^ n) :
    cmc_dyadic mid n k ≤ cmc_dyadic mid n (k + 1) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [cmc_dyadic]
  | succ n ih =>
    have hk2 : k / 2 < 2 ^ n := by
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      omega
    by_cases he : Even k
    · have h1 : cmc_dyadic mid (n + 1) k = cmc_dyadic mid n (k / 2) := by
        simp [cmc_dyadic, he]
      have h2 : cmc_dyadic mid (n + 1) (k + 1)
          = mid (cmc_dyadic mid n (k / 2)) (cmc_dyadic mid n (k / 2 + 1)) := by
        have ho : ¬ Even (k + 1) := by
          obtain ⟨j, hj⟩ := he
          rintro ⟨j', hj'⟩
          omega
        have hd : (k + 1) / 2 = k / 2 := by
          obtain ⟨j, hj⟩ := he
          omega
        simp [cmc_dyadic, ho, hd]
      rw [h1, h2]
      exact (hmid _ _ (ih (k / 2) hk2)).1
    · have h1 : cmc_dyadic mid (n + 1) k
          = mid (cmc_dyadic mid n (k / 2)) (cmc_dyadic mid n (k / 2 + 1)) := by
        simp [cmc_dyadic, he]
      have h2 : cmc_dyadic mid (n + 1) (k + 1) = cmc_dyadic mid n (k / 2 + 1) := by
        have he' : Even (k + 1) := (Nat.not_even_iff_odd.mp he).add_one
        have hd : (k + 1) / 2 = k / 2 + 1 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
          omega
        simp [cmc_dyadic, he', hd]
      rw [h1, h2]
      exact (hmid _ _ (ih (k / 2) hk2)).2.1

include hmid in
/-- 二进链层内单调。 -/
lemma cmc_dyadic_mono (n : ℕ) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ 2 ^ n) :
    cmc_dyadic mid n k ≤ cmc_dyadic mid n l := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hkl
  clear hkl
  revert hl
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hl
    have hl' : k + d ≤ 2 ^ n := by omega
    have := ih hl'
    refine le_trans this ?_
    have hlt : k + d < 2 ^ n := by omega
    have h := cmc_dyadic_succ_le hmid n (k + d) hlt
    rwa [show k + d + 1 = k + (d + 1) by ring] at h

include hmid in
/-- 二进链的测度恰为二进有理值。 -/
lemma cmc_dyadic_ν (hνbot : ν ⊥ = 0) (hνtop : ν ⊤ = 1) (n k : ℕ)
    (hk : k ≤ 2 ^ n) : ν (cmc_dyadic mid n k) = k / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp [cmc_dyadic, hνbot, hνtop]
  | succ n ih =>
    have hk2 : k / 2 ≤ 2 ^ n := by
      have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      omega
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    by_cases he : Even k
    · have h1 : cmc_dyadic mid (n + 1) k = cmc_dyadic mid n (k / 2) := by
        simp [cmc_dyadic, he]
      rw [h1, ih (k / 2) hk2, hpow]
      have hk' : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by
        have : k = 2 * (k / 2) := by
          obtain ⟨j, hj⟩ := he
          omega
        exact_mod_cast this
      rw [hk']; field_simp
    · have h1 : cmc_dyadic mid (n + 1) k
          = mid (cmc_dyadic mid n (k / 2)) (cmc_dyadic mid n (k / 2 + 1)) := by
        simp [cmc_dyadic, he]
      have hlt : k / 2 < 2 ^ n := by
        have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
        omega
      rw [h1, (hmid _ _ (cmc_dyadic_succ_le hmid n (k / 2) hlt)).2.2,
        ih (k / 2) hk2, ih (k / 2 + 1) hlt, hpow]
      have hk' : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
        have : k = 2 * (k / 2) + 1 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
          omega
        exact_mod_cast this
      push_cast
      rw [hk']; field_simp; ring

/-- 加密层数不改变二进点。 -/
lemma cmc_dyadic_compat (n m k : ℕ) :
    cmc_dyadic mid (n + m) (k * 2 ^ m) = cmc_dyadic mid n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Even (k * 2 ^ (m + 1)) := ⟨k * 2 ^ m, by rw [pow_succ]; ring⟩
    have hd : k * 2 ^ (m + 1) / 2 = k * 2 ^ m := by
      rw [pow_succ, show k * (2 ^ m * 2) = (k * 2 ^ m) * 2 by ring,
        Nat.mul_div_cancel _ (by norm_num)]
    rw [show n + (m + 1) = (n + m) + 1 by ring]
    simp [cmc_dyadic, he, hd, ih]

include hmid in
/-- 跨层单调：二进值不增则元不增。 -/
lemma cmc_dyadic_cross (n m k l : ℕ) (hk : k ≤ 2 ^ n) (hl : l ≤ 2 ^ m)
    (h : (k : ℝ) / 2 ^ n ≤ l / 2 ^ m) :
    cmc_dyadic mid n k ≤ cmc_dyadic mid m l := by
  have hkl : k * 2 ^ m ≤ l * 2 ^ n := by
    have h2 : (k : ℝ) * 2 ^ m ≤ l * 2 ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
      exact h
    exact_mod_cast h2
  rw [← cmc_dyadic_compat n m k, ← cmc_dyadic_compat m n l,
    show m + n = n + m from add_comm m n]
  refine cmc_dyadic_mono hmid _ hkl ?_
  calc l * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hl
    _ = 2 ^ (n + m) := by rw [← pow_add, add_comm]

/-- §3 主定理：可数序完备的布尔代数上，凸有限可加概率有满值域严格链。 -/
theorem cmc_exists_chain_of_countable_complete
    (hν0 : ∀ a, 0 ≤ ν a) (hν1 : ν ⊤ = 1)
    (hνadd : ∀ a b, Disjoint a b → ν (a ⊔ b) = ν a + ν b)
    (hνdiv : ∀ a, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ b ≤ a, ν b = r * ν a)
    (hSup : ∀ s : Set α, s.Countable → ∃ u, IsLUB s u) :
    ∃ A : Set.Icc (0 : ℝ) 1 → α, Monotone A ∧ (∀ t, ν (A t) = t.1) ∧
      (∀ t s, t < s → A t < A s) ∧
      Set.range (fun t => ν (A t)) = Set.Icc 0 1 := by
  have hνbot : ν ⊥ = 0 := by
    have h := hνadd ⊤ ⊥ disjoint_bot_right
    simp only [sup_bot_eq, hν1] at h
    linarith
  have hsup_eq : ∀ {a b : α}, a ≤ b → a ⊔ (b \ a) = b := by
    intro a b hab
    rw [sup_comm, sdiff_sup_self, sup_eq_left.mpr hab]
  have hνmono : ∀ {a b : α}, a ≤ b → ν a ≤ ν b := by
    intro a b hab
    have h := hνadd a (b \ a) disjoint_sdiff_self_right
    rw [hsup_eq hab] at h
    rw [h]; linarith [hν0 (b \ a)]
  -- 中点：凸性对差集取一半
  have hmid_ex : ∀ a b : α, ∃ c, a ≤ b → a ≤ c ∧ c ≤ b ∧ ν c = (ν a + ν b) / 2 := by
    intro a b
    by_cases hab : a ≤ b
    · obtain ⟨c, hcD, hcν⟩ := hνdiv (b \ a) (1 / 2) (by norm_num) (by norm_num)
      have hD : ν (b \ a) = ν b - ν a := by
        have h := hνadd a (b \ a) disjoint_sdiff_self_right
        rw [hsup_eq hab] at h
        linarith
      have hdis : Disjoint a c := disjoint_sdiff_self_right.mono_right hcD
      refine ⟨a ⊔ c, fun _ => ⟨le_sup_left, sup_le hab (le_trans hcD sdiff_le), ?_⟩⟩
      rw [hνadd a c hdis, hcν, hD]; ring
    · exact ⟨a, fun h => absurd h hab⟩
  choose mid hmid using hmid_ex
  -- A t 取 t 以下二进点的上确界
  set s : ℝ → Set α := fun t => {a | ∃ n k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) / 2 ^ n ≤ t ∧
    a = cmc_dyadic mid n k} with hs
  have hs_count : ∀ t, (s t).Countable := by
    intro t
    refine Set.Countable.mono ?_
      (Set.countable_range (fun p : ℕ × ℕ => cmc_dyadic mid p.1 p.2))
    rintro a ⟨n, k, -, -, rfl⟩
    exact ⟨(n, k), rfl⟩
  choose A hA using fun t => hSup (s t) (hs_count t)
  have hνA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ν (A t) = t := by
    intro t ht
    have hlower : ∀ n k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ≤ t → (k : ℝ) / 2 ^ n ≤ ν (A t) := by
      intro n k hk hkt
      have hle : cmc_dyadic mid n k ≤ A t := (hA t).1 ⟨n, k, hk, hkt, rfl⟩
      rw [← cmc_dyadic_ν hmid hνbot hν1 n k hk]
      exact hνmono hle
    have hupper : ∀ n k : ℕ, k ≤ 2 ^ n → t ≤ (k : ℝ) / 2 ^ n → ν (A t) ≤ (k : ℝ) / 2 ^ n := by
      intro n k hk hkt
      have hle : A t ≤ cmc_dyadic mid n k := by
        refine (hA t).2 ?_
        rintro a ⟨m, j, hj, hjt, rfl⟩
        exact cmc_dyadic_cross hmid m n j k hj hk (le_trans hjt hkt)
      rw [← cmc_dyadic_ν hmid hνbot hν1 n k hk]
      exact hνmono hle
    apply le_antisymm
    · by_contra hcon
      push_neg at hcon
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcon)
        (show (1 : ℝ) / 2 < 1 by norm_num)
      set k := ⌈t * 2 ^ n⌉₊ with hk_def
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      have hk_le : k ≤ 2 ^ n := by
        rw [hk_def, Nat.ceil_le]
        push_cast
        nlinarith [ht.2, hpow]
      have ht_le : t ≤ (k : ℝ) / 2 ^ n := by
        rw [le_div_iff₀ hpow]
        exact Nat.le_ceil _
      have hk_lt : (k : ℝ) / 2 ^ n < ν (A t) := by
        have h1 : (k : ℝ) < t * 2 ^ n + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg ht.1 hpow.le)
        rw [div_lt_iff₀ hpow]
        have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith [hn, h1, hpow, mul_lt_mul_of_pos_right hn hpow, h2]
      exact absurd (hupper n k hk_le ht_le) (not_le.mpr hk_lt)
    · by_contra hcon
      push_neg at hcon
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcon)
        (show (1 : ℝ) / 2 < 1 by norm_num)
      set k := ⌊t * 2 ^ n⌋₊ with hk_def
      have hpow : (0 : ℝ) < 2 ^ n := by positivity
      have hk_le : k ≤ 2 ^ n := by
        have h1 : (k : ℝ) ≤ t * 2 ^ n := Nat.floor_le (mul_nonneg ht.1 hpow.le)
        have h2 : t * 2 ^ n ≤ (2 ^ n : ℕ) := by
          push_cast
          nlinarith [ht.2, hpow]
        exact_mod_cast le_trans h1 h2
      have hk_le_t : (k : ℝ) / 2 ^ n ≤ t := by
        rw [div_le_iff₀ hpow]
        exact Nat.floor_le (mul_nonneg ht.1 hpow.le)
      have hν_lt : ν (A t) < (k : ℝ) / 2 ^ n := by
        have h1 : t * 2 ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [lt_div_iff₀ hpow]
        have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
          rw [← mul_pow]; norm_num
        nlinarith [hn, h1, hpow, mul_lt_mul_of_pos_right hn hpow, h2]
      exact absurd (hlower n k hk_le hk_le_t) (not_le.mpr hν_lt)
  have hmono : Monotone (fun t : Set.Icc (0 : ℝ) 1 => A t.1) := by
    intro t u htu
    refine (hA t.1).2 ?_
    rintro a ⟨n, k, hk, hkt, rfl⟩
    exact (hA u.1).1 ⟨n, k, hk, le_trans hkt htu, rfl⟩
  refine ⟨fun t => A t.1, hmono, fun t => hνA t.1 t.2, ?_, ?_⟩
  · intro t u htu
    refine lt_of_le_of_ne (hmono htu.le) ?_
    intro heq
    have h := congrArg ν heq
    rw [hνA t.1 t.2, hνA u.1 u.2] at h
    exact (ne_of_lt (show t.1 < u.1 from htu)) h
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      change ν (A t.1) ∈ Set.Icc 0 1
      rw [hνA t.1 t.2]
      exact t.2
    · intro hx
      exact ⟨⟨x, hx⟩, hνA x hx⟩

end CmcPositive


end ConvexMeasureChain
