import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Wild-matching Ramsey 整题形式化（一）：定义与基本界

原文 `TriangularCoreStability.md` 的全部结论分四个模块形式化：
本模块定义普通 Ramsey 数 `wm_r` 与 wild-matching Ramsey 数 `wm_rM`
（拷贝为子图、不要求导出；wild 边为最大匹配、可用作任意颜色），
证明存在性（广义团 Ramsey 界 `(k+1)^(∑(s i - 1))`，由此
`r(H;k) ≤ (k+1)^(k(|H|-1))`，足够推出原文 §5 所需的
`log r(H;k) = O(k log k)`；原文给出的指数 `k(k(h-2)+3)` 未逐字复现，
结论不变）、`r_M ≤ r`、嵌入单调性、二进制串下界 (6) 的一般非二部版、
三角形递推 (7)。
-/

namespace WmF

open Finset Function

variable {α V : Type*} {G H : SimpleGraph α} {k N : ℕ}

/-- 拷贝：单射且边映到颜色 `i` 的边（不要求导出）。 -/
def wm_copy (G : SimpleGraph α) (c : V → V → Fin k) (i : Fin k) (f : α → V) : Prop :=
  Injective f ∧ ∀ a b, G.Adj a b → c (f a) (f b) = i

/-- wild 拷贝：边或为 wild 边、或染颜色 `i`。 -/
def wm_wcopy (G : SimpleGraph α) (c : V → V → Fin k) (w : V → V → Prop)
    (i : Fin k) (f : α → V) : Prop :=
  Injective f ∧ ∀ a b, G.Adj a b → w (f a) (f b) ∨ c (f a) (f b) = i

/-- 匹配：对称、无环、每点至多一个伙伴。 -/
def wm_matching (w : V → V → Prop) : Prop :=
  (∀ x y, w x y → w y x) ∧ (∀ x, ¬ w x x) ∧
    ∀ x y z, w x y → w x z → y = z

/-- 最大匹配（在完全图中即至多一个未匹配点）。 -/
def wm_maxMatching (w : V → V → Prop) : Prop :=
  wm_matching w ∧ ∀ x y, (∀ z, ¬ w x z) → (∀ z, ¬ w y z) → x = y

/-- 非二部：任一二染色都有同侧边。 -/
def wm_nonbip (G : SimpleGraph α) : Prop :=
  ∀ χ : α → Bool, ∃ a b, G.Adj a b ∧ χ a = χ b

/-- matching-immune：删去任一匹配的边后仍连通，
以割的形式陈述（与连通性等价）。 -/
def wm_matchImmune (G : SimpleGraph α) : Prop :=
  ∀ M : α → α → Prop, wm_matching M → ∀ S : Set α,
    S.Nonempty → S ≠ Set.univ →
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ ¬ M a b

/-- Ramsey 性质：`N` 点完全图的任一 `k` 染色含单色 `G` 拷贝。 -/
def wm_ramseyProp (G : SimpleGraph α) (k N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ c : V → V → Fin k, (∀ x y, c x y = c y x) →
    ∃ i f, wm_copy G c i f

/-- wild Ramsey 性质：任一 `k` 染色配最大 wild 匹配含单色可用拷贝。 -/
def wm_wildProp (G : SimpleGraph α) (k N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ (c : V → V → Fin k) (w : V → V → Prop),
    (∀ x y, c x y = c y x) → wm_maxMatching w →
    ∃ i f, wm_wcopy G c w i f

/-- 普通 `k` 色 Ramsey 数 `r(G;k)`。 -/
noncomputable def wm_r (G : SimpleGraph α) (k : ℕ) : ℕ :=
  sInf {N | wm_ramseyProp G k N}

/-- wild-matching Ramsey 数 `r_M(G;k)`：使 wild 性质对一切更大顶点数
都成立的最小阈值（性质本身对顶点数单调，此即原文定义）。 -/
noncomputable def wm_rM (G : SimpleGraph α) (k : ℕ) : ℕ :=
  sInf {N | ∀ M, N ≤ M → wm_wildProp G k M}

/-- 广义团 Ramsey 性质：颜色 `i` 的团大小要求为 `s i`。 -/
def wm_cliqueProp (k : ℕ) (s : Fin k → ℕ) (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ c : V → V → Fin k, (∀ x y, c x y = c y x) →
    ∃ i, ∃ f : Fin (s i) → V, Injective f ∧
      ∀ a b, a ≠ b → c (f a) (f b) = i

/-- 团性质对顶点数单调：取子集限制染色。 -/
theorem wm_cliqueProp_mono {k : ℕ} {s : Fin k → ℕ} {N M : ℕ}
    (h : wm_cliqueProp k s N) (hNM : N ≤ M) : wm_cliqueProp k s M := by
  intro V _ _ hV c hc
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (n := N) (s := (univ : Finset V)) (by
    rw [card_univ, hV]; exact hNM)
  obtain ⟨i, f, hf, hfc⟩ := h T (by rw [Fintype.card_coe, hT])
    (fun x y => c x y) (fun x y => hc x y)
  exact ⟨i, fun a => (f a : V), Subtype.val_injective.comp hf,
    fun a b hab => hfc a b hab⟩

/-- 广义团 Ramsey 界：`N = (k+1)^(∑ i, (s i - 1))` 足够。
对指数归纳：取一点，按其出边颜色分邻居，某色类足够大后递归。 -/
theorem wm_cliqueProp_bound : ∀ (E k : ℕ) (s : Fin k → ℕ),
    1 ≤ k → ∑ i, (s i - 1) = E → wm_cliqueProp k s ((k + 1) ^ E) := by
  intro E
  induction E with
  | zero =>
    intro k s hk hs V _ _ hV c _
    -- 每种颜色至多要求 1 个点；取任一颜色与任一顶点。
    have hsi : ∀ i, s i ≤ 1 := by
      intro i
      have := single_le_sum (f := fun j => s j - 1) (fun j _ => Nat.zero_le _) (mem_univ i)
      rw [hs] at this
      omega
    have hVne : Nonempty V := by
      rw [← Fintype.card_pos_iff, hV]; simp
    obtain ⟨v⟩ := hVne
    exact ⟨⟨0, hk⟩, fun _ => v, fun a b _ => by
      have : (a : ℕ) < 1 := lt_of_lt_of_le a.isLt (hsi _)
      have : (b : ℕ) < 1 := lt_of_lt_of_le b.isLt (hsi _)
      exact Fin.ext (by omega), fun a b hab => by
      exfalso; apply hab
      have h1 : (a : ℕ) < 1 := lt_of_lt_of_le a.isLt (hsi _)
      have h2 : (b : ℕ) < 1 := lt_of_lt_of_le b.isLt (hsi _)
      exact Fin.ext (by omega)⟩
  | succ E ih =>
    intro k s hk hs
    by_cases hsmall : ∃ i, s i ≤ 1
    · obtain ⟨i, hi⟩ := hsmall
      intro V _ _ hV c _
      have hVne : Nonempty V := by
        rw [← Fintype.card_pos_iff, hV]; positivity
      obtain ⟨v⟩ := hVne
      have hsub : ∀ a b : Fin (s i), a = b := fun a b => Fin.ext (by
        have h1 : (a : ℕ) < 1 := lt_of_lt_of_le a.isLt hi
        have h2 : (b : ℕ) < 1 := lt_of_lt_of_le b.isLt hi
        omega)
      exact ⟨i, fun _ => v, fun a b _ => hsub a b,
        fun a b hab => absurd (hsub a b) hab⟩
    · push_neg at hsmall
      -- 所有 s i ≥ 2：分邻居论证。
      intro V _ _ hV c hc
      have hcard : Fintype.card V = (k + 1) ^ (E + 1) := hV
      have hVne : Nonempty V := by
        rw [← Fintype.card_pos_iff, hcard]; positivity
      obtain ⟨v⟩ := hVne
      classical
      -- 颜色类 A i = {u ≠ v | c v u = i}
      set A : Fin k → Finset V := fun i =>
        univ.filter (fun u => u ≠ v ∧ c v u = i) with hA
      have hsumA : ∑ i, (A i).card = (k + 1) ^ (E + 1) - 1 := by
        have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint A := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro u hu hu'
          simp only [hA, mem_filter, mem_univ, true_and] at hu hu'
          exact hij (hu.2.symm.trans hu'.2)
        have hunion : univ.biUnion A = univ \ {v} := by
          ext u
          simp only [mem_biUnion, mem_univ, true_and, hA, mem_filter,
            mem_sdiff, mem_singleton]
          constructor
          · rintro ⟨i, hne, -⟩; exact hne
          · intro hne; exact ⟨c v u, hne, rfl⟩
        rw [← card_biUnion hdisj, hunion, card_sdiff]
        simp [hcard]
      -- 某颜色类至少 (k+1)^E 个点
      obtain ⟨i, hi⟩ : ∃ i, (k + 1) ^ E ≤ (A i).card := by
        by_contra hcon
        push_neg at hcon
        have hle : ∑ i, (A i).card ≤ k * ((k + 1) ^ E - 1) := by
          calc ∑ i, (A i).card ≤ ∑ _i : Fin k, ((k + 1) ^ E - 1) :=
                sum_le_sum fun i _ => Nat.le_pred_of_lt (hcon i)
            _ = k * ((k + 1) ^ E - 1) := by simp
        rw [hsumA] at hle
        have hpow : 1 ≤ (k + 1) ^ E := Nat.one_le_pow _ _ (by omega)
        have hmul : k * ((k + 1) ^ E - 1) + k = k * (k + 1) ^ E := by
          rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
          exact Nat.le_mul_of_pos_right k hpow
        have hexp : (k + 1) ^ (E + 1) = k * (k + 1) ^ E + (k + 1) ^ E := by
          rw [pow_succ]; ring
        omega
      obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hi
      have hsum' : ∑ t, ((update s i (s i - 1)) t - 1) = E := by
        have hfun : (fun t => update s i (s i - 1) t - 1) =
            update (fun t => s t - 1) i (s i - 1 - 1) := by
          funext t
          by_cases ht : t = i <;> simp [update, ht]
        rw [hfun, sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
        have hi2 := hsmall i
        have hsplit := add_sum_erase univ (fun t => s t - 1) (mem_univ i)
        omega
      obtain ⟨j, f, hf, hfc⟩ := ih k (update s i (s i - 1)) hk hsum' T
        (by simp [hT]) (fun x y => c x y) (fun x y => hc x y)
      by_cases hji : j = i
      · subst hji
        -- 颜色 i 的 (s j - 1)-团加上 v 得 s j-团
        have hsi : s j = (s j - 1) + 1 := by have := hsmall j; omega
        set f' : Fin (s j - 1) → T :=
          fun a => f (Fin.cast (update_self j (s j - 1) s).symm a) with hf'def
        have hf' : Injective f' :=
          hf.comp (Fin.cast_injective (update_self j (s j - 1) s).symm)
        have hfc' : ∀ a b : Fin (s j - 1), a ≠ b → c (f' a : V) (f' b : V) = j :=
          fun a b hab => hfc _ _ (fun e => hab
            (Fin.cast_injective (update_self j (s j - 1) s).symm e))
        set g : Fin (s j) → V := fun a => if h : (a : ℕ) < s j - 1 then
          (f' ⟨a, h⟩ : V) else v with hg
        refine ⟨j, g, ?_, ?_⟩
        · intro a b hab
          by_cases ha : (a : ℕ) < s j - 1 <;> by_cases hb : (b : ℕ) < s j - 1
          · simp only [hg, ha, hb, dif_pos] at hab
            have := hf' (Subtype.ext hab)
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · simp only [hg, dif_pos ha, dif_neg hb] at hab
            have hmem : (f' ⟨a, ha⟩ : V) ∈ A j := hTA (f' ⟨a, ha⟩).2
            simp only [hA, mem_filter, mem_univ, true_and] at hmem
            exact absurd hab hmem.1
          · simp only [hg, dif_neg ha, dif_pos hb] at hab
            have hmem : (f' ⟨b, hb⟩ : V) ∈ A j := hTA (f' ⟨b, hb⟩).2
            simp only [hA, mem_filter, mem_univ, true_and] at hmem
            exact absurd hab.symm hmem.1
          · apply Fin.ext
            have ha' : (a : ℕ) = s j - 1 := by
              have := a.isLt; omega
            have hb' : (b : ℕ) = s j - 1 := by
              have := b.isLt; omega
            omega
        · intro a b hab
          by_cases ha : (a : ℕ) < s j - 1 <;> by_cases hb : (b : ℕ) < s j - 1
          · simp only [hg, ha, hb, dif_pos]
            have hne : (⟨a, ha⟩ : Fin (s j - 1)) ≠ ⟨b, hb⟩ := by
              intro e; apply hab; exact Fin.ext (by simpa using congrArg Fin.val e)
            have := hfc' ⟨a, ha⟩ ⟨b, hb⟩ hne
            simpa using this
          · simp only [hg, dif_pos ha, dif_neg hb]
            have hmem : (f' ⟨a, ha⟩ : V) ∈ A j := hTA (f' ⟨a, ha⟩).2
            simp only [hA, mem_filter, mem_univ, true_and] at hmem
            rw [hc]; exact hmem.2
          · simp only [hg, dif_neg ha, dif_pos hb]
            have hmem : (f' ⟨b, hb⟩ : V) ∈ A j := hTA (f' ⟨b, hb⟩).2
            simp only [hA, mem_filter, mem_univ, true_and] at hmem
            exact hmem.2
          · exfalso; apply hab; apply Fin.ext
            have ha' : (a : ℕ) = s j - 1 := by have := a.isLt; omega
            have hb' : (b : ℕ) = s j - 1 := by have := b.isLt; omega
            omega
      · have hupd : update s i (s i - 1) j = s j :=
          update_of_ne hji _ _
        refine ⟨j, fun a => (f (Fin.cast hupd.symm a) : V), ?_, fun a b hab => ?_⟩
        · exact (Subtype.val_injective.comp hf).comp
            (Fin.cast_injective hupd.symm)
        · exact hfc _ _ (fun e => hab (Fin.cast_injective hupd.symm e))


/-- Ramsey 性质对顶点数单调。 -/
theorem wm_ramseyProp_mono {N M : ℕ} (h : wm_ramseyProp G k N) (hNM : N ≤ M) :
    wm_ramseyProp G k M := by
  intro V _ _ hV c hc
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (n := N) (s := (univ : Finset V)) (by
    rw [card_univ, hV]; exact hNM)
  obtain ⟨i, f, hf, hfc⟩ := h T (by rw [Fintype.card_coe, hT])
    (fun x y => c x y) (fun x y => hc x y)
  exact ⟨i, fun a => (f a : V), Subtype.val_injective.comp hf,
    fun a b hab => hfc a b hab⟩

/-- wild Ramsey 性质对顶点数单调（限制匹配仍最大？子集上未匹配点
可能变多，故只对完全图子集取限制时需重新选最大匹配——此处不用此单调性，
下界一律由避色构造直接给出）。 -/
theorem wm_ramseyProp_of_fin {N : ℕ}
    (h : ∀ c : Fin N → Fin N → Fin k, (∀ x y, c x y = c y x) →
      ∃ i f, wm_copy G c i f) : wm_ramseyProp G k N := by
  intro V _ _ hV c hc
  set e : V ≃ Fin N := Fintype.equivFinOfCardEq hV with he
  obtain ⟨i, f, hf, hfc⟩ := h (fun x y => c (e.symm x) (e.symm y))
    (fun x y => hc _ _)
  exact ⟨i, fun a => e.symm (f a), e.symm.injective.comp hf,
    fun a b hab => hfc a b hab⟩

/-- 存在性：`k ≥ 1` 时 Ramsey 性质在 `(k+1)^(k(|α|-1))` 处成立。 -/
theorem wm_ramseyProp_exists [Fintype α] (hk : 1 ≤ k) :
    wm_ramseyProp G k ((k + 1) ^ (k * (Fintype.card α - 1))) := by
  have hsum : ∑ _i : Fin k, (Fintype.card α - 1) = k * (Fintype.card α - 1) := by
    simp [mul_comm]
  have hclique := wm_cliqueProp_bound (k * (Fintype.card α - 1)) k
    (fun _ => Fintype.card α) hk hsum
  intro V _ _ hV c hc
  obtain ⟨i, f, hf, hfc⟩ := hclique V hV c hc
  exact ⟨i, fun a => f (Fintype.equivFin α a),
    hf.comp (Fintype.equivFin α).injective, fun a b hab => by
      apply hfc
      intro e
      exact G.ne_of_adj hab ((Fintype.equivFin α).injective e)⟩

/-- `r(G;k) ≤ (k+1)^(k(|G|-1))`。 -/
theorem wm_r_le [Fintype α] (hk : 1 ≤ k) :
    wm_r G k ≤ (k + 1) ^ (k * (Fintype.card α - 1)) :=
  Nat.sInf_le (wm_ramseyProp_exists hk)

/-- Ramsey 性质在 `r(G;k)` 处成立（`k ≥ 1`）。 -/
theorem wm_ramseyProp_r [Fintype α] (hk : 1 ≤ k) :
    wm_ramseyProp G k (wm_r G k) := by
  have hmem : sInf {N | wm_ramseyProp G k N} ∈ {N | wm_ramseyProp G k N} :=
    Nat.sInf_mem ⟨_, wm_ramseyProp_exists hk⟩
  exact hmem

/-- 避色构造给出下界：`N` 点染色无单色拷贝则 `N < r(G;k)`。 -/
theorem wm_lt_r_of_avoid [Fintype α] (hk : 1 ≤ k) {V : Type} [Fintype V]
    [DecidableEq V] {c : V → V → Fin k} (hc : ∀ x y, c x y = c y x)
    (hno : ∀ i f, ¬ wm_copy G c i f) : Fintype.card V < wm_r G k := by
  by_contra hle
  push Not at hle
  obtain ⟨i, f, hf⟩ := wm_ramseyProp_mono (wm_ramseyProp_r hk) hle V rfl c hc
  exact hno i f hf

/-- wild 性质在一切 `M ≥ r(G;k)` 处成立：wild 边任意染一色，
单色拷贝即可用。 -/
theorem wm_wildProp_of_ge_r [Fintype α] (hk : 1 ≤ k) {M : ℕ}
    (hM : wm_r G k ≤ M) : wm_wildProp G k M := by
  intro V _ _ hV c w hc hw
  classical
  obtain ⟨i, f, hf, hfc⟩ := wm_ramseyProp_mono (wm_ramseyProp_r hk) hM V hV
    (fun x y => if w x y then ⟨0, hk⟩ else c x y) (by
      intro x y
      by_cases h : w x y
      · rw [if_pos h, if_pos (hw.1.1 x y h)]
      · rw [if_neg h, if_neg (fun h' => h (hw.1.1 y x h')), hc])
  exact ⟨i, f, hf, fun a b hab => by
    by_cases h : w (f a) (f b)
    · exact Or.inl h
    · exact Or.inr (by
        have := hfc a b hab
        simp only [h, if_false] at this
        exact this)⟩

/-- `r_M(G;k) ≤ r(G;k)`。 -/
theorem wm_rM_le_r [Fintype α] (hk : 1 ≤ k) : wm_rM G k ≤ wm_r G k := by
  have hmem : wm_r G k ∈ {N | ∀ M, N ≤ M → wm_wildProp G k M} :=
    fun M hM => wm_wildProp_of_ge_r hk hM
  unfold wm_rM
  exact Nat.sInf_le hmem

/-- wild 性质在一切 `M ≥ r_M(G;k)` 处成立。 -/
theorem wm_wildProp_ge_rM [Fintype α] (hk : 1 ≤ k) {M : ℕ}
    (hM : wm_rM G k ≤ M) : wm_wildProp G k M := by
  have hmem : wm_rM G k ∈ {N | ∀ M, N ≤ M → wm_wildProp G k M} := by
    have hne : ({N | ∀ M, N ≤ M → wm_wildProp G k M} : Set ℕ).Nonempty :=
      ⟨wm_r G k, fun M hM => wm_wildProp_of_ge_r hk hM⟩
    unfold wm_rM
    exact Nat.sInf_mem hne
  exact hmem M hM

/-- wild 避色构造给出下界：`N` 点染色配最大 wild 匹配无可用拷贝
则 `N < r_M(G;k)`。 -/
theorem wm_lt_rM_of_avoid [Fintype α] (hk : 1 ≤ k) {V : Type} [Fintype V]
    [DecidableEq V] {c : V → V → Fin k} {w : V → V → Prop}
    (hc : ∀ x y, c x y = c y x) (hw : wm_maxMatching w)
    (hno : ∀ i f, ¬ wm_wcopy G c w i f) : Fintype.card V < wm_rM G k := by
  by_contra hle
  push Not at hle
  obtain ⟨i, f, hf⟩ := wm_wildProp_ge_rM hk hle V rfl c w hc hw
  exact hno i f hf


/-- 嵌入单调性：`H` 可嵌入 `G`（保边单射）则 `r(H;k) ≤ r(G;k)`。 -/
theorem wm_r_le_of_embed {β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph β} (hk : 1 ≤ k) {φ : β → α} (hφ : Injective φ)
    (hadj : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b)) :
    wm_r H k ≤ wm_r G k := by
  apply Nat.sInf_le
  intro V _ _ hV c hc
  obtain ⟨i, f, hf, hfc⟩ := wm_ramseyProp_r hk V hV c hc
  exact ⟨i, f ∘ φ, hf.comp hφ, fun a b hab => hfc _ _ (hadj a b hab)⟩

/-- `r(G;k)` 对 `k` 单调（`G` 有边时）。 -/
theorem wm_r_mono_succ [Fintype α] (hk : 1 ≤ k)
    (hedge : ∃ a b, G.Adj a b) : wm_r G k ≤ wm_r G (k + 1) := by
  apply Nat.sInf_le
  intro V _ _ hV c hc
  obtain ⟨i, f, hf, hfc⟩ := wm_ramseyProp_r (G := G) (by omega) V hV
    (fun x y => Fin.castSucc (c x y)) (fun x y => by rw [hc])
  obtain ⟨a, b, hab⟩ := hedge
  refine ⟨c (f a) (f b), f, hf, fun x y hxy => ?_⟩
  have h1 := hfc x y hxy
  have h2 := hfc a b hab
  simp only [] at h1 h2
  rw [← h2] at h1
  exact Fin.castSucc_inj.mp h1

/-- 二进制串下界 (6) 的一般版：非二部图 `r(G;k) ≥ 2^k + 1`。
颜色取两串首个不同坐标，每色类二部。 -/
theorem wm_pow_lt_r [Fintype α] (hk : 1 ≤ k) (hnb : wm_nonbip G) :
    2 ^ k < wm_r G k := by
  classical
  have h := wm_lt_r_of_avoid (G := G) hk
    (V := Fin k → Bool)
    (c := fun x y => if h : x ≠ y then
      (univ.filter (fun i => x i ≠ y i)).min' (by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
      else ⟨0, hk⟩)
    (by
      intro x y
      by_cases h : x ≠ y
      · rw [dif_pos h, dif_pos (Ne.symm h)]
        congr 1
        congr 1
        ext i
        simp [ne_comm]
      · rw [dif_neg h, dif_neg (fun h' => h h'.symm)])
    (by
      rintro i f ⟨hf, hfc⟩
      obtain ⟨a, b, hab, hχ⟩ := hnb (fun a => f a i)
      have hne : f a ≠ f b := fun e => G.ne_of_adj hab (hf e)
      have hcol := hfc a b hab
      simp only [dif_pos hne] at hcol
      have hmem := Finset.min'_mem (univ.filter (fun j => f a j ≠ f b j))
        (by obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
            exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      rw [hcol] at hmem
      simp only [mem_filter, mem_univ, true_and] at hmem
      exact hmem hχ)
  simpa using h

/-- 三角形非二部。 -/
theorem wm_nonbip_tri : wm_nonbip (SimpleGraph.completeGraph (Fin 3)) := by
  intro χ
  by_cases h01 : χ 0 = χ 1
  · exact ⟨0, 1, by decide, h01⟩
  by_cases h02 : χ 0 = χ 2
  · exact ⟨0, 2, by decide, h02⟩
  refine ⟨1, 2, by decide, ?_⟩
  cases h1 : χ 1 <;> cases h2 : χ 2 <;> simp_all

/-- 三点构成单色三角形拷贝的判据。 -/
theorem wm_copy_tri {V : Type*} {c : V → V → Fin k} {i : Fin k} {x y z : V}
    (hc : ∀ u v, c u v = c v u)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (e1 : c x y = i) (e2 : c y z = i) (e3 : c z x = i) :
    wm_copy (SimpleGraph.completeGraph (Fin 3)) c i ![x, y, z] := by
  constructor
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [hc, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- 跳过颜色 `i` 的单射 `Fin k' → Fin (k'+1)` 及其左逆性质。 -/
def wm_skip {k' : ℕ} (i : Fin (k' + 1)) (j : Fin k') : Fin (k' + 1) :=
  if (j : ℕ) < (i : ℕ) then ⟨j, by omega⟩ else ⟨j + 1, by omega⟩

/-- 跳过颜色的逆：`c ≠ i` 时把 `c` 压回 `Fin k'`。 -/
def wm_pred {k' : ℕ} (hk : 1 ≤ k') (i c : Fin (k' + 1)) : Fin k' :=
  if h : (c : ℕ) < (i : ℕ) then ⟨c, by have := i.isLt; omega⟩ else ⟨c - 1, by
    have hc := c.isLt
    omega⟩

theorem wm_skip_pred {k' : ℕ} (hk : 1 ≤ k') {i c : Fin (k' + 1)} (h : c ≠ i) :
    wm_skip i (wm_pred hk i c) = c := by
  apply Fin.ext
  by_cases hc : (c : ℕ) < (i : ℕ)
  · simp [wm_skip, wm_pred, hc]
  · have hi : (i : ℕ) < (c : ℕ) := by
      have hne : (c : ℕ) ≠ (i : ℕ) := fun e => h (Fin.ext e)
      omega
    simp [wm_skip, wm_pred, hc, show ¬ (c : ℕ) - 1 < (i : ℕ) by omega]
    omega

theorem wm_skip_ne {k' : ℕ} (i : Fin (k' + 1)) (j : Fin k') :
    wm_skip i j ≠ i := by
  intro e
  have := congrArg Fin.val e
  unfold wm_skip at this
  by_cases hj : (j : ℕ) < (i : ℕ) <;> simp [hj] at this <;> omega

/-- 三角形递推 (7)：`R_k ≤ k(R_{k-1} - 1) + 2`（`k ≥ 2`）。 -/
theorem wm_tri_recurrence {k' : ℕ} (hk : 1 ≤ k') :
    wm_r (SimpleGraph.completeGraph (Fin 3)) (k' + 1) ≤
      (k' + 1) * (wm_r (SimpleGraph.completeGraph (Fin 3)) k' - 1) + 2 := by
  classical
  set R := wm_r (SimpleGraph.completeGraph (Fin 3)) k' with hR
  apply Nat.sInf_le
  intro V _ _ hV c hc
  have hRge : 2 ^ k' < R := wm_pow_lt_r hk wm_nonbip_tri
  have hVne : Nonempty V := by
    rw [← Fintype.card_pos_iff, hV]
    positivity
  obtain ⟨v⟩ := hVne
  set A : Fin (k' + 1) → Finset V := fun i =>
    univ.filter (fun u => u ≠ v ∧ c v u = i) with hA
  have hsumA : ∑ i, (A i).card = (k' + 1) * (R - 1) + 1 := by
    have hdisj : ((univ : Finset (Fin (k' + 1))) : Set (Fin (k' + 1))).PairwiseDisjoint A := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu hu'
      simp only [hA, mem_filter, mem_univ, true_and] at hu hu'
      exact hij (hu.2.symm.trans hu'.2)
    have hunion : univ.biUnion A = univ \ {v} := by
      ext u
      simp only [mem_biUnion, mem_univ, true_and, hA, mem_filter,
        mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨i, hne, -⟩; exact hne
      · intro hne; exact ⟨c v u, hne, rfl⟩
    rw [← card_biUnion hdisj, hunion, card_sdiff]
    simp [hV]
  obtain ⟨i, hi⟩ : ∃ i, R ≤ (A i).card := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ i, (A i).card ≤ (k' + 1) * (R - 1) := by
      calc ∑ i, (A i).card ≤ ∑ _i : Fin (k' + 1), (R - 1) :=
            sum_le_sum fun i _ => Nat.le_pred_of_lt (hcon i)
        _ = (k' + 1) * (R - 1) := by simp
    omega
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hi
  by_cases htri : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ c x y = i
  · obtain ⟨x, hxT, y, hyT, hxy, hcxy⟩ := htri
    have hxA := hTA hxT
    have hyA := hTA hyT
    simp only [hA, mem_filter, mem_univ, true_and] at hxA hyA
    exact ⟨i, ![v, x, y], wm_copy_tri hc hxA.1.symm hxy hyA.1
      hxA.2 hcxy (by rw [hc]; exact hyA.2)⟩
  · push Not at htri
    obtain ⟨j, f, hf, hfc⟩ := wm_ramseyProp_r (G :=
      SimpleGraph.completeGraph (Fin 3)) hk T (by rw [Fintype.card_coe, hT])
      (fun x y => wm_pred hk i (c x y)) (fun x y => by rw [hc])
    refine ⟨wm_skip i j, fun a => (f a : V),
      Subtype.val_injective.comp hf, fun a b hab => ?_⟩
    have hne : (f a : V) ≠ (f b : V) :=
      fun e => hab (hf (Subtype.ext e))
    have hcne : c (f a : V) (f b : V) ≠ i :=
      fun e => htri _ (f a).2 _ (f b).2 hne e
    have hcol := hfc a b hab
    simp only [] at hcol
    rw [← hcol, wm_skip_pred hk hcne]

end WmF
