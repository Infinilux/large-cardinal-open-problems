import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Hajnal 乘积定理三色情形（Theorem B 核心 χ = 3）

形式化范围：原文 `HajnalProductsWithoutChoice.md` §6（Theorem B：`AC₂ ⟹ P₃`）
的组合核心。`χ(G) = 3` 编码为「可 3-染色且不可 2-染色」；乘积为范畴
（直积/张量）乘积。结论：乘积可 3-染色且不可 2-染色。推论给出原文
`H` 不可有限染色的 `P₃` 形式（证明实际只用 `H` 不可 2-染色，取最弱强度）。

证明完全按原文路线：无奇闭游走时，偶长游走类与奇长游走类给出每个连通
分支的典范无序二分边对，`AC₂` 选一边染 0、另一边染 1；逆否得不可
2-染色图含奇闭游走；两图奇闭游走长 `p`、`q` 分别重复 `q`、`p` 次后
同步行走，得乘积中长 `pq` 的奇闭游走，故乘积不可 2-染色；投影给出
3-染色。

`AC₂` 以显式假设 `hp_ac2` 进入（对顶点集的子集二元集选元），对应原文
在 ZF 中只用对的选择；Lean 中该假设可由经典选择推出，但保留假设以标明
强度。未做：Theorem A 的基本 Fraenkel 置换模型（§2–§5）。单元内另有
`lean-yesmetazfc/` 版在 ZF 对象语言内形式化同一结论，本文件为 Mathlib 版。
-/

variable {V W : Type*}

/-- 范畴乘积：`(x, y)` 与 `(x', y')` 相邻当且仅当两坐标分别相邻。 -/
def hp_prod (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _p h := G.ne_of_adj h.1 rfl

/-- 乘积邻接的展开。 -/
theorem hp_prod_adj {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W} :
    (hp_prod G H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 :=
  Iff.rfl

/-- 对的选择在顶点集子集上的实例：每个二元集可选出一元。 -/
def hp_ac2 (V : Type*) : Prop :=
  ∃ f : Set (Set V) → Set V, ∀ s : Set (Set V), s.ncard = 2 → f s ∈ s

/-- 偶长游走类：自 `v` 出发偶长游走可达的顶点集。 -/
def hp_even (G : SimpleGraph V) (v : V) : Set V :=
  {u | ∃ w : G.Walk v u, Even w.length}

/-- 奇长游走类：自 `v` 出发奇长游走可达的顶点集。 -/
def hp_odd (G : SimpleGraph V) (v : V) : Set V :=
  {u | ∃ w : G.Walk v u, Odd w.length}

/-- 无奇闭游走时，同一对端点间所有游走同奇偶：拼接一与另一逆即闭游走。 -/
theorem hp_walk_parity {G : SimpleGraph V}
    (h : ∀ v (w : G.Walk v v), ¬ Odd w.length)
    {u v : V} (p q : G.Walk u v) : p.length % 2 = q.length % 2 := by
  have h1 := h u (p.append q.reverse)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h1
  omega

/-- 偶类与奇类不交。 -/
theorem hp_not_mem_both {G : SimpleGraph V}
    (h : ∀ v (w : G.Walk v v), ¬ Odd w.length) {v u : V} :
    ¬ (u ∈ hp_even G v ∧ u ∈ hp_odd G v) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have hpar := hp_walk_parity h p q
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

/-- 相邻两点的偶类互为对方的奇类：游走前端添一条边翻转奇偶。 -/
theorem hp_even_eq_odd {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    hp_even G u = hp_odd G v := by
  ext x
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨SimpleGraph.Walk.cons hadj.symm w, by
      rw [SimpleGraph.Walk.length_cons]; exact hw.add_one⟩
  · rintro ⟨w, hw⟩
    exact ⟨SimpleGraph.Walk.cons hadj w, by
      rw [SimpleGraph.Walk.length_cons]; exact hw.add_one⟩

/-- 相邻两点给出同一无序二分边对。 -/
theorem hp_pair_eq {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ({hp_even G u, hp_odd G u} : Set (Set V)) = {hp_even G v, hp_odd G v} := by
  rw [hp_even_eq_odd hadj, hp_even_eq_odd hadj.symm, Set.pair_comm]

/-- 原文 §6 第一段：`AC₂` 下无奇闭游走的图可 2-染色。
偶/奇类为典范二分边，`AC₂` 在每对中选一边染 0。 -/
theorem hp_two_colorable {G : SimpleGraph V} (hac : hp_ac2 V)
    (h : ∀ v (w : G.Walk v v), ¬ Odd w.length) : G.Colorable 2 := by
  obtain ⟨f, hf⟩ := hac
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if v ∈ f {hp_even G v, hp_odd G v} then 0 else 1) ?_⟩
  intro u v hadj
  -- 选出的边 `s` 是 `u` 的偶类或奇类；`u`、`v` 分居两类。
  have hu_e : u ∈ hp_even G u :=
    ⟨SimpleGraph.Walk.nil, ⟨0, by simp [SimpleGraph.Walk.length_nil]⟩⟩
  have hu_o : u ∉ hp_odd G u := fun hm => hp_not_mem_both h ⟨hu_e, hm⟩
  have hv_o : v ∈ hp_odd G u :=
    ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
      ⟨0, by simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]⟩⟩
  have hv_e : v ∉ hp_even G u := fun hm => hp_not_mem_both h ⟨hm, hv_o⟩
  have hne : hp_even G u ≠ hp_odd G u := fun he => hu_o (he ▸ hu_e)
  have hs := hf {hp_even G u, hp_odd G u} (Set.ncard_pair hne)
  rw [← hp_pair_eq hadj]
  rcases hs with hs | hs
  · simp [hs, hu_e, hv_e]
  · rw [Set.mem_singleton_iff] at hs
    simp [hs, hu_o, hv_o]

/-- 逆否：不可 2-染色的图含奇闭游走。 -/
theorem hp_odd_closed {G : SimpleGraph V} (hac : hp_ac2 V)
    (h : ¬ G.Colorable 2) : ∃ v, ∃ w : G.Walk v v, Odd w.length := by
  by_contra hc
  exact h (hp_two_colorable hac (fun v w hw => hc ⟨v, w, hw⟩))

/-- 2-染色沿游走按奇偶交替。 -/
theorem hp_color_parity {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (w : G.Walk u v) :
    (Even w.length → c u = c v) ∧ (Odd w.length → c u ≠ c v) := by
  induction w with
  | nil =>
    refine ⟨fun _ => rfl, fun hodd => ?_⟩
    rw [SimpleGraph.Walk.length_nil] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  | cons hadj w ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hne := c.valid hadj
    constructor
    · intro he
      obtain ⟨k, hk⟩ := he
      have ho : Odd w.length := ⟨k - 1, by omega⟩
      have h2 := ih.2 ho
      have key : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a = d := by decide
      exact key _ _ _ hne h2
    · intro ho
      obtain ⟨k, hk⟩ := ho
      have he : Even w.length := ⟨k, by omega⟩
      have h2 := ih.1 he
      rwa [h2] at hne

/-- 含奇闭游走的图不可 2-染色。 -/
theorem hp_not_two {G : SimpleGraph V}
    (h : ∃ v, ∃ w : G.Walk v v, Odd w.length) : ¬ G.Colorable 2 := by
  rintro ⟨c⟩
  obtain ⟨v, w, hw⟩ := h
  exact (hp_color_parity c w).2 hw rfl

/-- 等长游走同步行走给出乘积游走。 -/
theorem hp_walk_prod {G : SimpleGraph V} {H : SimpleGraph W}
    {u u' : V} (p : G.Walk u u') :
    ∀ {v v' : W} (q : H.Walk v v'), p.length = q.length →
      ∃ w : (hp_prod G H).Walk (u, v) (u', v'), w.length = p.length := by
  induction p with
  | nil =>
    intro v v' q hlen
    cases q with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons hadj q =>
      simp [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at hlen
  | cons hadj p ih =>
    intro v v' q hlen
    cases q with
    | nil =>
      simp [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at hlen
    | cons hadj' q =>
      obtain ⟨w, hw⟩ := ih q (by
        simpa [SimpleGraph.Walk.length_cons] using hlen)
      exact ⟨SimpleGraph.Walk.cons (hp_prod_adj.mpr ⟨hadj, hadj'⟩) w, by
        simp [SimpleGraph.Walk.length_cons, hw]⟩

/-- 闭游走重复 `n` 次。 -/
theorem hp_walk_rep {G : SimpleGraph V} {v : V} (w : G.Walk v v) (n : ℕ) :
    ∃ w' : G.Walk v v, w'.length = n * w.length := by
  induction n with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ n ih =>
    obtain ⟨w', hw'⟩ := ih
    exact ⟨w'.append w, by
      rw [SimpleGraph.Walk.length_append, hw', add_mul, one_mul]⟩

/-- Theorem B 核心：`AC₂` 下 `χ(G) = 3`、`H` 不可 2-染色
⟹ `χ(G × H) = 3`（可 3-染色且不可 2-染色）。 -/
theorem hp_chi_three {G : SimpleGraph V} {H : SimpleGraph W}
    (hacV : hp_ac2 V) (hacW : hp_ac2 W)
    (hG3 : G.Colorable 3) (hG2 : ¬ G.Colorable 2) (hH2 : ¬ H.Colorable 2) :
    (hp_prod G H).Colorable 3 ∧ ¬ (hp_prod G H).Colorable 2 := by
  obtain ⟨c⟩ := hG3
  refine ⟨⟨SimpleGraph.Coloring.mk (fun p => c p.1) (fun h => c.valid (hp_prod_adj.mp h).1)⟩, ?_⟩
  -- 两图各取奇闭游走，长 `p`、`q`；重复后同步得长 `pq` 的奇闭游走。
  obtain ⟨a, p, hp⟩ := hp_odd_closed hacV hG2
  obtain ⟨b, q, hq⟩ := hp_odd_closed hacW hH2
  obtain ⟨p', hp'⟩ := hp_walk_rep p q.length
  obtain ⟨q', hq'⟩ := hp_walk_rep q p.length
  obtain ⟨w, hw⟩ := hp_walk_prod p' q' (by rw [hp', hq', Nat.mul_comm])
  exact hp_not_two ⟨(a, b), w, by rw [hw, hp']; exact hq.mul hp⟩

/-- 原文 `P₃` 形式：`H` 不可有限染色时乘积色数恰为 3。 -/
theorem hp_P3 {G : SimpleGraph V} {H : SimpleGraph W}
    (hacV : hp_ac2 V) (hacW : hp_ac2 W)
    (hG3 : G.Colorable 3) (hG2 : ¬ G.Colorable 2)
    (hH : ∀ n : ℕ, ¬ H.Colorable n) :
    (hp_prod G H).Colorable 3 ∧ ¬ (hp_prod G H).Colorable 2 :=
  hp_chi_three hacV hacW hG3 hG2 (hH 2)
