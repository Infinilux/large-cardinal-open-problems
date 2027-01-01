/-
强等稳定代入反例（原文 §1）：显式 34 点图 H 及其接口性质。
覆盖范围：H 的构造（Heawood 删 q₀ 加 e=p₀p₆、十二面体细分 u₀u₁ 加 w、桥 f=p₄w）、
三次、无三角形、连通、割性质（连通二部真子集割 ≤3 则单点）、零势点、
区分边方程 2x_e + x_f = 1。§2–§3 不在此文件。
顶点编号：p_i=i (0≤i≤6)，q_i=6+i (1≤i≤6)，u_i=13+i，v_i=23+i (0≤i≤9)，w=33；
q₀ 在辅助图 B 中用 33 号位表示（B、D、H₁ 均嵌在 Fin 34 上，支撑外顶点孤立）。
割性质按原文结构分 H₁ / H₂ / 跨桥三情形；其中 B（14 点）、D（20 点）、H₁（13 点）
的割引理用带边界剪枝的可判定反射检查（decide，非 native_decide；剪枝只在
已定边界 > 阈值时发生，此时最终割必 > 阈值，见 seCheck_correct）。
构建：import MathlibEnv.SeCubicTreeCut（即同目录 CubicTreeCut.lean 的项目内模块名）。
-/
import SeCubicTreeCut
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Finset SimpleGraph

namespace SeH

/-- H 的邻居表。 -/
def nbH : Fin 34 → List (Fin 34) := fun v => match v.val with
  | 0 => [6, 7, 9]
  | 1 => [7, 8, 10]
  | 2 => [8, 9, 11]
  | 3 => [9, 10, 12]
  | 4 => [10, 11, 33]
  | 5 => [7, 11, 12]
  | 6 => [0, 8, 12]
  | 7 => [0, 1, 5]
  | 8 => [1, 2, 6]
  | 9 => [0, 2, 3]
  | 10 => [1, 3, 4]
  | 11 => [2, 4, 5]
  | 12 => [3, 5, 6]
  | 13 => [22, 23, 33]
  | 14 => [15, 24, 33]
  | 15 => [14, 16, 25]
  | 16 => [15, 17, 26]
  | 17 => [16, 18, 27]
  | 18 => [17, 19, 28]
  | 19 => [18, 20, 29]
  | 20 => [19, 21, 30]
  | 21 => [20, 22, 31]
  | 22 => [13, 21, 32]
  | 23 => [13, 25, 31]
  | 24 => [14, 26, 32]
  | 25 => [15, 23, 27]
  | 26 => [16, 24, 28]
  | 27 => [17, 25, 29]
  | 28 => [18, 26, 30]
  | 29 => [19, 27, 31]
  | 30 => [20, 28, 32]
  | 31 => [21, 23, 29]
  | 32 => [22, 24, 30]
  | 33 => [4, 13, 14]
  | _ => []

/-- Heawood 图 B 的邻居表（q₀=33，其余顶点孤立）。 -/
def nbB : Fin 34 → List (Fin 34) := fun v => match v.val with
  | 0 => [7, 9, 33]
  | 1 => [7, 8, 10]
  | 2 => [8, 9, 11]
  | 3 => [9, 10, 12]
  | 4 => [10, 11, 33]
  | 5 => [7, 11, 12]
  | 6 => [8, 12, 33]
  | 7 => [0, 1, 5]
  | 8 => [1, 2, 6]
  | 9 => [0, 2, 3]
  | 10 => [1, 3, 4]
  | 11 => [2, 4, 5]
  | 12 => [3, 5, 6]
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => []
  | 20 => []
  | 21 => []
  | 22 => []
  | 23 => []
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => []
  | 28 => []
  | 29 => []
  | 30 => []
  | 31 => []
  | 32 => []
  | 33 => [0, 4, 6]
  | _ => []

/-- 十二面体图 D 的邻居表（u=13..22，v=23..32，其余孤立）。 -/
def nbD : Fin 34 → List (Fin 34) := fun v => match v.val with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => []
  | 12 => []
  | 13 => [14, 22, 23]
  | 14 => [13, 15, 24]
  | 15 => [14, 16, 25]
  | 16 => [15, 17, 26]
  | 17 => [16, 18, 27]
  | 18 => [17, 19, 28]
  | 19 => [18, 20, 29]
  | 20 => [19, 21, 30]
  | 21 => [20, 22, 31]
  | 22 => [13, 21, 32]
  | 23 => [13, 25, 31]
  | 24 => [14, 26, 32]
  | 25 => [15, 23, 27]
  | 26 => [16, 24, 28]
  | 27 => [17, 25, 29]
  | 28 => [18, 26, 30]
  | 29 => [19, 27, 31]
  | 30 => [20, 28, 32]
  | 31 => [21, 23, 29]
  | 32 => [22, 24, 30]
  | 33 => []
  | _ => []

/-- H₁ 的邻居表（H 在 0..12 上的诱导子图，其余孤立）。 -/
def nbH1 : Fin 34 → List (Fin 34) := fun v => match v.val with
  | 0 => [6, 7, 9]
  | 1 => [7, 8, 10]
  | 2 => [8, 9, 11]
  | 3 => [9, 10, 12]
  | 4 => [10, 11]
  | 5 => [7, 11, 12]
  | 6 => [0, 8, 12]
  | 7 => [0, 1, 5]
  | 8 => [1, 2, 6]
  | 9 => [0, 2, 3]
  | 10 => [1, 3, 4]
  | 11 => [2, 4, 5]
  | 12 => [3, 5, 6]
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => []
  | 20 => []
  | 21 => []
  | 22 => []
  | 23 => []
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => []
  | 28 => []
  | 29 => []
  | 30 => []
  | 31 => []
  | 32 => []
  | 33 => []
  | _ => []

/-- 由邻居表造图的邻接刻画（四个图共用）。 -/
theorem neighborFinset_eq_of_adj {G : SimpleGraph (Fin 34)} [DecidableRel G.Adj]
    {nb : Fin 34 → List (Fin 34)} (h : ∀ a b, G.Adj a b ↔ b ∈ nb a) (a : Fin 34) :
    G.neighborFinset a = (nb a).toFinset := by
  ext x
  simp [mem_neighborFinset, h]

/-- 度即邻居表长度（表无重复时）。 -/
theorem degree_eq_of_adj {G : SimpleGraph (Fin 34)} [DecidableRel G.Adj]
    {nb : Fin 34 → List (Fin 34)} (h : ∀ a b, G.Adj a b ↔ b ∈ nb a)
    {a : Fin 34} (hnd : (nb a).Nodup) :
    G.degree a = (nb a).length := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_of_adj h,
    List.toFinset_card_of_nodup hnd]

/-- 34 点图 H。 -/
def H : SimpleGraph (Fin 34) where
  Adj a b := b ∈ nbH a
  symm := ⟨fun {a b} h => (by decide : ∀ a b, b ∈ nbH a → a ∈ nbH b) a b h⟩
  loopless := ⟨fun {a} h => (by decide : ∀ a, a ∉ nbH a) a h⟩

instance : DecidableRel H.Adj :=
  fun a b => inferInstanceAs (Decidable (b ∈ nbH a))

/-- Heawood 图 B（嵌在 Fin 34 上）。 -/
def gB : SimpleGraph (Fin 34) where
  Adj a b := b ∈ nbB a
  symm := ⟨fun {a b} h => (by decide : ∀ a b, b ∈ nbB a → a ∈ nbB b) a b h⟩
  loopless := ⟨fun {a} h => (by decide : ∀ a, a ∉ nbB a) a h⟩

instance : DecidableRel gB.Adj :=
  fun a b => inferInstanceAs (Decidable (b ∈ nbB a))

/-- 十二面体图 D（嵌在 Fin 34 上）。 -/
def gD : SimpleGraph (Fin 34) where
  Adj a b := b ∈ nbD a
  symm := ⟨fun {a b} h => (by decide : ∀ a b, b ∈ nbD a → a ∈ nbD b) a b h⟩
  loopless := ⟨fun {a} h => (by decide : ∀ a, a ∉ nbD a) a h⟩

instance : DecidableRel gD.Adj :=
  fun a b => inferInstanceAs (Decidable (b ∈ nbD a))

/-- H₁（嵌在 Fin 34 上）。 -/
def gH1 : SimpleGraph (Fin 34) where
  Adj a b := b ∈ nbH1 a
  symm := ⟨fun {a b} h => (by decide : ∀ a b, b ∈ nbH1 a → a ∈ nbH1 b) a b h⟩
  loopless := ⟨fun {a} h => (by decide : ∀ a, a ∉ nbH1 a) a h⟩

instance : DecidableRel gH1.Adj :=
  fun a b => inferInstanceAs (Decidable (b ∈ nbH1 a))

theorem adjH {a b : Fin 34} : H.Adj a b ↔ b ∈ nbH a := Iff.rfl
theorem adjB {a b : Fin 34} : gB.Adj a b ↔ b ∈ nbB a := Iff.rfl
theorem adjD {a b : Fin 34} : gD.Adj a b ↔ b ∈ nbD a := Iff.rfl
theorem adjH1 {a b : Fin 34} : gH1.Adj a b ↔ b ∈ nbH1 a := Iff.rfl

/-- 接口：H 是三次图。 -/
theorem cubic : ∀ v, H.degree v = 3 := by
  intro v
  rw [degree_eq_of_adj (fun a b => adjH) ((by decide : ∀ a, (nbH a).Nodup) v)]
  exact (by decide : ∀ a, (nbH a).length = 3) v

/-- 接口：H 无三角形。 -/
theorem triangle_free : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False := by
  intro a b c hab hbc hac
  exact (by decide : ∀ a, ∀ b ∈ nbH a, ∀ c ∈ nbH b, c ∉ nbH a) a b hab c hbc hac

/-- 到 0 号点的距离（连通性证书）。 -/
def rankH : Fin 34 → Nat := fun v => match v.val with
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 2 | 6 => 1 | 7 => 1
  | 8 => 2 | 9 => 1 | 10 => 3 | 11 => 3 | 12 => 2 | 13 => 6 | 14 => 6
  | 15 => 7 | 16 => 8 | 17 => 9 | 18 => 10 | 19 => 10 | 20 => 9 | 21 => 8
  | 22 => 7 | 23 => 7 | 24 => 7 | 25 => 8 | 26 => 8 | 27 => 9 | 28 => 9
  | 29 => 9 | 30 => 9 | 31 => 8 | 32 => 8 | 33 => 5 | _ => 0

/-- 接口：H 连通。 -/
theorem connected : H.Connected := by
  have hstep : ∀ v, v = 0 ∨ ∃ u, H.Adj v u ∧ rankH u < rankH v := by
    intro v
    have h := (by decide : ∀ v, v = 0 ∨ ∃ u, u ∈ nbH v ∧ rankH u < rankH v) v
    rcases h with rfl | ⟨u, hu, hr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu, hr⟩
  have hreach : ∀ n v, rankH v ≤ n → H.Reachable v 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rcases hstep v with rfl | ⟨u, -, hr⟩
      · exact Reachable.refl _
      · omega
    | succ n ih =>
      intro v hv
      rcases hstep v with rfl | ⟨u, hu, hr⟩
      · exact Reachable.refl _
      · exact hu.reachable.trans (ih u (by omega))
  exact ⟨fun a b => (hreach _ a le_rfl).trans (hreach _ b le_rfl).symm⟩

/-- 四个两两边不交的五环（顶点表），零势点用。 -/
def pentagons : List (List (Fin 34)) :=
  [[0, 6, 8, 1, 7], [13, 22, 21, 31, 23], [14, 15, 16, 26, 24],
   [17, 18, 19, 29, 27]]

/-- 五环的边集。 -/
def cycleEdges (c : List (Fin 34)) : Finset (Sym2 (Fin 34)) :=
  match c with
  | [a, b, d, e, f] => {s(a, b), s(b, d), s(d, e), s(e, f), s(f, a)}
  | _ => ∅

/-- 接口：零势点。四个边不交五环中至多三个被 S 的边碰到，
未被碰到的五环上势交替变号、奇环迫使势为零。 -/
theorem zero_potential : ∀ φ : Fin 34 → ℝ, ∀ S : Finset (Sym2 (Fin 34)),
    #S ≤ 3 → (∀ u v, H.Adj u v → φ u + φ v = if s(u, v) ∈ S then 1 else 0) →
    ∃ z, φ z = 0 := by
  intro φ S hS hφ
  -- 每个五环的边集两两不交（有限检查）。
  have hdisj : ∀ c ∈ pentagons, ∀ d ∈ pentagons, c ≠ d →
      Disjoint (cycleEdges c) (cycleEdges d) := by
    decide
  -- 若每个五环都有一条边在 S 中，则 S 至少有 4 个元素，矛盾。
  by_cases hclean : ∃ c ∈ pentagons, Disjoint (cycleEdges c) S
  · obtain ⟨c, hc, hdis⟩ := hclean
    -- c 是四个具体五环之一，逐个用五条边方程推出势为零。
    simp only [pentagons, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [cycleEdges, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        at hdis
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hdis
      have e1 := hφ 0 6 (by decide)
      rw [ite_eq_right h1] at e1
      have e2 := hφ 6 8 (by decide)
      rw [ite_eq_right h2] at e2
      have e3 := hφ 8 1 (by decide)
      rw [ite_eq_right h3] at e3
      have e4 := hφ 1 7 (by decide)
      rw [ite_eq_right h4] at e4
      have e5 := hφ 7 0 (by decide)
      rw [ite_eq_right h5] at e5
      exact ⟨0, by linarith⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hdis
      have e1 := hφ 13 22 (by decide)
      rw [ite_eq_right h1] at e1
      have e2 := hφ 22 21 (by decide)
      rw [ite_eq_right h2] at e2
      have e3 := hφ 21 31 (by decide)
      rw [ite_eq_right h3] at e3
      have e4 := hφ 31 23 (by decide)
      rw [ite_eq_right h4] at e4
      have e5 := hφ 23 13 (by decide)
      rw [ite_eq_right h5] at e5
      exact ⟨13, by linarith⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hdis
      have e1 := hφ 14 15 (by decide)
      rw [ite_eq_right h1] at e1
      have e2 := hφ 15 16 (by decide)
      rw [ite_eq_right h2] at e2
      have e3 := hφ 16 26 (by decide)
      rw [ite_eq_right h3] at e3
      have e4 := hφ 26 24 (by decide)
      rw [ite_eq_right h4] at e4
      have e5 := hφ 24 14 (by decide)
      rw [ite_eq_right h5] at e5
      exact ⟨14, by linarith⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hdis
      have e1 := hφ 17 18 (by decide)
      rw [ite_eq_right h1] at e1
      have e2 := hφ 18 19 (by decide)
      rw [ite_eq_right h2] at e2
      have e3 := hφ 19 29 (by decide)
      rw [ite_eq_right h3] at e3
      have e4 := hφ 29 27 (by decide)
      rw [ite_eq_right h4] at e4
      have e5 := hφ 27 17 (by decide)
      rw [ite_eq_right h5] at e5
      exact ⟨17, by linarith⟩
  · exfalso
    push Not at hclean
    -- 每个五环取一条在 S 中的边，四条边两两不同。
    have hhit : ∀ c ∈ pentagons, ∃ e, e ∈ cycleEdges c ∧ e ∈ S := by
      intro c hc
      have h := hclean c hc
      rw [Finset.not_disjoint_iff] at h
      obtain ⟨e, he1, he2⟩ := h
      exact ⟨e, he1, he2⟩
    obtain ⟨e1, he1c, he1S⟩ := hhit [0, 6, 8, 1, 7] (by decide)
    obtain ⟨e2, he2c, he2S⟩ := hhit [13, 22, 21, 31, 23] (by decide)
    obtain ⟨e3, he3c, he3S⟩ := hhit [14, 15, 16, 26, 24] (by decide)
    obtain ⟨e4, he4c, he4S⟩ := hhit [17, 18, 19, 29, 27] (by decide)
    have hne : ∀ {c d : List (Fin 34)} {e f : Sym2 (Fin 34)},
        c ∈ pentagons → d ∈ pentagons → c ≠ d →
        e ∈ cycleEdges c → f ∈ cycleEdges d → e ≠ f := by
      intro c d e f hc hd hcd he hf heq
      exact Finset.disjoint_left.mp (hdisj c hc d hd hcd) he (heq ▸ hf)
    have h12 := hne (c := [0, 6, 8, 1, 7]) (d := [13, 22, 21, 31, 23]) (by decide) (by decide) (by decide) he1c he2c
    have h13 := hne (c := [0, 6, 8, 1, 7]) (d := [14, 15, 16, 26, 24]) (by decide) (by decide) (by decide) he1c he3c
    have h14 := hne (c := [0, 6, 8, 1, 7]) (d := [17, 18, 19, 29, 27]) (by decide) (by decide) (by decide) he1c he4c
    have h23 := hne (c := [13, 22, 21, 31, 23]) (d := [14, 15, 16, 26, 24]) (by decide) (by decide) (by decide) he2c he3c
    have h24 := hne (c := [13, 22, 21, 31, 23]) (d := [17, 18, 19, 29, 27]) (by decide) (by decide) (by decide) he2c he4c
    have h34 := hne (c := [14, 15, 16, 26, 24]) (d := [17, 18, 19, 29, 27]) (by decide) (by decide) (by decide) he3c he4c
    have hsub : {e1, e2, e3, e4} ⊆ S := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    have hcard : #({e1, e2, e3, e4} : Finset (Sym2 (Fin 34))) = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h34]
      · simp [h23, h24]
      · simp [h12, h13, h14]
    have := Finset.card_le_card hsub
    omega


/-- 无重复表的 toFinset 求和即表求和。 -/
theorem sum_toFinset_map {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (f : α → β) (hnd : l.Nodup) :
    ∑ u ∈ l.toFinset, f u = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), ih hnd.2,
      List.map_cons, List.sum_cons]

/-- 区分边 e = p₀p₆。 -/
def edgeE : Sym2 (Fin 34) := s(0, 6)
/-- 桥 f = p₄w。 -/
def edgeF : Sym2 (Fin 34) := s(4, 33)

/-- 接口：区分边方程。Heawood 二分部 p 侧（7 点）星和减 q 侧（6 点）星和，
内部边抵消，e 计两次、f 计一次。 -/
theorem distinguishing : edgeE ≠ edgeF ∧
    ∀ x : Sym2 (Fin 34) → ℝ,
      (∀ v, ∑ u ∈ H.neighborFinset v, x s(v, u) = 1) →
      2 * x edgeE + x edgeF = 1 := by
  refine ⟨by decide, fun x hx => ?_⟩
  have hP : ∑ v ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 34)),
      ∑ u ∈ H.neighborFinset v, x s(v, u) = 7 := by
    rw [Finset.sum_congr rfl (fun v _ => hx v)]
    simp
  have hQ : ∑ v ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 34)),
      ∑ u ∈ H.neighborFinset v, x s(v, u) = 6 := by
    rw [Finset.sum_congr rfl (fun v _ => hx v)]
    simp
  have hnb : ∀ v : Fin 34, H.neighborFinset v = (nbH v).toFinset :=
    fun v => neighborFinset_eq_of_adj (fun a b => adjH) v
  have hsum : ∀ v : Fin 34, ∑ u ∈ H.neighborFinset v, x s(v, u)
      = ((nbH v).map (fun u => x s(v, u))).sum := by
    intro v
    rw [hnb v]
    exact sum_toFinset_map _ _ ((by decide : ∀ a, (nbH a).Nodup) v)
  simp only [hsum] at hP hQ
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hP hQ
  rw [show nbH 0 = [6, 7, 9] from rfl] at hP
  rw [show nbH 1 = [7, 8, 10] from rfl] at hP
  rw [show nbH 2 = [8, 9, 11] from rfl] at hP
  rw [show nbH 3 = [9, 10, 12] from rfl] at hP
  rw [show nbH 4 = [10, 11, 33] from rfl] at hP
  rw [show nbH 5 = [7, 11, 12] from rfl] at hP
  rw [show nbH 6 = [0, 8, 12] from rfl] at hP
  rw [show nbH 7 = [0, 1, 5] from rfl] at hQ
  rw [show nbH 8 = [1, 2, 6] from rfl] at hQ
  rw [show nbH 9 = [0, 2, 3] from rfl] at hQ
  rw [show nbH 10 = [1, 3, 4] from rfl] at hQ
  rw [show nbH 11 = [2, 4, 5] from rfl] at hQ
  rw [show nbH 12 = [3, 5, 6] from rfl] at hQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP hQ
  simp only [edgeE, edgeF, Sym2.eq_swap] at hP hQ ⊢
  linarith [hP, hQ]

section CutLemmas
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- 诱导子图内边数。 -/
def ecount (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Nat :=
  #(G.induce (U : Set V)).edgeFinset

/-- 诱导子图中的度即原图邻居与 U 的交。 -/
theorem degree_induce_eq (U : Finset V) (u : V) (hu : u ∈ U) :
    (G.induce (U : Set V)).degree ⟨u, hu⟩ = #(G.neighborFinset u ∩ U) := by
  rw [← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    simp only [mem_neighborFinset, induce_adj] at hx
    simp only [Finset.mem_inter, mem_neighborFinset]
    exact ⟨hx, x.property⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro y hy
    simp only [Finset.mem_inter, mem_neighborFinset] at hy
    exact ⟨⟨y, hy.2⟩, by
      simp only [mem_neighborFinset, induce_adj]
      exact hy.1, rfl⟩

/-- 内部邻居计数之和为内边数的两倍。 -/
theorem sum_neighbor_inter (U : Finset V) :
    (∑ u ∈ U, #(G.neighborFinset u ∩ U)) = 2 * ecount G U := by
  rw [ecount, ← (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges,
    Finset.univ_eq_attach,
    ← Finset.sum_attach U (fun u => #(G.neighborFinset u ∩ U))]
  exact Finset.sum_congr rfl (fun ⟨u, hu⟩ _ => (degree_induce_eq U u hu).symm)

/-- 割边数加两倍内边数等于 U 上度数和。 -/
theorem cut_add_two_ecount (U : Finset V) :
    StrongEquistability.cutCount G U + 2 * ecount G U
      = ∑ u ∈ U, G.degree u := by
  rw [StrongEquistability.cutCount, ← sum_neighbor_inter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_sdiff_add_card_inter, ← degree]

/-- U 上处处三次时割边数加两倍内边数等于 3|U|。 -/
theorem cut_add_two_ecount_of_deg3 {U : Finset V}
    (hdeg : ∀ u ∈ U, G.degree u = 3) :
    StrongEquistability.cutCount G U + 2 * ecount G U = 3 * #U := by
  rw [cut_add_two_ecount, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- 邻居交的基数在插入一点时的变化（指示函数形式）。 -/
theorem card_neighbor_inter_insert {u v : V} {S : Finset V} (hv : v ∉ S) :
    #(G.neighborFinset u ∩ insert v S)
      = #(G.neighborFinset u ∩ S) + (if v ∈ G.neighborFinset u then 1 else 0) := by
  by_cases h : v ∈ G.neighborFinset u
  · rw [ite_eq_left h]
    have heq : G.neighborFinset u ∩ insert v S = insert v (G.neighborFinset u ∩ S) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx1, rfl | hx2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1, hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨hx1, Or.inr hx2⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [hv]), add_comm]
  · rw [ite_eq_right h, add_zero]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hx1, rfl | hx2⟩
      · exact absurd hx1 h
      · exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨hx1, Or.inr hx2⟩

/-- S 中与 v 相邻的点数（指示函数求和形式）。 -/
theorem sum_indicator_adj (v : V) (S : Finset V) :
    (∑ u ∈ S, if v ∈ G.neighborFinset u then 1 else 0)
      = #(G.neighborFinset v ∩ S) := by
  have heq : G.neighborFinset v ∩ S = S.filter (fun u => v ∈ G.neighborFinset u) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset]
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [heq, Finset.card_filter]

/-- 插入一点时内边数的变化。 -/
theorem ecount_insert {v : V} {S : Finset V} (hv : v ∉ S) :
    ecount G (insert v S) = ecount G S + #(G.neighborFinset v ∩ S) := by
  have h1 := sum_neighbor_inter (G := G) (insert v S)
  have h2 := sum_neighbor_inter (G := G) S
  rw [Finset.sum_insert hv] at h1
  have h3 : (∑ u ∈ S, #(G.neighborFinset u ∩ insert v S))
      = (∑ u ∈ S, #(G.neighborFinset u ∩ S)) + #(G.neighborFinset v ∩ S) := by
    rw [← sum_indicator_adj v S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => card_neighbor_inter_insert hv)
  have h4 : #(G.neighborFinset v ∩ insert v S) = #(G.neighborFinset v ∩ S) := by
    rw [card_neighbor_inter_insert hv]
    simp [mem_neighborFinset]
  omega

/-- 插入一点时割边数的变化（整数形式）。 -/
theorem cut_insert_int {v : V} {S : Finset V} (hv : v ∉ S) :
    (StrongEquistability.cutCount G (insert v S) : Int)
      = StrongEquistability.cutCount G S + G.degree v
        - 2 * #(G.neighborFinset v ∩ S) := by
  have h1 := cut_add_two_ecount (G := G) (insert v S)
  have h2 := cut_add_two_ecount (G := G) S
  rw [Finset.sum_insert hv] at h1
  have h3 := ecount_insert (G := G) hv
  have h1' : (StrongEquistability.cutCount G (insert v S) : Int)
      + 2 * ecount G (insert v S)
      = G.degree v + ∑ u ∈ S, G.degree u := by exact_mod_cast h1
  have h2' : (StrongEquistability.cutCount G S : Int) + 2 * ecount G S
      = ∑ u ∈ S, G.degree u := by exact_mod_cast h2
  have h3' : (ecount G (insert v S) : Int)
      = ecount G S + #(G.neighborFinset v ∩ S) := by exact_mod_cast h3
  linarith

/-- S 与 X 之间的边数（从 S 侧计）。 -/
def crossCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (S X : Finset V) : Nat :=
  ∑ u ∈ S, #(G.neighborFinset u ∩ X)

/-- crossCount 右侧插入一点。 -/
theorem cross_insert_right {v : V} {S X : Finset V} (hv : v ∉ X) :
    crossCount G S (insert v X)
      = crossCount G S X + #(G.neighborFinset v ∩ S) := by
  rw [crossCount, crossCount, ← sum_indicator_adj v S, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun u _ => card_neighbor_inter_insert hv)

/-- crossCount 左侧插入一点。 -/
theorem cross_insert_left {v : V} {S X : Finset V} (hv : v ∉ S) :
    crossCount G (insert v S) X
      = crossCount G S X + #(G.neighborFinset v ∩ X) := by
  rw [crossCount, crossCount, Finset.sum_insert hv, add_comm]

/-- S⊆U 且 X 与 U 不交时，S-X 边都是 U 的割边。 -/
theorem cross_le_cut {S X U : Finset V} (hS : S ⊆ U) (hX : Disjoint X U) :
    crossCount G S X ≤ StrongEquistability.cutCount G U := by
  rw [crossCount, StrongEquistability.cutCount]
  refine le_trans (Finset.sum_le_sum (fun u _ => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun u _ _ => Nat.zero_le _))
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxU => ?_⟩
  exact Finset.disjoint_left.mp hX hx.2 hxU

/-- 两部分之间无边时割边数可加。 -/
theorem cut_union_noedge {A B : Finset V} (hdisj : Disjoint A B)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    StrongEquistability.cutCount G (A ∪ B)
      = StrongEquistability.cutCount G A + StrongEquistability.cutCount G B := by
  rw [StrongEquistability.cutCount, StrongEquistability.cutCount,
    StrongEquistability.cutCount, Finset.sum_union hdisj]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hA => h2 (Or.inl hA)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h with hA | hB
      · exact h2 hA
      · exact hno u hu x hB h1
  · apply Finset.sum_congr rfl
    intro u hu
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hB => h2 (Or.inr hB)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h with hA | hB
      · exact hno x hA u hu h1.symm
      · exact h2 hB

/-- 割边数在取补下不变。 -/
theorem cut_compl (U : Finset V) :
    StrongEquistability.cutCount G U = StrongEquistability.cutCount G Uᶜ := by
  have hcard : ∀ (W : Finset V) (u : V),
      #(G.neighborFinset u \ W)
        = ∑ v ∈ Wᶜ, if G.Adj u v then 1 else 0 := by
    intro W u
    have heq : G.neighborFinset u \ W = Wᶜ.filter (fun v => G.Adj u v) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl,
        mem_neighborFinset]
      exact and_comm
    rw [heq, Finset.card_filter]
  rw [StrongEquistability.cutCount, StrongEquistability.cutCount]
  simp only [hcard, compl_compl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u v <;> simp [h, adj_comm]

/-- 连通且非无环的诱导子图内边数至少为点数。 -/
theorem ecount_ge_of_connected_not_acyclic {U : Finset V}
    (hconn : (G.induce (U : Set V)).Connected)
    (hacyc : ¬ (G.induce (U : Set V)).IsAcyclic) :
    #U ≤ ecount G U := by
  classical
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have hcardU : Fintype.card (U : Set V) = #U := by simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, hcardU] at h1
  by_contra hlt
  push Not at hlt
  have hec : ecount G U = #(G.induce (U : Set V)).edgeFinset := rfl
  have heq : ecount G U + 1 = #U := by omega
  have htree : (G.induce (U : Set V)).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      SimpleGraph.card_edgeSet, hcardU]
    exact heq
  exact hacyc htree.isAcyclic

end CutLemmas

/-- 邻居表中属于 S 的个数即邻居集与 S 的交的基数。 -/
theorem countP_nb_eq {nb : Fin 34 → List (Fin 34)} {G : SimpleGraph (Fin 34)}
    [DecidableRel G.Adj] (hadj : ∀ a b, G.Adj a b ↔ b ∈ nb a)
    {v : Fin 34} (hnd : (nb v).Nodup) (S : List (Fin 34)) :
    (nb v).countP (· ∈ S) = #(G.neighborFinset v ∩ S.toFinset) := by
  rw [neighborFinset_eq_of_adj hadj, List.countP_eq_length_filter]
  have heq : ((nb v).filter (· ∈ S)).toFinset = (nb v).toFinset ∩ S.toFinset := by
    ext x
    simp [List.mem_toFinset]
  rw [← heq, List.toFinset_card_of_nodup (hnd.filter _)]

/-- 小图割引理的反射检查器：逐点决定入选/排除，维护割边数、点数、内边数，
以及已定边界 b（入选点与已排除点之间的边数）。b 超过阈值时剪枝：
任何补全的割边数都至少是 b。 -/
def seCheck (nb : Fin 34 → List (Fin 34)) (thr : Nat)
    (P : List (Fin 34) → Nat → Int → Nat → Bool) :
    List (Fin 34) → List (Fin 34) → List (Fin 34) → Int → Nat → Nat → Nat → Bool
  | [], S, _, cut, size, edges, b => if b > thr then true else P S size cut edges
  | v :: L, S, X, cut, size, edges, b =>
      if b > thr then true else
      seCheck nb thr P L S (v :: X) cut size edges
          (b + (nb v).countP (· ∈ S)) &&
      seCheck nb thr P L (v :: S) X
          (cut + (nb v).length - 2 * (nb v).countP (· ∈ S)) (size + 1)
          (edges + (nb v).countP (· ∈ S)) (b + (nb v).countP (· ∈ X))

/-- 检查器正确性：检查通过则每个子集 U 都满足谓词 P
（P 的表参数是某个 toFinset 为 U 的表）。 -/
theorem seCheck_correct {nb : Fin 34 → List (Fin 34)} {G : SimpleGraph (Fin 34)}
    [DecidableRel G.Adj] (hadj : ∀ a b, G.Adj a b ↔ b ∈ nb a)
    {thr : Nat} {P : List (Fin 34) → Nat → Int → Nat → Bool}
    (hPcut : ∀ S size cut edges, (thr : Int) < cut → P S size cut edges = true)
    {L : List (Fin 34)} (hLnd : L.Nodup) (hnd : ∀ v ∈ L, (nb v).Nodup) :
    ∀ {S X : List (Fin 34)} {cut : Int} {size edges b : Nat}
      {U : Finset (Fin 34)},
      S.Nodup → X.Nodup → (∀ v ∈ L, v ∉ S) → (∀ v ∈ L, v ∉ X) →
      S.toFinset ⊆ U → Disjoint X.toFinset U →
      U ⊆ S.toFinset ∪ L.toFinset →
      cut = StrongEquistability.cutCount G S.toFinset →
      size = #S.toFinset → edges = ecount G S.toFinset →
      b = crossCount G S.toFinset X.toFinset →
      seCheck nb thr P L S X cut size edges b = true →
      ∃ S', S'.toFinset = U ∧
        P S' #U (StrongEquistability.cutCount G U) (ecount G U) = true := by
  induction L with
  | nil =>
    intro S X cut size edges b U hSnd hXnd hLS hLX hSU hXU hUL hcut hsize hedges hb
      hcheck
    by_cases hbthr : thr < b
    · refine ⟨U.toList, by simp, hPcut _ _ _ _ ?_⟩
      have hle := cross_le_cut (G := G) hSU hXU
      omega
    · simp only [seCheck, if_neg (by omega : ¬ b > thr)] at hcheck
      have hUeq : U = S.toFinset := by
        apply le_antisymm _ hSU
        simpa using hUL
      refine ⟨S, hUeq.symm, ?_⟩
      rw [hUeq, ← hsize, ← hcut, ← hedges]
      exact hcheck
  | cons v L ih =>
    intro S X cut size edges b U hSnd hXnd hLS hLX hSU hXU hUL hcut hsize hedges hb
      hcheck
    by_cases hbthr : thr < b
    · refine ⟨U.toList, by simp, hPcut _ _ _ _ ?_⟩
      have hle := cross_le_cut (G := G) hSU hXU
      omega
    · simp only [seCheck, if_neg (by omega : ¬ b > thr), Bool.and_eq_true] at hcheck
      obtain ⟨hcheckX, hcheckS⟩ := hcheck
      have hvL : v ∉ L := (List.nodup_cons.mp hLnd).1
      have hLnd' : L.Nodup := (List.nodup_cons.mp hLnd).2
      have hnd' : ∀ w ∈ L, (nb w).Nodup :=
        fun w hw => hnd w (List.mem_cons_of_mem v hw)
      have hvS : v ∉ S := hLS v (by simp)
      have hvX : v ∉ X := hLX v (by simp)
      have hvS' : v ∉ S.toFinset := by simpa using hvS
      have hvX' : v ∉ X.toFinset := by simpa using hvX
      have hkS := countP_nb_eq hadj (hnd v (by simp)) S
      have hkX := countP_nb_eq hadj (hnd v (by simp)) X
      have hLS' : ∀ w ∈ L, w ∉ S := fun w hw => hLS w (List.mem_cons_of_mem v hw)
      have hLX' : ∀ w ∈ L, w ∉ X := fun w hw => hLX w (List.mem_cons_of_mem v hw)
      by_cases hvU : v ∈ U
      · -- v 入选 U，走入选分支。
        refine ih hLnd' hnd' (S := v :: S) (X := X)
          (cut := cut + (nb v).length - 2 * (nb v).countP (· ∈ S))
          (size := size + 1) (edges := edges + (nb v).countP (· ∈ S))
          (b := b + (nb v).countP (· ∈ X)) (U := U) ?_ hXnd ?_ hLX' ?_ hXU ?_
          ?_ ?_ ?_ ?_ hcheckS
        · exact List.nodup_cons.mpr ⟨hvS, hSnd⟩
        · intro w hw
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hvL (h ▸ hw), hLS' w hw⟩
        · rw [List.toFinset_cons]
          exact Finset.insert_subset hvU hSU
        · intro u hu
          have h := hUL hu
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h ⊢
          tauto
        · rw [List.toFinset_cons, hcut]
          have hci := cut_insert_int (G := G) hvS'
          rw [degree_eq_of_adj hadj (hnd v (by simp))] at hci
          omega
        · rw [List.toFinset_cons, Finset.card_insert_of_notMem hvS', ← hsize]
        · rw [List.toFinset_cons, ecount_insert hvS', ← hedges, hkS]
        · rw [List.toFinset_cons, cross_insert_left hvS', ← hb, hkX]
      · -- v 不在 U，走排除分支。
        refine ih hLnd' hnd' (S := S) (X := v :: X) (cut := cut) (size := size)
          (edges := edges) (b := b + (nb v).countP (· ∈ S)) (U := U)
          hSnd ?_ hLS' ?_ hSU ?_ ?_ hcut hsize hedges ?_ hcheckX
        · exact List.nodup_cons.mpr ⟨hvX, hXnd⟩
        · intro w hw
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hvL (h ▸ hw), hLX' w hw⟩
        · rw [List.toFinset_cons]
          exact Finset.disjoint_insert_left.mpr ⟨hvU, hXU⟩
        · intro u hu
          have h := hUL hu
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h ⊢
          rcases h with h | rfl | h
          · exact Or.inl h
          · exact absurd hu hvU
          · exact Or.inr h
        · rw [List.toFinset_cons, cross_insert_right hvX', ← hb, hkS]

/-- 检查器应用形式：从空集出发检查支撑表 L 的全部子集。 -/
theorem seCheck_apply {nb : Fin 34 → List (Fin 34)} {G : SimpleGraph (Fin 34)}
    [DecidableRel G.Adj] (hadj : ∀ a b, G.Adj a b ↔ b ∈ nb a)
    {thr : Nat} {P : List (Fin 34) → Nat → Int → Nat → Bool}
    (hPcut : ∀ S size cut edges, (thr : Int) < cut → P S size cut edges = true)
    {L : List (Fin 34)} (hLnd : L.Nodup) (hnd : ∀ v ∈ L, (nb v).Nodup)
    (hcheck : seCheck nb thr P L [] [] 0 0 0 0 = true)
    {U : Finset (Fin 34)} (hU : U ⊆ L.toFinset) :
    ∃ S', S'.toFinset = U ∧
      P S' #U (StrongEquistability.cutCount G U) (ecount G U) = true := by
  refine seCheck_correct hadj hPcut hLnd hnd (S := []) (X := []) (cut := 0)
    (size := 0) (edges := 0) (b := 0) (U := U) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simpa using hU) ?_ (by simp) ?_
    (by simp [crossCount]) hcheck
  · simp [StrongEquistability.cutCount]
  · have h := sum_neighbor_inter (G := G) (∅ : Finset (Fin 34))
    simp only [Finset.sum_empty] at h
    simp only [List.toFinset_nil]
    omega

/-- B 的支撑集。 -/
def setB : Finset (Fin 34) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33}
/-- D 的支撑集。 -/
def setD : Finset (Fin 34) :=
  {13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32}
/-- H₁ 的支撑集。 -/
def setH1 : Finset (Fin 34) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}
/-- H₂ 的支撑集。 -/
def setH2 : Finset (Fin 34) :=
  {13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
   32, 33}

/-- B 的割谓词：非空真子集割至少 3；割至多 5 时不能两侧都有环
（内边数至少点数），以边数不等式形式表达。 -/
def pB (_S : List (Fin 34)) (size : Nat) (cut : Int) (edges : Nat) : Bool :=
  decide (0 < size ∧ size < 14 → 3 ≤ cut ∧
    (cut ≤ 5 → (edges : Int) < size ∨ 21 - edges - cut < 14 - size))

/-- D 的割谓词：割至多 3 的子集至多一个点或至少 19 个点。 -/
def pD (_S : List (Fin 34)) (size : Nat) (cut : Int) (_edges : Nat) : Bool :=
  decide (3 < cut ∨ size ≤ 1 ∨ 19 ≤ size)

/-- H₁ 的割谓词：非空真子集割至少 2（无桥）。 -/
def pH1 (_S : List (Fin 34)) (size : Nat) (cut : Int) (_edges : Nat) : Bool :=
  decide (0 < size ∧ size < 13 → 2 ≤ cut)

theorem checkB : seCheck nbB 5 pB [0, 7, 1, 8, 2, 9, 3, 10, 4, 11, 5, 12, 6, 33]
    [] [] 0 0 0 0 = true := by decide

theorem checkD : seCheck nbD 3 pD
    [13, 23, 14, 24, 15, 25, 16, 26, 17, 27, 18, 28, 19, 29, 20, 30, 21, 31,
     22, 32] [] [] 0 0 0 0 = true := by decide

theorem checkH1 : seCheck nbH1 1 pH1 [0, 7, 1, 8, 2, 9, 3, 10, 4, 11, 5, 12, 6]
    [] [] 0 0 0 0 = true := by decide

/-- B 的割引理（反射检查）。 -/
theorem B_props {U : Finset (Fin 34)} (hU : U ⊆ setB)
    (h0 : 0 < #U) (h14 : #U < 14) :
    3 ≤ StrongEquistability.cutCount gB U ∧
    ((StrongEquistability.cutCount gB U : Int) ≤ 5 →
      (ecount gB U : Int) < #U ∨
      (21 : Int) - ecount gB U - StrongEquistability.cutCount gB U
        < 14 - #U) := by
  obtain ⟨S', -, hP⟩ := seCheck_apply (fun a b => adjB)
    (P := pB) (thr := 5) (by
      intro S size cut edges hcut
      simp only [pB, decide_eq_true_eq]
      intro _
      exact ⟨by omega, fun hle => absurd hle (by omega)⟩)
    (by decide) (by decide) checkB (U := U) (by
      have heq : [0, 7, 1, 8, 2, 9, 3, 10, 4, 11, 5, 12, 6, 33].toFinset = setB := by
        ext x
        fin_cases x <;> decide
      rw [heq]
      exact hU)
  simp only [pB, decide_eq_true_eq] at hP
  obtain ⟨h1, h2⟩ := hP ⟨h0, h14⟩
  exact ⟨by omega, h2⟩

/-- D 的割引理（反射检查）。 -/
theorem D_props {U : Finset (Fin 34)} (hU : U ⊆ setD)
    (hcut : StrongEquistability.cutCount gD U ≤ 3) :
    #U ≤ 1 ∨ 19 ≤ #U := by
  obtain ⟨S', -, hP⟩ := seCheck_apply (fun a b => adjD)
    (P := pD) (thr := 3) (by
      intro S size cut edges hcut
      simp only [pD, decide_eq_true_eq]
      exact Or.inl hcut)
    (by decide) (by decide) checkD (U := U) (by
      have heq : [13, 23, 14, 24, 15, 25, 16, 26, 17, 27, 18, 28, 19, 29, 20,
          30, 21, 31, 22, 32].toFinset = setD := by
        ext x
        fin_cases x <;> decide
      rw [heq]
      exact hU)
  simp only [pD, decide_eq_true_eq] at hP
  omega

/-- H₁ 无桥（反射检查）：非空真子集割至少 2。 -/
theorem H1_props {U : Finset (Fin 34)} (hU : U ⊆ setH1)
    (h0 : 0 < #U) (h13 : #U < 13) :
    2 ≤ StrongEquistability.cutCount gH1 U := by
  obtain ⟨S', -, hP⟩ := seCheck_apply (fun a b => adjH1)
    (P := pH1) (thr := 1) (by
      intro S size cut edges hcut
      simp only [pH1, decide_eq_true_eq]
      intro _
      omega)
    (by decide) (by decide) checkH1 (U := U) (by
      have heq : [0, 7, 1, 8, 2, 9, 3, 10, 4, 11, 5, 12, 6].toFinset = setH1 := by
        ext x
        fin_cases x <;> decide
      rw [heq]
      exact hU)
  simp only [pH1, decide_eq_true_eq] at hP
  have := hP ⟨h0, h13⟩
  omega

/-- 割边数以邻居表 countP 求和表达。 -/
theorem cutCount_eq_sum_countP {nb : Fin 34 → List (Fin 34)}
    {G : SimpleGraph (Fin 34)} [DecidableRel G.Adj]
    (hadj : ∀ a b, G.Adj a b ↔ b ∈ nb a) (hnd : ∀ a, (nb a).Nodup)
    (U : Finset (Fin 34)) :
    StrongEquistability.cutCount G U
      = ∑ u ∈ U, (nb u).countP (· ∉ U) := by
  rw [StrongEquistability.cutCount]
  apply Finset.sum_congr rfl
  intro u _
  rw [neighborFinset_eq_of_adj hadj, List.countP_eq_length_filter]
  have heq : ((nb u).filter (· ∉ U)).toFinset = (nb u).toFinset \ U := by
    ext x
    simp [List.mem_toFinset]
  rw [← heq, List.toFinset_card_of_nodup ((hnd u).filter _)]

/-- 指示函数求和：单点贡献。 -/
theorem sum_indicator_singleton (U : Finset (Fin 34)) (a : Fin 34) (c : Nat) :
    (∑ u ∈ U, if u = a then c else 0) = if a ∈ U then c else 0 := by
  rw [Finset.sum_ite_eq' U a (fun _ => c)]

/-- B 与 H 的割边数关系（U⊆H₁）：差为 2·[a,b∈U]。 -/
theorem cutB_eq_cutH {U : Finset (Fin 34)} (hU : U ⊆ setH1) :
    StrongEquistability.cutCount gB U
      = StrongEquistability.cutCount H U
        + 2 * (if 0 ∈ U ∧ 6 ∈ U then 1 else 0) := by
  have h33 : (33 : Fin 34) ∉ U :=
    fun h => (by decide : (33 : Fin 34) ∉ setH1) (hU h)
  rw [cutCount_eq_sum_countP (fun a b => adjB) (by decide) U,
    cutCount_eq_sum_countP (fun a b => adjH) (by decide) U]
  have hper : ∀ u ∈ U, (nbB u).countP (· ∉ U)
      = (nbH u).countP (· ∉ U)
        + ((if u = 0 then (if 6 ∈ U then 1 else 0) else 0)
          + (if u = 6 then (if 0 ∈ U then 1 else 0) else 0)) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [show nbB 0 = [7, 9, 33] from rfl, show nbH 0 = [6, 7, 9] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h6 : 6 ∈ U <;> by_cases h7 : 7 ∈ U <;> by_cases h9 : 9 ∈ U <;>
        simp [h6, h7, h9, h33]
    · by_cases hu6 : u = 6
      · subst hu6
        rw [show nbB 6 = [8, 12, 33] from rfl, show nbH 6 = [0, 8, 12] from rfl]
        simp only [List.countP_cons, List.countP_nil]
        by_cases h0 : 0 ∈ U <;> by_cases h8 : 8 ∈ U <;> by_cases h12 : 12 ∈ U <;>
          simp [h0, h8, h12, h33]
      · have heq : nbB u = nbH u :=
          (by decide : ∀ u, u ∈ setH1 → u ≠ 0 → u ≠ 6 → nbB u = nbH u)
            u (hU hu) hu0 hu6
        rw [heq]
        simp [hu0, hu6]
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_indicator_singleton, sum_indicator_singleton]
  by_cases h0 : 0 ∈ U <;> by_cases h6 : 6 ∈ U <;> simp [h0, h6] <;> omega

/-- H₁ 与 H 的割边数关系（4∈U⊆H₁）：差为桥 f 的一条边。 -/
theorem cutH_eq_cutH1_add_one {U : Finset (Fin 34)} (hU : U ⊆ setH1)
    (h4 : 4 ∈ U) :
    StrongEquistability.cutCount H U
      = StrongEquistability.cutCount gH1 U + 1 := by
  have h33 : (33 : Fin 34) ∉ U :=
    fun h => (by decide : (33 : Fin 34) ∉ setH1) (hU h)
  rw [cutCount_eq_sum_countP (fun a b => adjH) (by decide) U,
    cutCount_eq_sum_countP (fun a b => adjH1) (by decide) U]
  have hper : ∀ u ∈ U, (nbH u).countP (· ∉ U)
      = (nbH1 u).countP (· ∉ U) + (if u = 4 then 1 else 0) := by
    intro u hu
    by_cases hu4 : u = 4
    · subst hu4
      rw [show nbH 4 = [10, 11, 33] from rfl, show nbH1 4 = [10, 11] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h10 : 10 ∈ U <;> by_cases h11 : 11 ∈ U <;> simp [h10, h11, h33]
    · have heq : nbH u = nbH1 u :=
        (by decide : ∀ u, u ∈ setH1 → u ≠ 4 → nbH u = nbH1 u) u (hU hu) hu4
      rw [heq]
      simp [hu4]
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, sum_indicator_singleton]
  simp [h4]

/-- D 与 H 的割边数关系（33∈U⊆H₂）：D 中 U\{33} 的割至多 H 的割减 1
（桥 f 在 H 侧多计一条）。 -/
theorem cutD_add_one_le_cutH {U : Finset (Fin 34)} (hU : U ⊆ setH2)
    (h33 : 33 ∈ U) :
    StrongEquistability.cutCount gD (U \ {33}) + 1
      ≤ StrongEquistability.cutCount H U := by
  have h4 : (4 : Fin 34) ∉ U :=
    fun h => (by decide : (4 : Fin 34) ∉ setH2) (hU h)
  have hU' : U \ {33} ⊆ setD := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu
    have h1 := hU hu.1
    have h2 : ∀ u, u ∈ setH2 → u ≠ 33 → u ∈ setD := by decide
    exact h2 u h1 hu.2
  rw [cutCount_eq_sum_countP (fun a b => adjH) (by decide) U,
    cutCount_eq_sum_countP (fun a b => adjD) (by decide) (U \ {33})]
  have hsplit : (∑ u ∈ U, (nbH u).countP (· ∉ U))
      = (nbH 33).countP (· ∉ U)
        + ∑ u ∈ U \ {33}, (nbH u).countP (· ∉ U) := by
    rw [Finset.sdiff_singleton_eq_erase]
    exact (Finset.add_sum_erase U _ h33).symm
  rw [hsplit]
  have hper : ∀ u ∈ U \ {33}, (nbD u).countP (fun x => decide (x ∉ U \ {33}))
      = (nbH u).countP (fun x => decide (x ∉ U))
        + ((if u = 13 then (if 14 ∈ U then 0 else 1) else 0)
          + (if u = 14 then (if 13 ∈ U then 0 else 1) else 0)) := by
    intro u hu
    have huD : u ∈ setD := hU' hu
    have hmem : ∀ x : Fin 34, x ≠ 33 → (x ∉ U \ {33} ↔ x ∉ U) := by
      intro x hx
      simp [hx]
    by_cases hu13 : u = 13
    · subst hu13
      rw [show nbD 13 = [14, 22, 23] from rfl, show nbH 13 = [22, 23, 33] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h14 : 14 ∈ U <;> by_cases h22 : 22 ∈ U <;> by_cases h23 : 23 ∈ U <;>
        simp [h14, h22, h23, h33, hmem]
    · by_cases hu14 : u = 14
      · subst hu14
        rw [show nbD 14 = [13, 15, 24] from rfl, show nbH 14 = [15, 24, 33] from rfl]
        simp only [List.countP_cons, List.countP_nil]
        by_cases h13 : 13 ∈ U <;> by_cases h15 : 15 ∈ U <;>
          by_cases h24 : 24 ∈ U <;> simp [h13, h15, h24, h33, hmem]
      · have heq : nbD u = nbH u :=
          (by decide : ∀ u, u ∈ setD → u ≠ 13 → u ≠ 14 → nbD u = nbH u)
            u huD hu13 hu14
        have h33nb : (33 : Fin 34) ∉ nbH u :=
          (by decide : ∀ u, u ∈ setD → u ≠ 13 → u ≠ 14 → 33 ∉ nbH u)
            u huD hu13 hu14
        rw [heq]
        have hcong : (nbH u).countP (fun x => decide (x ∉ U \ {33}))
            = (nbH u).countP (fun x => decide (x ∉ U)) := by
          apply List.countP_congr
          intro x hx
          have hx33 : x ≠ 33 := fun h => h33nb (h ▸ hx)
          simp only [decide_eq_true_eq, hmem x hx33]
        rw [hcong]
        simp [hu13, hu14]
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_indicator_singleton, sum_indicator_singleton]
  have h33term : (nbH 33).countP (· ∉ U)
      = 1 + (if 13 ∈ U then 0 else 1) + (if 14 ∈ U then 0 else 1) := by
    rw [show nbH 33 = [4, 13, 14] from rfl]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h13 : 13 ∈ U <;> by_cases h14 : 14 ∈ U <;> simp [h13, h14, h4]
  rw [h33term]
  have hsumEq : (∑ u ∈ U \ {33}, (nbH u).countP (fun x => decide (x ∉ U)))
      = ∑ u ∈ U \ {33}, (nbH u).countP (fun x => !decide (x ∈ U)) := rfl
  simp only [Finset.mem_sdiff, Finset.mem_singleton,
    show (13 : Fin 34) ≠ 33 by decide, show (14 : Fin 34) ≠ 33 by decide,
    not_false_eq_true, and_true]
  split_ifs with h1 h2 h3 h4 <;> simp_all [Finset.mem_sdiff,
      show (13 : Fin 34) ≠ 33 by decide, show (14 : Fin 34) ≠ 33 by decide] <;>
    omega

/-- D 与 H 的割边数关系（U⊆D）：差为 2·[u₀,u₁∈U]。 -/
theorem cutH_eq_cutD_add {U : Finset (Fin 34)} (hU : U ⊆ setD) :
    StrongEquistability.cutCount H U
      = StrongEquistability.cutCount gD U
        + 2 * (if 13 ∈ U ∧ 14 ∈ U then 1 else 0) := by
  have h33 : (33 : Fin 34) ∉ U :=
    fun h => (by decide : (33 : Fin 34) ∉ setD) (hU h)
  rw [cutCount_eq_sum_countP (fun a b => adjH) (by decide) U,
    cutCount_eq_sum_countP (fun a b => adjD) (by decide) U]
  have hper : ∀ u ∈ U, (nbH u).countP (· ∉ U)
      = (nbD u).countP (· ∉ U)
        + ((if u = 13 then (if 14 ∈ U then 1 else 0) else 0)
          + (if u = 14 then (if 13 ∈ U then 1 else 0) else 0)) := by
    intro u hu
    by_cases hu13 : u = 13
    · subst hu13
      rw [show nbH 13 = [22, 23, 33] from rfl, show nbD 13 = [14, 22, 23] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h14 : 14 ∈ U <;> by_cases h22 : 22 ∈ U <;> by_cases h23 : 23 ∈ U <;>
        simp [h14, h22, h23, h33]
    · by_cases hu14 : u = 14
      · subst hu14
        rw [show nbH 14 = [15, 24, 33] from rfl, show nbD 14 = [13, 15, 24] from rfl]
        simp only [List.countP_cons, List.countP_nil]
        by_cases h13 : 13 ∈ U <;> by_cases h15 : 15 ∈ U <;>
          by_cases h24 : 24 ∈ U <;> simp [h13, h15, h24, h33]
      · have heq : nbH u = nbD u :=
          (by decide : ∀ u, u ∈ setD → u ≠ 13 → u ≠ 14 → nbH u = nbD u)
            u (hU hu) hu13 hu14
        rw [heq]
        simp [hu13, hu14]
  rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_indicator_singleton, sum_indicator_singleton]
  by_cases h13 : 13 ∈ U <;> by_cases h14 : 14 ∈ U <;> simp [h13, h14] <;> omega

/-- 跨桥割边数分解：U=U₁∪U₂，4∈U₁，33∈U₂ 时
cut(U)+2 = cut(U₁)+cut(U₂)（桥在两侧各计一次）。 -/
theorem cut_cross {U U1 U2 : Finset (Fin 34)} (hU : U = U1 ∪ U2)
    (hU1 : U1 ⊆ setH1) (hU2 : U2 ⊆ setH2) (h4 : 4 ∈ U1) (h33 : 33 ∈ U2) :
    StrongEquistability.cutCount H U + 2
      = StrongEquistability.cutCount H U1 + StrongEquistability.cutCount H U2 := by
  have hdisj : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (by decide : ∀ u, u ∈ setH1 → u ∈ setH2 → False) u (hU1 hu1) (hU2 hu2)
  have h33U : (33 : Fin 34) ∈ U := hU ▸ Finset.mem_union_right U1 h33
  have h4U : (4 : Fin 34) ∈ U := hU ▸ Finset.mem_union_left U2 h4
  have h33U1 : (33 : Fin 34) ∉ U1 :=
    fun h => (by decide : (33 : Fin 34) ∉ setH1) (hU1 h)
  have h4U2 : (4 : Fin 34) ∉ U2 :=
    fun h => (by decide : (4 : Fin 34) ∉ setH2) (hU2 h)
  rw [cutCount_eq_sum_countP (fun a b => adjH) (by decide) U,
    cutCount_eq_sum_countP (fun a b => adjH) (by decide) U1,
    cutCount_eq_sum_countP (fun a b => adjH) (by decide) U2, hU,
    Finset.sum_union hdisj]
  have hper1 : ∀ u ∈ U1, (nbH u).countP (· ∉ U1 ∪ U2)
      + (if u = 4 then 1 else 0) = (nbH u).countP (· ∉ U1) := by
    intro u hu
    by_cases hu4 : u = 4
    · subst hu4
      rw [show nbH 4 = [10, 11, 33] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h10 : 10 ∈ U1 <;> by_cases h11 : 11 ∈ U1 <;>
        simp [h10, h11, h33, h33U1,
          show (10 : Fin 34) ∉ U2 from
            fun h => (by decide : (10 : Fin 34) ∉ setH2) (hU2 h),
          show (11 : Fin 34) ∉ U2 from
            fun h => (by decide : (11 : Fin 34) ∉ setH2) (hU2 h)]
    · have h33nb : (33 : Fin 34) ∉ nbH u :=
        (by decide : ∀ u, u ∈ setH1 → u ≠ 4 → 33 ∉ nbH u) u (hU1 hu) hu4
      have hcong : (nbH u).countP (· ∉ U1 ∪ U2) = (nbH u).countP (· ∉ U1) := by
        apply List.countP_congr
        intro x hx
        have hx33 : x ≠ 33 := fun h => h33nb (h ▸ hx)
        have hiff : (x ∉ U1 ∪ U2) ↔ x ∉ U1 := by
          simp only [Finset.mem_union, not_or]
          constructor
          · rintro ⟨h1, -⟩
            exact h1
          · intro h1
            refine ⟨h1, fun hx2 => ?_⟩
            have hxH2 := hU2 hx2
            have hxu : ∀ u, u ∈ setH1 → ∀ x ∈ nbH u, x ∈ setH2 → x = 33 := by decide
            exact hx33 (hxu u (hU1 hu) x hx hxH2)
        simp only [decide_eq_true_eq, hiff]
      rw [hcong]
      simp [hu4]
  have hper2 : ∀ u ∈ U2, (nbH u).countP (· ∉ U1 ∪ U2)
      + (if u = 33 then 1 else 0) = (nbH u).countP (· ∉ U2) := by
    intro u hu
    by_cases hu33 : u = 33
    · subst hu33
      rw [show nbH 33 = [4, 13, 14] from rfl]
      simp only [List.countP_cons, List.countP_nil]
      by_cases h13 : 13 ∈ U2 <;> by_cases h14 : 14 ∈ U2 <;>
        simp [h13, h14, h4, h4U2,
          show (13 : Fin 34) ∉ U1 from
            fun h => (by decide : (13 : Fin 34) ∉ setH1) (hU1 h),
          show (14 : Fin 34) ∉ U1 from
            fun h => (by decide : (14 : Fin 34) ∉ setH1) (hU1 h)]
    · have h4nb : (4 : Fin 34) ∉ nbH u :=
        (by decide : ∀ u, u ∈ setH2 → u ≠ 33 → 4 ∉ nbH u) u (hU2 hu) hu33
      have hcong : (nbH u).countP (· ∉ U1 ∪ U2) = (nbH u).countP (· ∉ U2) := by
        apply List.countP_congr
        intro x hx
        have hx4 : x ≠ 4 := fun h => h4nb (h ▸ hx)
        have hiff : (x ∉ U1 ∪ U2) ↔ x ∉ U2 := by
          simp only [Finset.mem_union, not_or]
          constructor
          · rintro ⟨-, h2⟩
            exact h2
          · intro h2
            refine ⟨fun hx1 => ?_, h2⟩
            have hxH1 := hU1 hx1
            have hxu : ∀ u, u ∈ setH2 → ∀ x ∈ nbH u, x ∈ setH1 → x = 4 := by decide
            exact hx4 (hxu u (hU2 hu) x hx hxH1)
        simp only [decide_eq_true_eq, hiff]
      rw [hcong]
      simp [hu33]
  have hsum1 : (∑ u ∈ U1, (nbH u).countP (· ∉ U1 ∪ U2)) + 1
      = ∑ u ∈ U1, (nbH u).countP (· ∉ U1) := by
    rw [← Finset.sum_congr rfl hper1, Finset.sum_add_distrib,
      sum_indicator_singleton]
    simp [h4]
  have hsum2 : (∑ u ∈ U2, (nbH u).countP (· ∉ U1 ∪ U2)) + 1
      = ∑ u ∈ U2, (nbH u).countP (· ∉ U2) := by
    rw [← Finset.sum_congr rfl hper2, Finset.sum_add_distrib,
      sum_indicator_singleton]
    simp [h33]
  omega

/-- Heawood 二分部的侧别函数（p 侧 false，q 侧 true，q₀=33）。 -/
def sideB : Fin 34 → Bool := fun v => match v.val with
  | 7 => true | 8 => true | 9 => true | 10 => true | 11 => true | 12 => true
  | 33 => true | _ => false

/-- 五环上二染色不可能。 -/
theorem pentagon_contra {U : Finset (Fin 34)} {col : Fin 34 → Bool}
    (hcol : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v)
    {a b c d e : Fin 34} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (he : e ∈ U) (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hde : H.Adj d e) (hea : H.Adj e a) : False := by
  have h1 := hcol a ha b hb hab
  have h2 := hcol b hb c hc hbc
  have h3 := hcol c hc d hd hcd
  have h4 := hcol d hd e he hde
  have h5 := hcol e he a ha hea
  cases hca : col a <;> cases hcb : col b <;> cases hcc : col c <;>
    cases hcd' : col d <;> cases hce : col e <;> simp_all

/-- D 中两个 v 五边形之一完整落在 U 内（至多缺一个 D 点时），与二染色矛盾。 -/
theorem D_pentagon_contra {U : Finset (Fin 34)} (hU : U ⊆ setH2)
    {col : Fin 34 → Bool}
    (hcol : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v)
    (hbig : 19 ≤ #(U \ {33})) : False := by
  have hU'D : U \ {33} ⊆ setD := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu
    exact (by decide : ∀ u, u ∈ setH2 → u ≠ 33 → u ∈ setD) u (hU hu.1) hu.2
  have hcardW : #(setD \ (U \ {33})) ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hU'D, show #setD = 20 by decide]
    omega
  obtain ⟨x, hxsub⟩ : ∃ x, setD \ (U \ {33}) ⊆ {x} := by
    by_cases hne : (setD \ (U \ {33})).Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, fun y hy => ?_⟩
      simp only [Finset.mem_singleton]
      by_contra hyx
      have hsub : {x, y} ⊆ setD \ (U \ {33}) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hyx)] at hcard
      omega
    · exact ⟨13, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩
  have hmemU : ∀ y ∈ setD, y ≠ x → y ∈ U := by
    intro y hyD hyx
    by_contra hyU
    have hyU' : y ∉ U \ {33} := fun h => hyU ((Finset.mem_sdiff.mp h).1)
    have hyW : y ∈ setD \ (U \ {33}) := Finset.mem_sdiff.mpr ⟨hyD, hyU'⟩
    have := hxsub hyW
    simp only [Finset.mem_singleton] at this
    exact hyx this
  by_cases hx : x ∈ [23, 25, 27, 29, 31]
  · have hxodd : x ∉ [24, 26, 28, 30, 32] :=
      (by decide : ∀ x : Fin 34, x ∈ [23, 25, 27, 29, 31] → x ∉ [24, 26, 28, 30, 32]) x hx
    exact pentagon_contra hcol
      (hmemU 24 (by decide) (fun h => hxodd (h ▸ by simp)))
      (hmemU 26 (by decide) (fun h => hxodd (h ▸ by simp)))
      (hmemU 28 (by decide) (fun h => hxodd (h ▸ by simp)))
      (hmemU 30 (by decide) (fun h => hxodd (h ▸ by simp)))
      (hmemU 32 (by decide) (fun h => hxodd (h ▸ by simp)))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pentagon_contra hcol
      (hmemU 23 (by decide) (fun h => hx (h ▸ by simp)))
      (hmemU 25 (by decide) (fun h => hx (h ▸ by simp)))
      (hmemU 27 (by decide) (fun h => hx (h ▸ by simp)))
      (hmemU 29 (by decide) (fun h => hx (h ▸ by simp)))
      (hmemU 31 (by decide) (fun h => hx (h ▸ by simp)))
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- 至多两点的集合内边数小于点数。 -/
theorem ecount_lt_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}
    (hne : U.Nonempty) (hcard : #U ≤ 2) : ecount G U < #U := by
  have hterm : ∀ u ∈ U, #(G.neighborFinset u ∩ U) ≤ #U - 1 := by
    intro u hu
    have hsub : G.neighborFinset u ∩ U ⊆ U.erase u := by
      intro x hx
      simp only [Finset.mem_inter, mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨fun h => by
        subst h
        exact G.irrefl hx.1, hx.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at hle
    exact hle
  have hsum := sum_neighbor_inter (G := G) U
  have hle : (∑ u ∈ U, #(G.neighborFinset u ∩ U)) ≤ #U * (#U - 1) := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hpos : 0 < #U := Finset.card_pos.mpr hne
  have hcases : #U = 1 ∨ #U = 2 := by omega
  have hbound : 2 * ecount G U ≤ #U * (#U - 1) := by omega
  rcases hcases with h | h <;> rw [h] at hbound ⊢ <;> norm_num at hbound <;>
    omega

/-- H₁ 情形：U⊆H₁、含环（内边数≥点数）、割≤3、二染色，不可能。 -/
theorem H1_case {U : Finset (Fin 34)} (hU : U ⊆ setH1) (hne : U.Nonempty)
    (hE : #U ≤ ecount H U) (hcut : StrongEquistability.cutCount H U ≤ 3)
    {col : Fin 34 → Bool}
    (hcol : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) : False := by
  have hH1B : setH1 ⊆ setB := by decide
  have hUB : U ⊆ setB := hU.trans hH1B
  have hdegB : ∀ u ∈ setB, gB.degree u = 3 := by
    intro u hu
    rw [degree_eq_of_adj (fun a b => adjB) ((by decide : ∀ a, (nbB a).Nodup) u)]
    exact (by decide : ∀ u, u ∈ setB → (nbB u).length = 3) u hu
  have hcardU : #U < 14 := by
    have hle := Finset.card_le_card hU
    rw [show #setH1 = 13 by decide] at hle
    omega
  by_cases hab : 0 ∈ U ∧ 6 ∈ U
  · obtain ⟨h0, h6⟩ := hab
    have hcutB : StrongEquistability.cutCount gB U ≤ 5 := by
      have h := cutB_eq_cutH hU
      simp [h0, h6] at h
      omega
    -- 按 col 与 sideB 是否一致把 U 分成两部分，B 中无边跨越。
    set U0 := U.filter (fun u => col u = sideB u) with hU0def
    set U1 := U.filter (fun u => col u ≠ sideB u) with hU1def
    have hUeq : U = U0 ∪ U1 := by
      ext u
      simp only [hU0def, hU1def, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        by_cases h : col u = sideB u
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      simp only [hU0def, Finset.mem_filter] at hu0
      simp only [hU1def, Finset.mem_filter] at hu1
      exact hu1.2 hu0.2
    have hno : ∀ u ∈ U0, ∀ v ∈ U1, ¬ gB.Adj u v := by
      intro u hu0 v hu1 hadj
      simp only [hU0def, Finset.mem_filter] at hu0
      simp only [hU1def, Finset.mem_filter] at hu1
      have hadjH : H.Adj u v :=
        (by decide : ∀ u, u ∈ setH1 → ∀ v, v ∈ setH1 → v ∈ nbB u → v ∈ nbH u)
          u (hU hu0.1) v (hU hu1.1) hadj
      have hcolne := hcol u hu0.1 v hu1.1 hadjH
      have hsidene : sideB u ≠ sideB v :=
        (by decide : ∀ u v, v ∈ nbB u → sideB u ≠ sideB v) u v hadj
      cases hca : col u <;> cases hsa : sideB u <;> cases hcb : col v <;>
        cases hsb : sideB v <;>
        rw [hca, hsa] at hu0 <;> rw [hcb, hsb] at hu1 <;>
        rw [hca, hcb] at hcolne <;> rw [hsa, hsb] at hsidene <;>
        first
          | exact absurd hu0.2 (by decide)
          | exact absurd hu1.2 (by decide)
          | exact absurd hcolne (by decide)
          | exact absurd hsidene (by decide)
    have hcutpart := cut_union_noedge hdisj hno
    rw [← hUeq] at hcutpart
    have hs0 : sideB 0 = false := rfl
    have hs6 : sideB 6 = false := rfl
    have hcol06 : col 0 ≠ col 6 := hcol 0 h0 6 h6 (by decide)
    have hne0 : U0.Nonempty ∧ U1.Nonempty := by
      by_cases hc0 : col 0 = false
      · have h6U1 : 6 ∈ U1 := by
          simp only [hU1def, Finset.mem_filter]
          refine ⟨h6, ?_⟩
          rw [hs6]
          intro h
          exact hcol06 (by rw [hc0, h])
        exact ⟨⟨0, by
          simp only [hU0def, Finset.mem_filter]
          exact ⟨h0, by rw [hc0, hs0]⟩⟩, ⟨6, h6U1⟩⟩
      · have hc0' : col 0 = true := by
          cases h : col 0 with
          | false => exact absurd h hc0
          | true => rfl
        have h6U0 : 6 ∈ U0 := by
          simp only [hU0def, Finset.mem_filter]
          refine ⟨h6, ?_⟩
          rw [hs6]
          cases h : col 6 with
          | false => rfl
          | true => exact absurd (by rw [hc0', h]) hcol06
        exact ⟨⟨6, h6U0⟩, ⟨0, by
          simp only [hU1def, Finset.mem_filter]
          exact ⟨h0, by rw [hc0', hs0]; decide⟩⟩⟩
    have hsub0 : U0 ⊆ setB := (Finset.filter_subset _ _).trans hUB
    have hsub1 : U1 ⊆ setB := (Finset.filter_subset _ _).trans hUB
    have hcard0 : #U0 < 14 := by
      have hsub : U0 ⊆ setB := hsub0
      have hlt : #U0 < #setB := by
        apply Finset.card_lt_card
        refine ⟨hsub, fun hsub' => ?_⟩
        have h33 : (33 : Fin 34) ∈ U0 := hsub' (by decide)
        have h33U : (33 : Fin 34) ∈ U := (Finset.filter_subset _ _ h33)
        exact (by decide : (33 : Fin 34) ∉ setH1) (hU h33U)
      rwa [show #setB = 14 by decide] at hlt
    have hcard1 : #U1 < 14 := by
      have hsub : U1 ⊆ setB := hsub1
      have hlt : #U1 < #setB := by
        apply Finset.card_lt_card
        refine ⟨hsub, fun hsub' => ?_⟩
        have h33 : (33 : Fin 34) ∈ U1 := hsub' (by decide)
        have h33U : (33 : Fin 34) ∈ U := (Finset.filter_subset _ _ h33)
        exact (by decide : (33 : Fin 34) ∉ setH1) (hU h33U)
      rwa [show #setB = 14 by decide] at hlt
    have hB0 := (B_props hsub0 (Finset.card_pos.mpr hne0.1) hcard0).1
    have hB1 := (B_props hsub1 (Finset.card_pos.mpr hne0.2) hcard1).1
    omega
  · -- a、b 不同时在 U：回到 B 中用割引理，补集只能是 {q₀}。
    have hcutB : StrongEquistability.cutCount gB U
        = StrongEquistability.cutCount H U := by
      rw [cutB_eq_cutH hU]
      simp [hab]
    have heqB := cut_add_two_ecount_of_deg3 (G := gB) (U := U)
      (fun u hu => hdegB u (hUB hu))
    have heqH := cut_add_two_ecount_of_deg3 (G := H) (U := U)
      (fun u _ => cubic u)
    have heB : #U ≤ ecount gB U := by omega
    obtain ⟨-, hB2⟩ := B_props hUB (Finset.card_pos.mpr hne) hcardU
    have hIne := hB2 (by omega)
    rcases hIne with h | h
    · omega
    · set W := setB \ U with hWdef
      have hcutW : StrongEquistability.cutCount gB W
          = StrongEquistability.cutCount gB U := by
        have hcompl := cut_compl (G := gB) U
        have hUcompl : Uᶜ = W ∪ (Finset.univ \ setB) := by
          ext u
          simp only [hWdef, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl,
            Finset.mem_univ, true_and]
          constructor
          · intro huU
            by_cases h2 : u ∈ setB
            · exact Or.inl ⟨h2, huU⟩
            · exact Or.inr h2
          · rintro (⟨-, huU⟩ | huB)
            · exact huU
            · intro huU
              exact huB (hUB huU)
        have hpart := cut_union_noedge (G := gB) (A := W)
          (B := Finset.univ \ setB) (by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            simp only [hWdef, Finset.mem_sdiff] at hu1
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu2
            exact hu2 hu1.1) (by
            intro u hu1 v hu2 hadj
            simp only [hWdef, Finset.mem_sdiff] at hu1
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu2
            exact hu2 ((by decide : ∀ u, u ∈ setB → ∀ v ∈ nbB u, v ∈ setB)
              u hu1.1 v hadj))
        have hrest : StrongEquistability.cutCount gB (Finset.univ \ setB) = 0 := by
          rw [StrongEquistability.cutCount]
          apply Finset.sum_eq_zero
          intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
          rw [neighborFinset_eq_of_adj (fun a b => adjB),
            (by decide : ∀ u, u ∉ setB → nbB u = []) u hu]
          simp
        rw [hUcompl, hpart, hrest, add_zero] at hcompl
        exact hcompl.symm
      have heqW := cut_add_two_ecount_of_deg3 (G := gB) (U := W)
        (fun u hu => hdegB u (Finset.mem_sdiff.mp hu).1)
      have hcardW : #W = 14 - #U := by
        rw [hWdef, Finset.card_sdiff_of_subset hUB, show #setB = 14 by decide]
      have h33W : (33 : Fin 34) ∈ W := by
        simp only [hWdef, Finset.mem_sdiff]
        exact ⟨by decide, fun h => (by decide : (33 : Fin 34) ∉ setH1) (hU h)⟩
      have hcardW' : #W + #U = 14 := by omega
      have hWltcut : #W < StrongEquistability.cutCount gB U := by omega
      have heWlt : ecount gB W < #W := by omega
      have hWle : #W ≤ 1 := by omega
      have hWeq : W = {33} := by
        have hcard1 : #W = 1 := by
          have := Finset.card_pos.mpr ⟨33, h33W⟩
          omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        rw [ha] at h33W
        simp only [Finset.mem_singleton] at h33W
        rw [ha, h33W]
      have hUeq : U = setH1 := by
        apply le_antisymm hU
        intro u hu
        by_contra huU
        have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨hH1B hu, huU⟩
        rw [hWeq] at huW
        simp only [Finset.mem_singleton] at huW
        rw [huW] at hu
        exact (by decide : (33 : Fin 34) ∉ setH1) hu
      exact hab ⟨by rw [hUeq]; decide, by rw [hUeq]; decide⟩

/-- H₂ 情形：U⊆H₂、含环、D 中 U\\{33} 割≤3、二染色，不可能。 -/
theorem H2_case {U : Finset (Fin 34)} (hU : U ⊆ setH2) (hne : U.Nonempty)
    (hE : #U ≤ ecount H U)
    (hcutD : StrongEquistability.cutCount gD (U \ {33}) ≤ 3)
    {col : Fin 34 → Bool}
    (hcol : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) : False := by
  have hU'D : U \ {33} ⊆ setD := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu
    exact (by decide : ∀ u, u ∈ setH2 → u ≠ 33 → u ∈ setD) u (hU hu.1) hu.2
  rcases D_props hU'D hcutD with hsmall | hbig
  · have hcard : #U ≤ 2 := by
      have hsub : U ⊆ insert 33 (U \ {33}) := by
        intro u hu
        by_cases h : u = 33
        · simp [h]
        · simp [hu, h]
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le 33 (U \ {33})
      omega
    have hlt := ecount_lt_of_card_le_two (G := H) hne hcard
    omega
  · exact D_pentagon_contra hU hcol hbig

/-- U 中从 H₁ 侧到 H₂ 侧的路必经桥，4、33 都在 U 中。 -/
theorem bridge_mem {U : Finset (Fin 34)}
    (hconn : (H.induce (U : Set (Fin 34))).Connected)
    {a b : Fin 34} (ha : a ∈ U ∩ setH1) (hb : b ∈ U ∩ setH2) :
    4 ∈ U ∧ 33 ∈ U := by
  have key : ∀ {x y : (U : Set (Fin 34))},
      (H.induce (U : Set (Fin 34))).Walk x y →
      x.val ∈ setH1 → y.val ∈ setH2 → 4 ∈ U ∧ 33 ∈ U := by
    intro x y p
    induction p with
    | nil =>
      intro hx hy
      exact absurd hy ((by decide : ∀ u, u ∈ setH1 → u ∉ setH2) _ hx)
    | @cons x z y hadj p ih =>
      intro hx hy
      by_cases hz : z.val ∈ setH1
      · exact ih hz hy
      · have hz2 : z.val ∈ setH2 := by
          have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) z.val
          tauto
        have hcross := (by decide : ∀ u, u ∈ setH1 → ∀ v, v ∈ setH2 →
          H.Adj u v → u = 4 ∧ v = 33) x.val hx z.val hz2 hadj
        constructor
        · have hxU : x.val ∈ U := Finset.mem_coe.mp x.property
          rwa [hcross.1] at hxU
        · have hzU : z.val ∈ U := Finset.mem_coe.mp z.property
          rwa [hcross.2] at hzU
  exact key (hconn ⟨a, (Finset.mem_inter.mp ha).1⟩
    ⟨b, (Finset.mem_inter.mp hb).1⟩).some
    (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2

/-- U 中到 4 的路给出 U∩H₁、U∩H₂ 内部到桥端点的可达性。 -/
theorem walk_cross {U : Finset (Fin 34)} {x y : (U : Set (Fin 34))}
    (p : (H.induce (U : Set (Fin 34))).Walk x y) (h4 : 4 ∈ U) (h33 : 33 ∈ U) :
    y.val = 4 →
    (∀ hx : x.val ∈ setH1,
      (H.induce ((U ∩ setH1 : Finset (Fin 34)) : Set (Fin 34))).Reachable
        ⟨4, Finset.mem_inter.mpr ⟨h4, by decide⟩⟩
        ⟨x.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp x.property, hx⟩⟩) ∧
    (∀ hx : x.val ∈ setH2,
      (H.induce ((U ∩ setH2 : Finset (Fin 34)) : Set (Fin 34))).Reachable
        ⟨33, Finset.mem_inter.mpr ⟨h33, by decide⟩⟩
        ⟨x.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp x.property, hx⟩⟩) := by
  induction p with
  | nil =>
    intro hy
    constructor
    · intro hx
      simpa only [hy] using
        (Reachable.refl (⟨4, Finset.mem_inter.mpr ⟨h4, by decide⟩⟩ :
          ((U ∩ setH1 : Finset (Fin 34)) : Set (Fin 34))))
    · intro hx
      rw [hy] at hx
      exact absurd hx (by decide)
  | @cons x z y hadj p ih =>
    intro hy
    obtain ⟨ih1, ih2⟩ := ih hy
    have hadjH : H.Adj x.val z.val := hadj
    constructor
    · intro hx
      by_cases hz : z.val ∈ setH1
      · refine (ih1 hz).trans ?_
        exact (show (H.induce ((U ∩ setH1 : Finset (Fin 34)) :
            Set (Fin 34))).Adj
          ⟨z.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp z.property, hz⟩⟩
          ⟨x.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp x.property, hx⟩⟩
          from hadjH.symm).reachable
      · have hz2 : z.val ∈ setH2 := by
          have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) z.val
          tauto
        have hx4 : x.val = 4 :=
          ((by decide : ∀ u, u ∈ setH1 → ∀ v, v ∈ setH2 →
            H.Adj u v → u = 4 ∧ v = 33) x.val hx z.val hz2 hadjH).1
        simpa only [hx4] using
          (Reachable.refl (⟨4, Finset.mem_inter.mpr ⟨h4, by decide⟩⟩ :
            ((U ∩ setH1 : Finset (Fin 34)) : Set (Fin 34))))
    · intro hx
      by_cases hz : z.val ∈ setH2
      · refine (ih2 hz).trans ?_
        exact (show (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
            Set (Fin 34))).Adj
          ⟨z.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp z.property, hz⟩⟩
          ⟨x.val, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp x.property, hx⟩⟩
          from hadjH.symm).reachable
      · have hz1 : z.val ∈ setH1 := by
          have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) z.val
          tauto
        have hx33 : x.val = 33 :=
          ((by decide : ∀ u, u ∈ setH1 → ∀ v, v ∈ setH2 →
            H.Adj u v → u = 4 ∧ v = 33) z.val hz1 x.val hx hadjH.symm).2
        simpa only [hx33] using
          (Reachable.refl (⟨33, Finset.mem_inter.mpr ⟨h33, by decide⟩⟩ :
            ((U ∩ setH2 : Finset (Fin 34)) : Set (Fin 34))))

/-- 接口：割性质。连通二部非空真子集 U 割至多 3 则 U 为单点。
按原文分 U⊆H₁、U⊆H₂、跨桥三情形；无环情形由三次图树割公式处理。 -/
theorem cut_property : ∀ U : Finset (Fin 34), U.Nonempty → U ≠ Finset.univ →
    (H.induce (U : Set (Fin 34))).Connected →
    (∃ col : Fin 34 → Bool, ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) →
    StrongEquistability.cutCount H U ≤ 3 → ∃ a, U = {a} := by
  intro U hne hproper hconn hcolEx hcut
  obtain ⟨col, hcol⟩ := hcolEx
  by_cases hacyc : (H.induce (U : Set (Fin 34))).IsAcyclic
  · exact StrongEquistability.eq_singleton_of_isTree_of_cutCount_le_three
      cubic U ⟨hconn, hacyc⟩ hcut
  · exfalso
    have hE : #U ≤ ecount H U :=
      ecount_ge_of_connected_not_acyclic hconn hacyc
    by_cases hU2empty : U ∩ setH2 = ∅
    · -- U⊆H₁ 情形。
      have hU : U ⊆ setH1 := by
        intro u hu
        by_contra hu1
        have hu2 : u ∈ setH2 := by
          have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) u
          tauto
        have : u ∈ U ∩ setH2 := Finset.mem_inter.mpr ⟨hu, hu2⟩
        rw [hU2empty] at this
        simp at this
      exact H1_case hU hne hE hcut hcol
    · by_cases hU1empty : U ∩ setH1 = ∅
      · -- U⊆H₂ 情形。
        have hU : U ⊆ setH2 := by
          intro u hu
          by_contra hu2
          have hu1 : u ∈ setH1 := by
            have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) u
            tauto
          have : u ∈ U ∩ setH1 := Finset.mem_inter.mpr ⟨hu, hu1⟩
          rw [hU1empty] at this
          simp at this
        have hcutD : StrongEquistability.cutCount gD (U \ {33}) ≤ 3 := by
          by_cases h33 : 33 ∈ U
          · have h := cutD_add_one_le_cutH hU h33
            omega
          · have hUD : U ⊆ setD := by
              intro u hu
              exact (by decide : ∀ u, u ∈ setH2 → u ≠ 33 → u ∈ setD)
                u (hU hu) (fun h => h33 (h ▸ hu))
            have hsdiff : U \ {33} = U := by
              ext u
              simp only [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨hu, -⟩
                exact hu
              · intro hu
                exact ⟨hu, fun h => h33 (h ▸ hu)⟩
            rw [hsdiff]
            have h := cutH_eq_cutD_add hUD
            omega
        exact H2_case hU hne hE hcutD hcol
      · -- 跨桥情形：U₁=U∩H₁、U₂=U∩H₂ 均非空。
        obtain ⟨a, ha⟩ : (U ∩ setH1).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hU1empty
        obtain ⟨b, hb⟩ : (U ∩ setH2).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hU2empty
        obtain ⟨h4U, h33U⟩ := bridge_mem hconn ha hb
        have h4U1 : 4 ∈ U ∩ setH1 :=
          Finset.mem_inter.mpr ⟨h4U, by decide⟩
        have h33U2 : 33 ∈ U ∩ setH2 :=
          Finset.mem_inter.mpr ⟨h33U, by decide⟩
        have hUeq : U = (U ∩ setH1) ∪ (U ∩ setH2) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hu
            have h := (by decide : ∀ u, u ∈ setH1 ∨ u ∈ setH2) u
            tauto
          · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
        have hconn1 : (H.induce ((U ∩ setH1 : Finset (Fin 34)) :
            Set (Fin 34))).Connected := by
          haveI : Nonempty ((U ∩ setH1 : Finset (Fin 34)) : Set (Fin 34)) :=
            ⟨⟨a, ha⟩⟩
          refine ⟨fun p q => ?_⟩
          have hp : (H.induce ((U ∩ setH1 : Finset (Fin 34)) :
              Set (Fin 34))).Reachable
              ⟨4, Finset.mem_inter.mpr ⟨h4U, by decide⟩⟩ p := by
            have h := (walk_cross (hconn ⟨p.val,
              (Finset.mem_inter.mp (Finset.mem_coe.mp p.property)).1⟩
              ⟨4, h4U⟩).some h4U h33U rfl).1
              (Finset.mem_inter.mp (Finset.mem_coe.mp p.property)).2
            exact h
          have hq : (H.induce ((U ∩ setH1 : Finset (Fin 34)) :
              Set (Fin 34))).Reachable
              ⟨4, Finset.mem_inter.mpr ⟨h4U, by decide⟩⟩ q := by
            have h := (walk_cross (hconn ⟨q.val,
              (Finset.mem_inter.mp (Finset.mem_coe.mp q.property)).1⟩
              ⟨4, h4U⟩).some h4U h33U rfl).1
              (Finset.mem_inter.mp (Finset.mem_coe.mp q.property)).2
            exact h
          exact hp.symm.trans hq
        have hconn2 : (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
            Set (Fin 34))).Connected := by
          haveI : Nonempty ((U ∩ setH2 : Finset (Fin 34)) : Set (Fin 34)) :=
            ⟨⟨b, hb⟩⟩
          refine ⟨fun p q => ?_⟩
          have hp : (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
              Set (Fin 34))).Reachable
              ⟨33, Finset.mem_inter.mpr ⟨h33U, by decide⟩⟩ p := by
            have h := (walk_cross (hconn ⟨p.val,
              (Finset.mem_inter.mp (Finset.mem_coe.mp p.property)).1⟩
              ⟨4, h4U⟩).some h4U h33U rfl).2
              (Finset.mem_inter.mp (Finset.mem_coe.mp p.property)).2
            exact h
          have hq : (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
              Set (Fin 34))).Reachable
              ⟨33, Finset.mem_inter.mpr ⟨h33U, by decide⟩⟩ q := by
            have h := (walk_cross (hconn ⟨q.val,
              (Finset.mem_inter.mp (Finset.mem_coe.mp q.property)).1⟩
              ⟨4, h4U⟩).some h4U h33U rfl).2
              (Finset.mem_inter.mp (Finset.mem_coe.mp q.property)).2
            exact h
          exact hp.symm.trans hq
        have hcutcross := cut_cross hUeq Finset.inter_subset_right
          Finset.inter_subset_right h4U1 h33U2
        have hcutH1 : StrongEquistability.cutCount H (U ∩ setH1)
            = StrongEquistability.cutCount gH1 (U ∩ setH1) + 1 :=
          cutH_eq_cutH1_add_one Finset.inter_subset_right h4U1
        by_cases hacyc2 : (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
            Set (Fin 34))).IsAcyclic
        · -- U₂ 是树：其割至少 3，故 U₁ 内部割至多 1，H₁ 无桥迫使 U₁=H₁，
          -- 与二染色矛盾（H₁ 含五环）。
          have htree2 : (H.induce ((U ∩ setH2 : Finset (Fin 34)) :
              Set (Fin 34))).IsTree := ⟨hconn2, hacyc2⟩
          have hcut2 := StrongEquistability.cutCount_eq_card_add_two_of_isTree
            cubic (U ∩ setH2) htree2
          have hcard2 : 1 ≤ #(U ∩ setH2) :=
            Finset.card_pos.mpr ⟨b, hb⟩
          have hcutH1le : StrongEquistability.cutCount gH1 (U ∩ setH1) ≤ 1 := by
            omega
          by_cases hU1eq : U ∩ setH1 = setH1
          · have hmemU : ∀ y ∈ ([0, 6, 8, 1, 7] : List (Fin 34)), y ∈ U := by
              intro y hy
              have hyH1 : y ∈ setH1 := by
                fin_cases hy <;> decide
              have hyU1 : y ∈ U ∩ setH1 := by rw [hU1eq]; exact hyH1
              exact (Finset.mem_inter.mp hyU1).1
            exact pentagon_contra hcol
              (hmemU 0 (by simp)) (hmemU 6 (by simp)) (hmemU 8 (by simp))
              (hmemU 1 (by simp)) (hmemU 7 (by simp))
              (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hcard1 : #(U ∩ setH1) < 13 := by
              have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := setH1))
              rw [show #setH1 = 13 by decide] at hle
              rcases lt_or_eq_of_le hle with h | h
              · exact h
              · exfalso
                apply hU1eq
                apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := U) (s₂ := setH1))
                rw [show #setH1 = 13 by decide, h]
            have hge := H1_props Finset.inter_subset_right (Finset.card_pos.mpr ⟨a, ha⟩) hcard1
            omega
        · -- U₂ 含环：D 割引理经 H₂ 情形给出矛盾。
          have hE2 : #(U ∩ setH2) ≤ ecount H (U ∩ setH2) :=
            ecount_ge_of_connected_not_acyclic hconn2 hacyc2
          have hcutD : StrongEquistability.cutCount gD
              ((U ∩ setH2) \ {33}) ≤ 3 := by
            have h := cutD_add_one_le_cutH Finset.inter_subset_right h33U2
            omega
          exact H2_case Finset.inter_subset_right ⟨b, hb⟩ hE2 hcutD
            (fun u hu v hv hadj =>
              hcol u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hadj)

end SeH
