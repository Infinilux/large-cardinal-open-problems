import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# 连续图松弛间隙：整题形式化

原文：`adjacent-math/continuous-graph-relaxation/paper/RelaxationGaps.md`
（单位边长度量图 Γ(G) 的两个松弛间隙界）。仓库原有
`lean/RelaxationCore.lean` 只是抽象计数核心，原文自认完整度量图
形式化未做；本文件新做整题。

编码：Γ(G) 的点为顶点，或某条有向边 `x→y` 内部参数 `t∈(0,1)`
处（`(x,y,t)` 与 `(y,x,1-t)` 是同一点的两种写法，下面的距离公式
使两者距离为 0）。每点有附着端点集 `att`：顶点 `v` 附着 `(v,0)`，
边内点附着 `(x,t)`、`(y,1-t)`。距离 `cgr_d` 为「同边直达距离」与
「经附着端点、中间走图距离 `edist`」两者的最小值，即单位边长
最短路距离；不同连通分支间 `edist=⊤`，距离为 `⊤`。

覆盖范围（原文全部结论）：
- §1：`β(G) ≤ 2·β₁(Γ(G))`（`cgr_beta_le`）；比值上确界为 2，
  偶数完全图 `K_{2m}` 的 `β=2m-1`、`β₁=m`，比值 `2-1/m`
  （`cgr_beta_complete_even`、`cgr_beta1_complete_even`、
  `cgr_beta_ratio_le`、`cgr_beta_ratio_approx`）。
- §2：`n≥2` 时 `α₁(Γ(G))/α(G) ≤ ⌊n/2⌋`（`cgr_alpha_ratio_le`），
  含打包界 `α₁≤n`、有边时 `α₁≤n-1`、完全图打包为匹配中点；
  `K_n` 达到界，`α₁(Γ(K_n))=⌊n/2⌋`（`cgr_alpha1_complete`）；
  `n=1` 时比值为 1（`cgr_alpha1_complete_one` 一带），说明 `n≥2` 必需。
- §3 范围说明、§4 已知结果（Hartmann 恒等式等）原文明确不算新结果，
  不在结论之列。
- `noncomputable` 仅因 `edist`、`ENNReal.ofReal`、`sSup`/`sInf` 与
  经典判定（`cgr_R` 的 filter）等定义本身不可计算，无
  noncomputable 构造实例。
-/

namespace Cgr

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Γ(G) 的点：顶点，或有向边 `x→y` 内部参数 `t∈(0,1)` 处。 -/
inductive Pt where
  | vert (v : V)
  | edge (x y : V) (h : G.Adj x y) (t : ℝ) (h0 : 0 < t) (h1 : t < 1)

/-- 附着端点及到该端点的距离。 -/
def cgr_att : Pt G → List (V × NNReal)
  | .vert v => [(v, 0)]
  | .edge x y _ t h0 h1 => [(x, ⟨t, h0.le⟩), (y, ⟨1 - t, by linarith⟩)]

/-- 支撑顶点集：顶点本身，或所在边的两端点。 -/
def cgr_supp (p : Pt G) : Finset V := ((cgr_att G p).map Prod.fst).toFinset

/-- 经附着端点 `a`、`b` 的路长。 -/
noncomputable def cgr_term (a b : V × NNReal) : ENNReal :=
  (a.2 : ENNReal) + (G.edist a.1 b.1 : ENNReal) + (b.2 : ENNReal)

/-- 同一条边内部的直达距离；不在同一边上时为 `⊤`。 -/
noncomputable def cgr_direct : Pt G → Pt G → ENNReal
  | .edge x y _ t _ _, .edge x' y' _ s _ _ =>
      if x' = x ∧ y' = y then ENNReal.ofReal |t - s|
      else if x' = y ∧ y' = x then ENNReal.ofReal |t - (1 - s)|
      else ⊤
  | _, _ => ⊤

/-- 有限列表的最小值，空列表为 `⊤`。 -/
def cgr_minList : List ENNReal → ENNReal
  | [] => ⊤
  | x :: xs => min x (cgr_minList xs)

theorem cgr_minList_le_of_mem {l : List ENNReal} {x : ENNReal}
    (hx : x ∈ l) : cgr_minList l ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hx)

theorem cgr_le_minList {l : List ENNReal} {c : ENNReal}
    (h : ∀ x ∈ l, c ≤ x) : c ≤ cgr_minList l := by
  induction l with
  | nil => exact le_top
  | cons y ys ih =>
      exact le_min (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem cgr_exists_le_of_minList_le {l : List ENNReal} {c : ENNReal}
    (hc : c < ⊤) (h : cgr_minList l ≤ c) : ∃ x ∈ l, x ≤ c := by
  induction l with
  | nil => exact absurd h (not_le.mpr hc)
  | cons y ys ih =>
      by_cases hy : y ≤ c
      · exact ⟨y, by simp, hy⟩
      · have h' : cgr_minList ys ≤ c := by
          have := h
          simp only [cgr_minList, min_le_iff] at this
          rcases this with h1 | h1
          · exact absurd h1 hy
          · exact h1
        obtain ⟨x, hx, hxc⟩ := ih h'
        exact ⟨x, by simp [hx], hxc⟩

/-- Γ(G) 上的最短路距离。 -/
noncomputable def cgr_d (p q : Pt G) : ENNReal :=
  min (cgr_direct G p q)
    (cgr_minList ((cgr_att G p ×ˢ cgr_att G q).map
      fun ab => cgr_term G ab.1 ab.2))

/-- 独立集。 -/
def cgr_indep (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y

/-- 顶点覆盖。 -/
def cgr_cover (s : Finset V) : Prop :=
  ∀ x y, G.Adj x y → x ∈ s ∨ y ∈ s

/-- 连续独立集：两两距离至少 2。 -/
def cgr_packing (I : Finset (Pt G)) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, p ≠ q → 2 ≤ cgr_d G p q

/-- 半径 1 球覆盖的中心集。 -/
def cgr_ballCover (P : Finset (Pt G)) : Prop :=
  ∀ q, ∃ p ∈ P, cgr_d G p q ≤ 1

/-- 独立数 α(G)。 -/
noncomputable def cgr_alpha : ℕ := sSup {k | ∃ s, cgr_indep G s ∧ s.card = k}

/-- 顶点覆盖数 β(G)。 -/
noncomputable def cgr_beta : ℕ := sInf {k | ∃ s, cgr_cover G s ∧ s.card = k}

/-- 连续独立数 α₁(Γ(G))。 -/
noncomputable def cgr_alpha1 : ℕ := sSup {k | ∃ I, cgr_packing G I ∧ I.card = k}

/-- 半径 1 球覆盖数 β₁(Γ(G))。 -/
noncomputable def cgr_beta1 : ℕ := sInf {k | ∃ P, cgr_ballCover G P ∧ P.card = k}

theorem cgr_card_supp_le (p : Pt G) : (cgr_supp G p).card ≤ 2 := by
  refine le_trans (List.toFinset_card_le _) ?_
  cases p <;> simp [cgr_att]

theorem cgr_supp_vert (v : V) : cgr_supp G (.vert v) = {v} := by
  simp [cgr_supp, cgr_att]

theorem cgr_supp_edge (x y : V) (h : G.Adj x y) (t : ℝ) (h0 : 0 < t)
    (h1 : t < 1) : cgr_supp G (.edge x y h t h0 h1) = {x, y} := by
  simp [cgr_supp, cgr_att]

theorem cgr_mem_supp_iff {p : Pt G} {z : V} :
    z ∈ cgr_supp G p ↔ ∃ a ∈ cgr_att G p, a.1 = z := by
  simp [cgr_supp]

/-- 每点有距离至多 1/2 的附着端点。 -/
theorem cgr_exists_att_le_half (p : Pt G) :
    ∃ a ∈ cgr_att G p, a.2 ≤ 1 / 2 := by
  cases p with
  | vert v => exact ⟨(v, 0), by simp [cgr_att], by norm_num⟩
  | edge x y h t h0 h1 =>
      by_cases ht : t ≤ 1 / 2
      · exact ⟨(x, ⟨t, h0.le⟩), by simp [cgr_att], ht⟩
      · refine ⟨(y, ⟨1 - t, by linarith⟩), by simp [cgr_att], ?_⟩
        show (1 - t : ℝ) ≤ 1 / 2
        linarith

/-- 经附着端点的路长是距离的上界。 -/
theorem cgr_d_le_term {p q : Pt G} {a b : V × NNReal}
    (ha : a ∈ cgr_att G p) (hb : b ∈ cgr_att G q) :
    cgr_d G p q ≤ cgr_term G a b :=
  le_trans (min_le_right _ _)
    (cgr_minList_le_of_mem (List.mem_map.mpr
      ⟨(a, b), List.mem_product.mpr ⟨ha, hb⟩, rfl⟩))

/-- 直达与经端点两路都至少 `c`，则距离至少 `c`。 -/
theorem cgr_le_d {p q : Pt G} {c : ENNReal} (hd : c ≤ cgr_direct G p q)
    (ht : ∀ a ∈ cgr_att G p, ∀ b ∈ cgr_att G q, c ≤ cgr_term G a b) :
    c ≤ cgr_d G p q :=
  le_min hd (cgr_le_minList fun x hx => by
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx
    exact ht ab.1 (List.mem_product.mp hab).1 ab.2
      (List.mem_product.mp hab).2)

theorem cgr_one_le_edist_coe {u v : V} (h : u ≠ v) :
    (1 : ENNReal) ≤ (G.edist u v : ENNReal) := by
  have h1 : (1 : ℕ∞) ≤ G.edist u v :=
    Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne h)
  exact_mod_cast h1

/-- 附着端点不同时，经端点路长至少 `1 + b.2`。 -/
theorem cgr_term_ge {a b : V × NNReal} (h : a.1 ≠ b.1) :
    1 + (b.2 : ENNReal) ≤ cgr_term G a b := by
  unfold cgr_term
  have h1 := cgr_one_le_edist_coe G h
  calc (1 : ENNReal) + (b.2 : ENNReal)
      = 0 + 1 + (b.2 : ENNReal) := by ring
    _ ≤ (a.2 : ENNReal) + (G.edist a.1 b.1 : ENNReal) + (b.2 : ENNReal) := by
        exact add_le_add (add_le_add bot_le h1) le_rfl

/-- 距离顶点 `z` 小于 1，则 `z` 是附着端点且偏移不超过该距离。 -/
theorem cgr_near_vertex {p : Pt G} {z : V} {c : ENNReal}
    (hc : c < 1) (hd : cgr_d G p (.vert z) ≤ c) :
    ∃ a ∈ cgr_att G p, a.1 = z ∧ (a.2 : ENNReal) ≤ c := by
  have hdir : cgr_direct G p (.vert z) = ⊤ := by
    cases p <;> rfl
  have hmin : min (⊤ : ENNReal)
        (cgr_minList ((cgr_att G p ×ˢ cgr_att G (.vert z)).map
          fun ab => cgr_term G ab.1 ab.2))
      = cgr_minList ((cgr_att G p ×ˢ cgr_att G (.vert z)).map
          fun ab => cgr_term G ab.1 ab.2) :=
    min_eq_right le_top
  rw [cgr_d, hdir, hmin] at hd
  obtain ⟨x, hx, hxc⟩ := cgr_exists_le_of_minList_le
    (lt_of_lt_of_le hc le_top) hd
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ha, hb⟩ := List.mem_product.mp hab
  simp only [cgr_att, List.mem_singleton] at hb
  refine ⟨ab.1, ha, ?_, ?_⟩
  · by_contra hne
    have hge := cgr_term_ge G (a := ab.1) (b := ab.2) (by rw [hb]; exact hne)
    rw [hb] at hge hxc
    have h1 : (1 : ENNReal) ≤ c := le_trans (by simpa using hge) hxc
    exact absurd h1 (not_le.mpr hc)
  · refine le_trans ?_ hxc
    unfold cgr_term
    rw [hb]
    simp [add_assoc]

theorem cgr_near_vertex_le_half {p : Pt G} {z : V}
    (hd : cgr_d G p (.vert z) ≤ ((1 / 2 : NNReal) : ENNReal)) :
    ∃ a ∈ cgr_att G p, a.1 = z ∧ a.2 ≤ 1 / 2 := by
  obtain ⟨a, ha, hz, hle⟩ := cgr_near_vertex G
    (by exact_mod_cast (by norm_num : (1 / 2 : NNReal) < 1)) hd
  exact ⟨a, ha, hz, by exact_mod_cast hle⟩

theorem cgr_near_vertex_lt_half {p : Pt G} {z : V}
    (hd : cgr_d G p (.vert z) < ((1 / 2 : NNReal) : ENNReal)) :
    ∃ a ∈ cgr_att G p, a.1 = z ∧ a.2 < 1 / 2 := by
  obtain ⟨a, ha, hz, hle⟩ := cgr_near_vertex (c := cgr_d G p (.vert z)) G
    (lt_trans hd (by exact_mod_cast (by norm_num : (1 / 2 : NNReal) < 1)))
    le_rfl
  exact ⟨a, ha, hz, by exact_mod_cast lt_of_le_of_lt hle hd⟩

/-- 同一附着顶点处拼接：距离至多两偏移之和。 -/
theorem cgr_d_le_add_of_same {p q : Pt G} {a b : V × NNReal}
    (ha : a ∈ cgr_att G p) (hb : b ∈ cgr_att G q) (h : a.1 = b.1) :
    cgr_d G p q ≤ (a.2 : ENNReal) + (b.2 : ENNReal) := by
  refine le_trans (cgr_d_le_term G ha hb) ?_
  unfold cgr_term
  rw [h]
  simp

/-- 边 `xy` 的中点。 -/
noncomputable def cgr_mid {x y : V} (h : G.Adj x y) : Pt G :=
  .edge x y h (1 / 2) (by norm_num) (by norm_num)

theorem cgr_mid_att_mem {x y : V} (h : G.Adj x y) :
    (x, 1 / 2) ∈ cgr_att G (cgr_mid G h) ∧
    (y, 1 / 2) ∈ cgr_att G (cgr_mid G h) := by
  constructor
  · simp only [cgr_att, cgr_mid, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    left
    congr 1
  · simp only [cgr_att, cgr_mid, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    right
    congr 1
    ext
    show (1 / 2 : ℝ) = 1 - 1 / 2
    norm_num

theorem cgr_mid_att {x y : V} (h : G.Adj x y) {a : V × NNReal}
    (ha : a ∈ cgr_att G (cgr_mid G h)) :
    (a.1 = x ∨ a.1 = y) ∧ a.2 = 1 / 2 := by
  simp only [cgr_att, cgr_mid, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨Or.inl rfl, by ext; rfl⟩
  · refine ⟨Or.inr rfl, by ext; show (1 - 1 / 2 : ℝ) = 1 / 2; norm_num⟩

theorem cgr_supp_mid {x y : V} (h : G.Adj x y) :
    cgr_supp G (cgr_mid G h) = {x, y} :=
  cgr_supp_edge G x y h _ _ _

theorem cgr_alpha_le {s : Finset V} (hs : cgr_indep G s) :
    s.card ≤ cgr_alpha G :=
  le_csSup ⟨Fintype.card V, fun k hk => by
    obtain ⟨t, -, rfl⟩ := hk
    exact Finset.card_le_univ t⟩ ⟨s, hs, rfl⟩

theorem cgr_alpha_attained :
    ∃ s, cgr_indep G s ∧ s.card = cgr_alpha G := by
  have h := Nat.sSup_mem (s := {k | ∃ s, cgr_indep G s ∧ s.card = k})
    ⟨0, ∅, by simp [cgr_indep], rfl⟩
    ⟨Fintype.card V, fun k hk => by
      obtain ⟨t, -, rfl⟩ := hk
      exact Finset.card_le_univ t⟩
  exact h

theorem cgr_beta_le {s : Finset V} (hs : cgr_cover G s) :
    cgr_beta G ≤ s.card :=
  Nat.sInf_le ⟨s, hs, rfl⟩

theorem cgr_beta_attained :
    ∃ s, cgr_cover G s ∧ s.card = cgr_beta G :=
  Nat.sInf_mem (s := {k | ∃ s, cgr_cover G s ∧ s.card = k})
    ⟨Fintype.card V, Finset.univ,
      fun x y _ => Or.inl (Finset.mem_univ x), Finset.card_univ⟩

theorem cgr_beta1_le {P : Finset (Pt G)} (hP : cgr_ballCover G P) :
    cgr_beta1 G ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

def cgr_vertEmb : V ↪ Pt G :=
  ⟨Pt.vert, fun a b h => Pt.vert.inj h⟩

theorem cgr_ballCover_vertices :
    cgr_ballCover G (Finset.univ.map (cgr_vertEmb G)) := by
  intro q
  obtain ⟨a, ha, ha2⟩ := cgr_exists_att_le_half G q
  refine ⟨.vert a.1, Finset.mem_map.mpr ⟨a.1, Finset.mem_univ _, rfl⟩, ?_⟩
  refine le_trans (cgr_d_le_add_of_same G (a := (a.1, 0)) (b := a) (by simp [cgr_att]) ha rfl) ?_
  have h1 : ((a.2 : NNReal) : ENNReal) ≤ ((1 / 2 : NNReal) : ENNReal) := by
    exact_mod_cast ha2
  have h2 : ((1 / 2 : NNReal) : ENNReal) ≤ 1 := by
    exact_mod_cast (by norm_num : (1 / 2 : NNReal) ≤ 1)
  calc ((0 : NNReal) : ENNReal) + (a.2 : ENNReal)
      = (a.2 : ENNReal) := by simp
    _ ≤ 1 := le_trans h1 h2

theorem cgr_beta1_attained :
    ∃ P, cgr_ballCover G P ∧ P.card = cgr_beta1 G :=
  Nat.sInf_mem (s := {k | ∃ P, cgr_ballCover G P ∧ P.card = k})
    ⟨_, Finset.univ.map (cgr_vertEmb G), cgr_ballCover_vertices G, rfl⟩

/-- §1：`β(G) ≤ 2·β₁(Γ(G))`，球中心圆整为支撑端点。 -/
theorem cgr_beta_le_two_mul : cgr_beta G ≤ 2 * cgr_beta1 G := by
  obtain ⟨P, hP, hcard⟩ := cgr_beta1_attained G
  set S := P.biUnion (cgr_supp G) with hS
  have hcover : cgr_cover G S := by
    intro u v huv
    obtain ⟨p, hp, hle⟩ := hP (cgr_mid G huv)
    by_cases hmeet : ∃ z ∈ cgr_supp G p, z = u ∨ z = v
    · obtain ⟨z, hz, rfl | rfl⟩ := hmeet
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨p, hp, hz⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, hz⟩)
    · exfalso
      push Not at hmeet
      have hlower : 1 + ((1 / 2 : NNReal) : ENNReal) ≤
          cgr_d G p (cgr_mid G huv) := by
        refine cgr_le_d G ?_ ?_
        · cases p with
          | vert w => exact le_top
          | edge x y h t h0 h1 =>
              have hx : x ∈ cgr_supp G (.edge x y h t h0 h1) := by
                rw [cgr_supp_edge]; simp
              have hy : y ∈ cgr_supp G (.edge x y h t h0 h1) := by
                rw [cgr_supp_edge]; simp
              have hxu := (hmeet x hx).1
              have hyv := (hmeet y hy).2
              simp only [cgr_direct, cgr_mid]
              split_ifs with h1 h2
              · exact absurd h1.1 (Ne.symm hxu)
              · exact absurd h2.1 (Ne.symm (hmeet y hy).1)
              · exact le_top
        · intro a ha b hb
          obtain ⟨hb1, hb2⟩ := cgr_mid_att G huv hb
          have ha1 : a.1 ∈ cgr_supp G p :=
            (cgr_mem_supp_iff G).mpr ⟨a, ha, rfl⟩
          have hne : a.1 ≠ b.1 := by
            rcases hb1 with rfl | rfl
            · exact (hmeet a.1 ha1).1
            · exact (hmeet a.1 ha1).2
          rw [← hb2]
          exact cgr_term_ge G hne
      have hlt : (1 : ENNReal) < 1 + ((1 / 2 : NNReal) : ENNReal) :=
        by
          have hpos : (0 : ENNReal) < ((1 / 2 : NNReal) : ENNReal) := by
            exact_mod_cast (by norm_num : (0 : NNReal) < 1 / 2)
          calc (1 : ENNReal) = 1 + 0 := by ring
            _ < 1 + ((1 / 2 : NNReal) : ENNReal) :=
                ENNReal.add_lt_add_left (by norm_num) hpos
      exact absurd (lt_of_lt_of_le hlt (le_trans hlower hle)) (lt_irrefl _)
  have hcardS : S.card ≤ 2 * P.card := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ p ∈ P, (cgr_supp G p).card
        ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum fun p _ => cgr_card_supp_le G p
      _ = 2 * P.card := by simp [Finset.sum_const, mul_comm]
  rw [← hcard]
  exact le_trans (cgr_beta_le G hcover) hcardS

/-- 打包点 `p` 半径 1/2 内的顶点集 `R_p`。 -/
noncomputable def cgr_R (p : Pt G) : Finset V :=
  Finset.univ.filter fun z =>
    cgr_d G p (.vert z) ≤ ((1 / 2 : NNReal) : ENNReal)

theorem cgr_R_nonempty (p : Pt G) : (cgr_R G p).Nonempty := by
  obtain ⟨a, ha, ha2⟩ := cgr_exists_att_le_half G p
  refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine le_trans (cgr_d_le_term G (b := (a.1, 0)) ha (by simp [cgr_att])) ?_
  unfold cgr_term
  simp only [SimpleGraph.edist_self, ENat.toENNReal_zero, ENNReal.coe_zero,
    add_zero]
  exact_mod_cast ha2

theorem cgr_R_disjoint {I : Finset (Pt G)} (hI : cgr_packing G I)
    {p q : Pt G} (hp : p ∈ I) (hq : q ∈ I) (hpq : p ≠ q) :
    Disjoint (cgr_R G p) (cgr_R G q) := by
  rw [Finset.disjoint_left]
  intro z hzp hzq
  simp only [cgr_R, Finset.mem_filter, Finset.mem_univ, true_and] at hzp hzq
  obtain ⟨a, ha, haz, ha2⟩ := cgr_near_vertex_le_half G hzp
  obtain ⟨b, hb, hbz, hb2⟩ := cgr_near_vertex_le_half G hzq
  have hle : cgr_d G p q ≤ 1 := by
    refine le_trans (cgr_d_le_add_of_same G ha hb (by rw [haz, hbz])) ?_
    have h1 : ((a.2 : NNReal) : ENNReal) ≤ ((1 / 2 : NNReal) : ENNReal) := by
      exact_mod_cast ha2
    have h2 : ((b.2 : NNReal) : ENNReal) ≤ ((1 / 2 : NNReal) : ENNReal) := by
      exact_mod_cast hb2
    calc (a.2 : ENNReal) + (b.2 : ENNReal)
        ≤ ((1 / 2 : NNReal) : ENNReal) + ((1 / 2 : NNReal) : ENNReal) :=
          add_le_add h1 h2
      _ = 1 := by
          rw [← ENNReal.coe_add]
          norm_num
  have hge := hI p hp q hq hpq
  exact absurd (le_trans hge hle) (by norm_num)

theorem cgr_packing_card_le {I : Finset (Pt G)} (hI : cgr_packing G I) :
    I.card ≤ Fintype.card V := by
  have hsum : ∑ p ∈ I, (cgr_R G p).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion
      (fun p hp q hq hpq => cgr_R_disjoint G hI hp hq hpq)]
    exact le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
  calc I.card = ∑ _p ∈ I, 1 := by simp
    _ ≤ ∑ p ∈ I, (cgr_R G p).card :=
        Finset.sum_le_sum fun p _ =>
          Finset.card_pos.mpr (cgr_R_nonempty G p)
    _ ≤ Fintype.card V := hsum

theorem cgr_alpha1_attained :
    ∃ I, cgr_packing G I ∧ I.card = cgr_alpha1 G :=
  Nat.sSup_mem (s := {k | ∃ I, cgr_packing G I ∧ I.card = k})
    ⟨0, ∅, by simp [cgr_packing], rfl⟩
    ⟨Fintype.card V, fun k hk => by
      obtain ⟨I, hI, rfl⟩ := hk
      exact cgr_packing_card_le G hI⟩

theorem cgr_alpha1_le_card : cgr_alpha1 G ≤ Fintype.card V := by
  obtain ⟨I, hI, hcard⟩ := cgr_alpha1_attained G
  rw [← hcard]
  exact cgr_packing_card_le G hI

theorem cgr_packing_card_le_alpha1 {I : Finset (Pt G)}
    (hI : cgr_packing G I) : I.card ≤ cgr_alpha1 G :=
  le_csSup ⟨Fintype.card V, fun k hk => by
    obtain ⟨J, hJ, rfl⟩ := hk
    exact cgr_packing_card_le G hJ⟩ ⟨I, hI, rfl⟩

theorem cgr_coe_half_add :
    ((1 / 2 : NNReal) : ENNReal) + ((1 / 2 : NNReal) : ENNReal) = 1 := by
  rw [← ENNReal.coe_add]
  norm_num

/-- `R_p = {z}` 时附着偏移严格小于 1/2（中点会把另一端点也带进 `R_p`）。 -/
theorem cgr_offset_lt_half_of_R_singleton {p : Pt G} {z : V}
    (hR : cgr_R G p = {z}) :
    ∃ a ∈ cgr_att G p, a.1 = z ∧ a.2 < 1 / 2 := by
  have hz : z ∈ cgr_R G p := by rw [hR]; simp
  simp only [cgr_R, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨a, ha, haz, ha2⟩ := cgr_near_vertex_le_half G hz
  refine ⟨a, ha, haz, lt_of_le_of_ne ha2 ?_⟩
  intro heq
  cases p with
  | vert w =>
      simp only [cgr_att, List.mem_singleton] at ha
      rw [ha] at heq
      simp at heq
  | edge x y h t h0 h1 =>
      simp only [cgr_att, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at ha
      have hxy : x ≠ y := h.ne
      rcases ha with rfl | rfl
      · -- a = (x, t)，t = 1/2，另一端点 y ∈ R_p
        have ht : t = 1 / 2 := by
          have hthis := congrArg (fun r : NNReal => (r : ℝ)) heq
          exact hthis.trans (by norm_num [NNReal.coe_div])
        have hy : y ∈ cgr_R G (.edge x y h t h0 h1) := by
          simp only [cgr_R, Finset.mem_filter, Finset.mem_univ, true_and]
          refine le_trans (cgr_d_le_term G (a := (y, ⟨1 - t, by linarith⟩))
            (b := (y, 0)) (by simp [cgr_att]) (by simp [cgr_att])) ?_
          unfold cgr_term
          simp only [SimpleGraph.edist_self, ENat.toENNReal_zero,
            ENNReal.coe_zero, add_zero]
          apply ENNReal.coe_le_coe.mpr
          apply NNReal.coe_le_coe.mp
          show (1 - t : ℝ) ≤ ((1 / 2 : NNReal) : ℝ)
          rw [NNReal.coe_div]
          norm_num
          linarith
        rw [hR] at hy
        simp only [Finset.mem_singleton] at hy
        exact hxy (haz.trans hy.symm)
      · have ht : t = 1 / 2 := by
          have hthis := congrArg (fun r : NNReal => (r : ℝ)) heq
          have h1 : (1 : ℝ) - t = 1 / 2 :=
            hthis.trans (by norm_num [NNReal.coe_div])
          linarith
        have hx : x ∈ cgr_R G (.edge x y h t h0 h1) := by
          simp only [cgr_R, Finset.mem_filter, Finset.mem_univ, true_and]
          refine le_trans (cgr_d_le_term G (a := (x, ⟨t, h0.le⟩))
            (b := (x, 0)) (by simp [cgr_att]) (by simp [cgr_att])) ?_
          unfold cgr_term
          simp only [SimpleGraph.edist_self, ENat.toENNReal_zero,
            ENNReal.coe_zero, add_zero]
          apply ENNReal.coe_le_coe.mpr
          apply NNReal.coe_le_coe.mp
          show (t : ℝ) ≤ ((1 / 2 : NNReal) : ℝ)
          rw [NNReal.coe_div]
          norm_num
          linarith
        rw [hR] at hx
        simp only [Finset.mem_singleton] at hx
        exact hxy (hx.trans haz.symm)

/-- 有边时打包严格小于 n。 -/
theorem cgr_packing_card_lt_of_edge {u v : V} (huv : G.Adj u v)
    {I : Finset (Pt G)} (hI : cgr_packing G I) :
    I.card < Fintype.card V := by
  by_contra hcon
  push Not at hcon
  have hcard : I.card = Fintype.card V :=
    le_antisymm (cgr_packing_card_le G hI) hcon
  have hdisj : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      Disjoint (cgr_R G p) (cgr_R G q) :=
    fun p hp q hq hpq => cgr_R_disjoint G hI hp hq hpq
  have hsum_eq : ∑ p ∈ I, (cgr_R G p).card = I.card := by
    have h1 : ∑ p ∈ I, (cgr_R G p).card ≤ I.card := by
      rw [← Finset.card_biUnion hdisj]
      exact le_trans (Finset.card_le_univ _)
        hcard.ge
    have h2 : I.card ≤ ∑ p ∈ I, (cgr_R G p).card := by
      calc I.card = ∑ _p ∈ I, 1 := by simp
        _ ≤ ∑ p ∈ I, (cgr_R G p).card :=
            Finset.sum_le_sum fun p _ =>
              Finset.card_pos.mpr (cgr_R_nonempty G p)
    exact le_antisymm h1 h2
  have hcardR : ∀ p ∈ I, (cgr_R G p).card = 1 := by
    intro p hp
    by_contra hne
    have hge1 : 1 ≤ (cgr_R G p).card :=
      Finset.card_pos.mpr (cgr_R_nonempty G p)
    have hgt : 1 < (cgr_R G p).card := lt_of_le_of_ne hge1 (Ne.symm hne)
    have hlt : ∑ _p ∈ I, 1 < ∑ p ∈ I, (cgr_R G p).card :=
      Finset.sum_lt_sum
        (fun q _ => Finset.card_pos.mpr (cgr_R_nonempty G q))
        ⟨p, hp, hgt⟩
    simp at hlt
    omega
  have hUnion : I.biUnion (cgr_R G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hdisj, hsum_eq, hcard]
  obtain ⟨p, hp, hup⟩ : ∃ p ∈ I, u ∈ cgr_R G p := by
    have : u ∈ I.biUnion (cgr_R G) := by rw [hUnion]; simp
    exact Finset.mem_biUnion.mp this
  obtain ⟨q, hq, hvq⟩ : ∃ q ∈ I, v ∈ cgr_R G q := by
    have : v ∈ I.biUnion (cgr_R G) := by rw [hUnion]; simp
    exact Finset.mem_biUnion.mp this
  have hRp : cgr_R G p = {u} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hcardR p hp)
    rw [hz] at hup ⊢
    simp only [Finset.mem_singleton] at hup
    rw [hup]
  have hRq : cgr_R G q = {v} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hcardR q hq)
    rw [hz] at hvq ⊢
    simp only [Finset.mem_singleton] at hvq
    rw [hvq]
  have hpq : p ≠ q := by
    rintro rfl
    rw [hRp] at hRq
    simp only [Finset.singleton_inj] at hRq
    exact huv.ne hRq
  obtain ⟨a, ha, hau, ha2⟩ := cgr_offset_lt_half_of_R_singleton G hRp
  obtain ⟨b, hb, hbv, hb2⟩ := cgr_offset_lt_half_of_R_singleton G hRq
  have hlt : cgr_d G p q < 2 := by
    refine lt_of_le_of_lt (cgr_d_le_term G ha hb) ?_
    unfold cgr_term
    rw [hau, hbv, SimpleGraph.edist_eq_one_iff_adj.mpr huv]
    have h1 : ((a.2 : NNReal) : ENNReal) < ((1 / 2 : NNReal) : ENNReal) := by
      exact_mod_cast ha2
    have h2 : ((b.2 : NNReal) : ENNReal) < ((1 / 2 : NNReal) : ENNReal) := by
      exact_mod_cast hb2
    have h3 : (a.2 : ENNReal) + 1 + (b.2 : ENNReal)
        < ((1 / 2 : NNReal) : ENNReal) + 1 + ((1 / 2 : NNReal) : ENNReal) :=
      ENNReal.add_lt_add_of_le_of_lt (by norm_num)
        (le_of_lt (ENNReal.add_lt_add_of_lt_of_le (by norm_num) h1 le_rfl)) h2
    refine lt_of_lt_of_eq h3 ?_
    rw [add_comm (((1 / 2 : NNReal) : ENNReal)) 1, add_assoc,
      cgr_coe_half_add]
    norm_num
  exact absurd (lt_of_le_of_lt (hI p hp q hq hpq) hlt) (lt_irrefl _)

theorem cgr_alpha1_lt_of_edge {u v : V} (huv : G.Adj u v) :
    cgr_alpha1 G < Fintype.card V := by
  obtain ⟨I, hI, hcard⟩ := cgr_alpha1_attained G
  rw [← hcard]
  exact cgr_packing_card_lt_of_edge G huv hI

theorem cgr_edist_le_one_of_complete
    (hG : ∀ x y : V, x ≠ y → G.Adj x y) (x y : V) :
    G.edist x y ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : x = y
  · exact Or.inr h
  · exact Or.inl (hG x y h)

/-- 完全图中经端点路长达到 2 迫使偏移恰为 1/2。 -/
theorem cgr_offset_eq_half_of_two_le_term
    (hG : ∀ x y : V, x ≠ y → G.Adj x y) {a b : V × NNReal}
    (ha : a.2 ≤ 1 / 2) (hb : b.2 ≤ 1 / 2)
    (h : 2 ≤ cgr_term G a b) : a.2 = 1 / 2 := by
  have hterm : cgr_term G a b ≤ ((a.2 + b.2 : NNReal) : ENNReal) + 1 := by
    unfold cgr_term
    have hed : (G.edist a.1 b.1 : ENNReal) ≤ 1 := by
      exact_mod_cast cgr_edist_le_one_of_complete G hG a.1 b.1
    calc (a.2 : ENNReal) + (G.edist a.1 b.1 : ENNReal) + (b.2 : ENNReal)
        ≤ (a.2 : ENNReal) + 1 + (b.2 : ENNReal) := by
          exact add_le_add (add_le_add le_rfl hed) le_rfl
      _ = ((a.2 + b.2 : NNReal) : ENNReal) + 1 := by
          rw [ENNReal.coe_add]; ring
  have hge : (1 : ENNReal) ≤ ((a.2 + b.2 : NNReal) : ENNReal) := by
    by_contra hlt
    push Not at hlt
    have h2 : ((a.2 + b.2 : NNReal) : ENNReal) + 1 < 2 := by
      calc ((a.2 + b.2 : NNReal) : ENNReal) + 1 < 1 + 1 :=
            ENNReal.add_lt_add_of_lt_of_le (by norm_num) hlt le_rfl
        _ = 2 := by norm_num
    exact absurd (lt_of_le_of_lt (le_trans h hterm) h2) (lt_irrefl _)
  have hge' : (1 : NNReal) ≤ a.2 + b.2 := by
    have h1 : ((1 : NNReal) : ENNReal) ≤ ((a.2 + b.2 : NNReal) : ENNReal) := by
      simpa using hge
    exact_mod_cast h1
  apply le_antisymm ha
  by_contra hlt
  push Not at hlt
  have hsum : a.2 + b.2 < 1 := by
    calc a.2 + b.2 < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le hlt hb
      _ = 1 := by norm_num
  exact absurd hge' (not_le.mpr hsum)

/-- 完全图中打包点只能是互不相交边的中点，`α₁ ≤ ⌊n/2⌋`。 -/
theorem cgr_packing_card_le_half_of_complete
    (hG : ∀ x y : V, x ≠ y → G.Adj x y) (hn : 2 ≤ Fintype.card V)
    {I : Finset (Pt G)} (hI : cgr_packing G I) :
    I.card ≤ Fintype.card V / 2 := by
  by_cases hI1 : I.card ≤ 1
  · omega
  have hI2 : 2 ≤ I.card := by omega
  have key : ∀ p ∈ I, ∃ x y : V, ∃ h : G.Adj x y, p = cgr_mid G h := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ I, q ≠ p := by
      by_contra hcon
      push Not at hcon
      have : I.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact (hcon a ha).trans (hcon b hb).symm
      omega
    have hd : 2 ≤ cgr_d G p q := hI p hp q hq (Ne.symm hqp)
    cases p with
    | vert w =>
        exfalso
        obtain ⟨b, hb, hb2⟩ := cgr_exists_att_le_half G q
        have hle : cgr_d G (.vert w) q ≤ 1 + ((1 / 2 : NNReal) : ENNReal) := by
          refine le_trans (cgr_d_le_term G (a := (w, 0)) (by simp [cgr_att]) hb) ?_
          unfold cgr_term
          have hed : (G.edist w b.1 : ENNReal) ≤ 1 := by
            exact_mod_cast cgr_edist_le_one_of_complete G hG w b.1
          have hb2' : ((b.2 : NNReal) : ENNReal) ≤
              ((1 / 2 : NNReal) : ENNReal) := by exact_mod_cast hb2
          calc ((0 : NNReal) : ENNReal) + (G.edist w b.1 : ENNReal) +
                (b.2 : ENNReal)
              ≤ 0 + 1 + ((1 / 2 : NNReal) : ENNReal) := by
                exact add_le_add (add_le_add (by simp) hed) hb2'
            _ = 1 + ((1 / 2 : NNReal) : ENNReal) := by ring
        have hlt : 1 + ((1 / 2 : NNReal) : ENNReal) < 2 := by
          have hpos : ((1 / 2 : NNReal) : ENNReal) < 1 := by
            exact_mod_cast (by norm_num : (1 / 2 : NNReal) < 1)
          calc 1 + ((1 / 2 : NNReal) : ENNReal) < 1 + 1 :=
                ENNReal.add_lt_add_of_le_of_lt (by norm_num) le_rfl hpos
            _ = 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hd hle) hlt) (lt_irrefl _)
    | edge x y h t h0 h1 =>
        obtain ⟨a, ha, ha2⟩ := cgr_exists_att_le_half G (.edge x y h t h0 h1)
        obtain ⟨b, hb, hb2⟩ := cgr_exists_att_le_half G q
        have hterm : 2 ≤ cgr_term G a b :=
          le_trans hd (cgr_d_le_term G ha hb)
        have heq : a.2 = 1 / 2 :=
          cgr_offset_eq_half_of_two_le_term G hG ha2 hb2 hterm
        simp only [cgr_att, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have ht : t = 1 / 2 := by
            have hthis := congrArg (fun r : NNReal => (r : ℝ)) heq
            exact hthis.trans (by norm_num [NNReal.coe_div])
          exact ⟨x, y, h, by subst ht; rfl⟩
        · have ht : t = 1 / 2 := by
            have hthis := congrArg (fun r : NNReal => (r : ℝ)) heq
            have h1 : (1 : ℝ) - t = 1 / 2 :=
              hthis.trans (by norm_num [NNReal.coe_div])
            linarith
          exact ⟨x, y, h, by subst ht; rfl⟩
  have hsupp_card : ∀ p ∈ I, (cgr_supp G p).card = 2 := by
    intro p hp
    obtain ⟨x, y, h, rfl⟩ := key p hp
    rw [cgr_supp_mid]
    exact Finset.card_pair h.ne
  have hdisj : ∀ p ∈ I, ∀ q ∈ I, p ≠ q →
      Disjoint (cgr_supp G p) (cgr_supp G q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_left]
    intro z hzp hzq
    obtain ⟨x, y, h, rfl⟩ := key p hp
    obtain ⟨x', y', h', rfl⟩ := key q hq
    rw [cgr_supp_mid] at hzp hzq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzp hzq
    have hpa : (z, 1 / 2) ∈ cgr_att G (cgr_mid G h) := by
      rcases hzp with rfl | rfl
      · exact (cgr_mid_att_mem G h).1
      · exact (cgr_mid_att_mem G h).2
    have hqa : (z, 1 / 2) ∈ cgr_att G (cgr_mid G h') := by
      rcases hzq with rfl | rfl
      · exact (cgr_mid_att_mem G h').1
      · exact (cgr_mid_att_mem G h').2
    have hle : cgr_d G (cgr_mid G h) (cgr_mid G h') ≤ 1 := by
      refine le_trans (cgr_d_le_add_of_same G hpa hqa rfl) ?_
      rw [cgr_coe_half_add]
    exact absurd (le_trans (hI _ hp _ hq hpq) hle) (by norm_num)
  have hcount : 2 * I.card ≤ Fintype.card V := by
    calc 2 * I.card = ∑ p ∈ I, (cgr_supp G p).card := by
          rw [Finset.sum_congr rfl hsupp_card]
          simp [Finset.sum_const, mul_comm]
      _ = (I.biUnion (cgr_supp G)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V :=
          le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
  omega

theorem cgr_alpha_pos (hn : 0 < Fintype.card V) : 1 ≤ cgr_alpha G := by
  obtain ⟨v⟩ : Nonempty V := by
    rw [← Fintype.card_pos_iff]
    exact hn
  have h : ({v} : Finset V).card ≤ cgr_alpha G :=
    cgr_alpha_le G (by simp [cgr_indep])
  simpa using h

theorem cgr_complete_of_alpha_le_one (hα : cgr_alpha G ≤ 1) :
    ∀ x y : V, x ≠ y → G.Adj x y := by
  intro x y hxy
  by_contra hadj
  have hindep : cgr_indep G {x, y} := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact fun h => hadj h.symm
    · exact absurd rfl hab
  have h := cgr_alpha_le G hindep
  rw [Finset.card_pair hxy] at h
  omega

theorem cgr_alpha_eq_card_of_edgeless
    (hG : ∀ x y : V, ¬ G.Adj x y) :
    cgr_alpha G = Fintype.card V := by
  apply le_antisymm
  · obtain ⟨s, -, hcard⟩ := cgr_alpha_attained G
    rw [← hcard]
    exact Finset.card_le_univ s
  · have h := cgr_alpha_le G (s := Finset.univ)
      (fun x _ y _ _ => hG x y)
    rwa [Finset.card_univ] at h

/-- §2 交叉相乘版：`α₁ ≤ α·⌊n/2⌋`（`n ≥ 2`）。 -/
theorem cgr_alpha1_le_alpha_mul (hn : 2 ≤ Fintype.card V) :
    cgr_alpha1 G ≤ cgr_alpha G * (Fintype.card V / 2) := by
  by_cases hedge : ∃ u v, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    by_cases hα : cgr_alpha G = 1
    · have hcomplete := cgr_complete_of_alpha_le_one G (le_of_eq hα)
      obtain ⟨I, hI, hcard⟩ := cgr_alpha1_attained G
      rw [hα, one_mul, ← hcard]
      exact cgr_packing_card_le_half_of_complete G hcomplete hn hI
    · have hα2 : 2 ≤ cgr_alpha G := by
        have := cgr_alpha_pos G (by omega)
        omega
      have h1 : cgr_alpha1 G < Fintype.card V :=
        cgr_alpha1_lt_of_edge G huv
      have h2 : 2 * (Fintype.card V / 2) ≥ Fintype.card V - 1 := by omega
      calc cgr_alpha1 G ≤ Fintype.card V - 1 := by omega
        _ ≤ 2 * (Fintype.card V / 2) := h2
        _ ≤ cgr_alpha G * (Fintype.card V / 2) :=
            Nat.mul_le_mul_right _ hα2
  · push Not at hedge
    rw [cgr_alpha_eq_card_of_edgeless G hedge]
    calc cgr_alpha1 G ≤ Fintype.card V := cgr_alpha1_le_card G
      _ = Fintype.card V * 1 := by ring
      _ ≤ Fintype.card V * (Fintype.card V / 2) :=
          Nat.mul_le_mul_left _ (by omega)

/-- §2：`α₁(Γ(G))/α(G) ≤ ⌊n/2⌋`（`n ≥ 2`）。 -/
theorem cgr_alpha_ratio_le (hn : 2 ≤ Fintype.card V) :
    (cgr_alpha1 G : ℝ) / (cgr_alpha G : ℝ) ≤
      ((Fintype.card V / 2 : ℕ) : ℝ) := by
  have hα : (0 : ℝ) < (cgr_alpha G : ℝ) := by
    exact_mod_cast cgr_alpha_pos G (by omega)
  rw [div_le_iff₀ hα]
  have h := cgr_alpha1_le_alpha_mul G hn
  have h' : (cgr_alpha1 G : ℝ) ≤
      (cgr_alpha G : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith [h']

/-- 点的第一支撑顶点（顶点本身或所在边的起点）。 -/
def cgr_fstPt : Pt G → V
  | .vert v => v
  | .edge x _ _ _ _ _ => x

/-- 完全图 `K_n` 中完美匹配前 `m` 条边中点的嵌入。 -/
noncomputable def cgr_matchMid (m n : ℕ) (h : 2 * m ≤ n) :
    Fin m ↪ Pt (⊤ : SimpleGraph (Fin n)) where
  toFun i := cgr_mid (⊤ : SimpleGraph (Fin n))
    (x := ⟨2 * i.val, by have hi := i.2; omega⟩)
    (y := ⟨2 * i.val + 1, by have hi := i.2; omega⟩)
    ((SimpleGraph.top_adj _ _).mpr (by
      intro hc
      have hv := congrArg Fin.val hc
      simp at hv))
  inj' := by
    intro i j hij
    have hv := congrArg (cgr_fstPt (⊤ : SimpleGraph (Fin n))) hij
    simp only [cgr_mid, cgr_fstPt] at hv
    have hval := congrArg Fin.val hv
    simp only [] at hval
    exact Fin.ext (by omega)

theorem cgr_packing_matchMid (m n : ℕ) (h : 2 * m ≤ n) :
    cgr_packing (⊤ : SimpleGraph (Fin n))
      (Finset.univ.map (cgr_matchMid m n h)) ∧
    (Finset.univ.map (cgr_matchMid m n h)).card = m := by
  refine ⟨?_, by simp⟩
  intro p hp q hq hpq
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hq
  have hij : i ≠ j := fun he => hpq (by rw [he])
  refine cgr_le_d _ ?_ ?_
  · simp only [cgr_matchMid, Function.Embedding.coeFn_mk, cgr_mid, cgr_direct]
    rw [if_neg, if_neg]
    · exact le_top
    · rintro ⟨h1, -⟩
      have hv := congrArg Fin.val h1
      simp only [] at hv
      have : i.val ≠ j.val := fun he => hij (Fin.ext he)
      omega
    · rintro ⟨h1, -⟩
      have hv := congrArg Fin.val h1
      simp only [] at hv
      have : i.val ≠ j.val := fun he => hij (Fin.ext he)
      omega
  · intro a ha b hb
    obtain ⟨ha1, ha2⟩ := cgr_mid_att (⊤ : SimpleGraph (Fin n)) _ ha
    obtain ⟨hb1, hb2⟩ := cgr_mid_att (⊤ : SimpleGraph (Fin n)) _ hb
    have hne : a.1 ≠ b.1 := by
      intro he
      have hv := congrArg Fin.val he
      have hij' : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
        rw [h1, h2] at hv <;> simp only [] at hv <;> omega
    unfold cgr_term
    rw [ha2, hb2,
      SimpleGraph.edist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj _ _).mpr hne)]
    have hcast : (((1 : ℕ∞) : ENNReal)) = 1 := by norm_cast
    rw [hcast, add_comm (((1 / 2 : NNReal) : ENNReal)) 1, add_assoc,
      cgr_coe_half_add]
    norm_num

theorem cgr_alpha_complete {n : ℕ} (hn : 1 ≤ n) :
    cgr_alpha (⊤ : SimpleGraph (Fin n)) = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := cgr_alpha_attained (⊤ : SimpleGraph (Fin n))
    rw [← hcard]
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
    exact hs x hx y hy hxy ((SimpleGraph.top_adj _ _).mpr hxy)
  · have h := cgr_alpha_pos (⊤ : SimpleGraph (Fin n)) (by
      rw [Fintype.card_fin]; exact hn)
    exact h

theorem cgr_alpha1_complete {n : ℕ} (hn : 2 ≤ n) :
    cgr_alpha1 (⊤ : SimpleGraph (Fin n)) = n / 2 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := cgr_alpha1_attained (⊤ : SimpleGraph (Fin n))
    rw [← hcard]
    have h := cgr_packing_card_le_half_of_complete
      (⊤ : SimpleGraph (Fin n))
      (fun x y hxy => (SimpleGraph.top_adj _ _).mpr hxy)
      (by rw [Fintype.card_fin]; exact hn) hI
    rwa [Fintype.card_fin] at h
  · obtain ⟨hpack, hcard⟩ := cgr_packing_matchMid (n / 2) n (by omega)
    have h := cgr_packing_card_le_alpha1 (⊤ : SimpleGraph (Fin n)) hpack
    rwa [hcard] at h

/-- `K_n` 达到 §2 的界。 -/
theorem cgr_alpha_ratio_complete {n : ℕ} (hn : 2 ≤ n) :
    (cgr_alpha1 (⊤ : SimpleGraph (Fin n)) : ℝ) /
        (cgr_alpha (⊤ : SimpleGraph (Fin n)) : ℝ) =
      ((n / 2 : ℕ) : ℝ) := by
  rw [cgr_alpha1_complete hn, cgr_alpha_complete (by omega)]
  norm_num

theorem cgr_beta_complete_even {m : ℕ} (hm : 1 ≤ m) :
    cgr_beta (⊤ : SimpleGraph (Fin (2 * m))) = 2 * m - 1 := by
  apply le_antisymm
  · refine le_trans (cgr_beta_le (⊤ : SimpleGraph (Fin (2 * m)))
      (s := Finset.univ \ {⟨0, by omega⟩}) ?_) ?_
    · intro x y hxy
      rw [SimpleGraph.top_adj] at hxy
      by_cases hx : x = ⟨0, by omega⟩
      · exact Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, by
            simp only [Finset.mem_singleton]
            intro hy
            exact hxy (hx.trans hy.symm)⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, by simp [hx]⟩)
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      simp
  · obtain ⟨C, hC, hcard⟩ := cgr_beta_attained (⊤ : SimpleGraph (Fin (2 * m)))
    rw [← hcard]
    have hcompl : (Finset.univ \ C).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
      have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
      have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
      rcases hC x y ((SimpleGraph.top_adj _ _).mpr hxy) with h | h
      · exact hxC h
      · exact hyC h
    have hsum : (Finset.univ \ C).card + C.card = 2 * m := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C),
        Finset.card_univ, Fintype.card_fin]
    omega

theorem cgr_beta1_complete_even {m : ℕ} (hm : 1 ≤ m) :
    cgr_beta1 (⊤ : SimpleGraph (Fin (2 * m))) = m := by
  apply le_antisymm
  · refine le_trans (cgr_beta1_le (⊤ : SimpleGraph (Fin (2 * m)))
      (P := Finset.univ.map (cgr_matchMid m (2 * m) le_rfl)) ?_) ?_
    · intro q
      obtain ⟨a, ha, ha2⟩ :=
        cgr_exists_att_le_half (⊤ : SimpleGraph (Fin (2 * m))) q
      set z := a.1 with hz
      have hz2 : z.val < 2 * m := z.2
      have hi : z.val / 2 < m :=
        Nat.div_lt_of_lt_mul (by omega)
      refine ⟨cgr_matchMid m (2 * m) le_rfl ⟨z.val / 2, hi⟩,
        Finset.mem_map.mpr ⟨⟨z.val / 2, hi⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have hpa : (z, 1 / 2) ∈
          cgr_att (⊤ : SimpleGraph (Fin (2 * m)))
            (cgr_matchMid m (2 * m) le_rfl ⟨z.val / 2, hi⟩) := by
        by_cases hpar : z.val % 2 = 0
        · have hzeq : (⟨2 * (z.val / 2), mul_lt_mul_of_pos_left hi (by norm_num)⟩ : Fin (2 * m)) = z :=
            Fin.ext (Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hpar))
          have hmem : (⟨2 * (z.val / 2), mul_lt_mul_of_pos_left hi
                (by norm_num)⟩, 1 / 2) ∈
              cgr_att (⊤ : SimpleGraph (Fin (2 * m)))
                (cgr_matchMid m (2 * m) le_rfl ⟨z.val / 2, hi⟩) :=
            (cgr_mid_att_mem (⊤ : SimpleGraph (Fin (2 * m))) _).1
          rw [hzeq] at hmem
          exact hmem
        · have hzeq : (⟨2 * (z.val / 2) + 1, by have h2 := mul_lt_mul_of_pos_left hi (by norm_num : 0 < 2); omega⟩ : Fin (2 * m)) = z :=
            Fin.ext (by
              have hmod1 : z.val % 2 = 1 := by
                have hmod := Nat.mod_lt z.val (by norm_num : 0 < 2)
                omega
              calc 2 * (z.val / 2) + 1 = 2 * (z.val / 2) + z.val % 2 := by
                    rw [hmod1]
                _ = z.val := Nat.div_add_mod z.val 2)
          have hmem : (⟨2 * (z.val / 2) + 1, by
                have h2 := mul_lt_mul_of_pos_left hi (by norm_num : 0 < 2)
                omega⟩, 1 / 2) ∈
              cgr_att (⊤ : SimpleGraph (Fin (2 * m)))
                (cgr_matchMid m (2 * m) le_rfl ⟨z.val / 2, hi⟩) :=
            (cgr_mid_att_mem (⊤ : SimpleGraph (Fin (2 * m))) _).2
          rw [hzeq] at hmem
          exact hmem
      refine le_trans (cgr_d_le_add_of_same _ hpa ha rfl) ?_
      have h1 : ((a.2 : NNReal) : ENNReal) ≤
          ((1 / 2 : NNReal) : ENNReal) := by exact_mod_cast ha2
      calc ((1 / 2 : NNReal) : ENNReal) + (a.2 : ENNReal)
          ≤ ((1 / 2 : NNReal) : ENNReal) + ((1 / 2 : NNReal) : ENNReal) :=
            add_le_add le_rfl h1
        _ = 1 := cgr_coe_half_add
    · simp
  · have h := cgr_beta_le_two_mul (⊤ : SimpleGraph (Fin (2 * m)))
    rw [cgr_beta_complete_even hm] at h
    omega

/-- §1 比值至多 2。 -/
theorem cgr_beta_ratio_le (hβ : 0 < cgr_beta1 G) :
    (cgr_beta G : ℝ) / (cgr_beta1 G : ℝ) ≤ 2 := by
  rw [div_le_iff₀ (by exact_mod_cast hβ : (0 : ℝ) < (cgr_beta1 G : ℝ))]
  have h := cgr_beta_le_two_mul G
  have h' : (cgr_beta G : ℝ) ≤ 2 * (cgr_beta1 G : ℝ) := by
    exact_mod_cast h
  linarith

/-- §1 比值上确界为 2：偶数完全图任意逼近。 -/
theorem cgr_beta_ratio_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      2 - ε < (cgr_beta (⊤ : SimpleGraph (Fin (2 * m))) : ℝ) /
        (cgr_beta1 (⊤ : SimpleGraph (Fin (2 * m))) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, by omega, ?_⟩
  rw [cgr_beta_complete_even (by omega), cgr_beta1_complete_even (by omega)]
  have hm : ((k + 1 : ℕ) : ℝ) > 0 := by positivity
  have hcast : ((2 * (k + 1) - 1 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) - 1 := by
    have hnat : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hnat]
    push_cast
    ring
  rw [hcast, lt_div_iff₀ hm]
  have h2 : (1 : ℝ) < ε * ((k : ℝ) + 1) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hk
  push_cast
  nlinarith [h2]

/-- `n = 1` 时比值为 1，说明 §2 的 `n ≥ 2` 必需。 -/
theorem cgr_alpha1_complete_one :
    cgr_alpha1 (⊤ : SimpleGraph (Fin 1)) = 1 := by
  apply le_antisymm
  · have h := cgr_alpha1_le_card (⊤ : SimpleGraph (Fin 1))
    rwa [Fintype.card_fin] at h
  · have hpack : cgr_packing (⊤ : SimpleGraph (Fin 1)) {Pt.vert 0} := by
      intro p hp q hq hpq
      simp only [Finset.mem_singleton] at hp hq
      exact absurd (hp.trans hq.symm) hpq
    have h := cgr_packing_card_le_alpha1 (⊤ : SimpleGraph (Fin 1)) hpack
    simpa using h

end Cgr
