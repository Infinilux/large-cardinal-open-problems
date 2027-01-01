/-
整题补齐（续 TamComplexity）：§4 路径闭式 (5) 与 §5 正则性应用。

§4：路径 P_N 的 aim 闭式 aim(P_N,k) = min(⌊N/2⌋, ⌊(N+k)/3⌋)，
按原文论证：t 条选中边至少 max(0, 3t-N-1) 条冲突边
（`chain_bounds` 的 3t ≤ N+c+1），且界可达到
（`chain_exists`：每三顶点取一条边、留一空位，归纳构造）。
§4 的 Python 实现与有限枚举验证是程序与实验，不是数学结论，
未形式化；路径公式为其中可形式化的结论。

§5：Crupi–Ficarra–Lax Theorem 3.6 的正则性恒等式
reg(I(T)^[k]) = k + aim(T,k) 为引用定理，作具名假设
`CflRegularity`（未形式化其代数几何内容）；由此 DP 在同一
O(nk) 工作量内算出正则性值。匹配数 ν(T) 定义为 aim(T, n)
（冲突预算不受限时的最大匹配），其语义由 `nu_spec` 给出。
-/
import TamComplexity

namespace Tam

/-- 路径：`chain n` 为 n+1 个顶点的路径（根在一端）。 -/
def chain : ℕ → RTree
  | 0 => .node []
  | n + 1 => .node [chain n]

theorem size_chain (n : ℕ) : size (chain n) = n + 1 := by
  induction n with
  | zero => simp [chain, size]
  | succ n ih =>
    show size (RTree.node [chain n]) = n + 1 + 1
    rw [size]; simp [ih]; omega

/-- 路径选择的分解：根处选择由子路径选择与是否选中首边决定。 -/
theorem chain_decomp {n : ℕ} (sel : Sel (chain (n + 1))) :
    ∃ (sel' : Sel (chain n)) (here : Bool),
      sel = Sel.node (PSel.cons sel' PSel.nil here) := by
  cases sel with
  | node p =>
    cases p with
    | cons sel' rest here =>
      cases rest with
      | nil => exact ⟨sel', here, rfl⟩

/-- 路径界：t 条选中边、c 条冲突边时 2t ≤ N、3t ≤ N+c+1，
及边界状态加强版（根未与子节点匹配时 3t ≤ N+c，
根与父匹配时 3t+1 ≤ N+c）。 -/
theorem chain_bounds : ∀ (n : ℕ) (sel : Sel (chain n)), valid sel →
    2 * score sel ≤ n + 1 ∧
    3 * score sel ≤ n + 1 + conflict false sel + 1 ∧
    (sel.childMatched = false →
      3 * score sel ≤ n + 1 + conflict false sel) ∧
    (sel.childMatched = false →
      3 * score sel + 1 ≤ n + 1 + conflict true sel) ∧
    (sel.childMatched = false → 2 * score sel + 1 ≤ n + 1) := by
  intro n
  induction n with
  | zero =>
    intro sel _
    obtain ⟨p⟩ := sel
    obtain ⟨⟩ := p
    simp [score, pscore, conflict, pconflict, Sel.childMatched, PSel.hasSel]
  | succ n ih =>
    intro sel hv
    obtain ⟨sel', here, rfl⟩ := chain_decomp sel
    have hv' : valid sel' := hv.1
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih sel' hv'
    cases here with
    | true =>
      have hcm : sel'.childMatched = false := (hv.2.2 rfl).1
      have h4 := ih4 hcm
      have h5 := ih5 hcm
      refine ⟨by simp only [score, pscore, Bool.toNat_true, add_zero,
          zero_add]; omega,
        by simp only [score, pscore, conflict, pconflict, Sel.childMatched,
          PSel.hasSel, Bool.toNat_true, Bool.false_or, Bool.true_or,
          Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          if_false, add_zero, zero_add]; omega,
        by intro h; simp [Sel.childMatched, PSel.hasSel] at h,
        by intro h; simp [Sel.childMatched, PSel.hasSel] at h,
        by intro h; simp [Sel.childMatched, PSel.hasSel] at h⟩
    | false =>
      refine ⟨by simp only [score, pscore, Bool.toNat_false, add_zero,
          zero_add]; omega,
        by simp only [score, pscore, conflict, pconflict, Sel.childMatched,
          PSel.hasSel, Bool.toNat_false, Bool.false_or, Bool.not_false,
          Bool.and_true, Bool.false_and, Bool.false_eq_true, if_false,
          add_zero, zero_add]; omega,
        fun _ => by simp only [score, pscore, conflict, pconflict,
          Sel.childMatched, PSel.hasSel, Bool.toNat_false, Bool.false_or,
          Bool.not_false, Bool.and_true, Bool.false_and, Bool.false_eq_true,
          if_false, add_zero, zero_add]; omega,
        fun _ => ?_,
        fun _ => by simp only [score, pscore, Bool.toNat_false, add_zero,
          zero_add]; omega⟩
      simp only [score, pscore, conflict, pconflict,
        PSel.hasSel, Bool.toNat_false, Bool.true_or, Bool.not_false,
        Bool.true_and, add_zero, zero_add]
      by_cases hcm : sel'.childMatched = true
      · rw [if_pos hcm]; omega
      · have hcm' : sel'.childMatched = false :=
          Bool.eq_false_iff.mpr (by simpa using hcm)
        rw [if_neg hcm]
        have h3 := ih3 hcm'
        omega

/-- 路径界可达到：存在冲突数 < k、分数为闭式值的选择。 -/
theorem chain_exists : ∀ (n k : ℕ), 1 ≤ k →
    ∃ sel : Sel (chain n), valid sel ∧ conflict false sel < k ∧
      score sel = min ((n + 1) / 2) ((n + 1 + k) / 3)
  | 0, k, hk => by
      refine ⟨Sel.node PSel.nil, trivial, ?_, ?_⟩
      · simp [conflict, pconflict, Sel.childMatched, PSel.hasSel]; omega
      · simp [score, pscore]
  | 1, k, hk => by
      refine ⟨Sel.node (PSel.cons (Sel.node PSel.nil) PSel.nil true),
        ⟨trivial, trivial, by simp [Sel.childMatched, PSel.hasSel]⟩, ?_, ?_⟩
      · simp [conflict, pconflict, Sel.childMatched, PSel.hasSel]; omega
      · simp [score, pscore]
        omega
  | 2, k, hk => by
      refine ⟨Sel.node (PSel.cons
          (Sel.node (PSel.cons (Sel.node PSel.nil) PSel.nil false))
          PSel.nil true),
        ⟨⟨trivial, trivial, by simp⟩, trivial,
          by simp [Sel.childMatched, PSel.hasSel]⟩, ?_, ?_⟩
      · simp [conflict, pconflict, Sel.childMatched, PSel.hasSel]; omega
      · simp [score, pscore]
  | m + 3, k, hk => by
      by_cases hcase : (m + 4) / 2 ≤ (m + 4 + k) / 3
      · -- 最小值由匹配界决定：紧贴放一对，预算减一递归
        by_cases hk1 : k = 1
        · -- 此时只能 m = 1，显式构造
          subst hk1
          have hm : m = 1 := by omega
          subst hm
          refine ⟨Sel.node (PSel.cons
              (Sel.node (PSel.cons
                (Sel.node (PSel.cons
                  (Sel.node (PSel.cons (Sel.node PSel.nil) PSel.nil true))
                  PSel.nil false)) PSel.nil false)) PSel.nil true),
            ⟨⟨⟨⟨trivial, trivial,
                by simp [Sel.childMatched, PSel.hasSel]⟩, trivial, by simp⟩,
              trivial, by simp⟩, trivial,
              by simp [Sel.childMatched, PSel.hasSel]⟩,
            by simp [conflict, pconflict, Sel.childMatched, PSel.hasSel],
            by simp [score, pscore]⟩
        have hk2 : 2 ≤ k := by omega
        obtain ⟨sel, hv, hc, hs⟩ := chain_exists (m + 1) (k - 1) (by omega)
        refine ⟨Sel.node (PSel.cons
            (Sel.node (PSel.cons sel PSel.nil false)) PSel.nil true),
          ⟨⟨hv, trivial, by simp⟩, trivial,
            by simp [Sel.childMatched, PSel.hasSel]⟩, ?_, ?_⟩
        · simp only [conflict, pconflict, PSel.hasSel, Bool.false_or,
            Bool.true_or, Bool.not_true, Bool.not_false, Bool.and_false,
            Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false,
            add_zero, zero_add]
          split_ifs <;> omega
        · simp only [score, pscore, Bool.toNat_true, Bool.toNat_false,
            add_zero, zero_add]
          have h1 : (m + 2) / 2 + 1 = (m + 4) / 2 := by omega
          have h2 : (m + 1 + k) / 3 + 1 = (m + 4 + k) / 3 := by omega
          show score sel + 1 = min ((m + 4) / 2) ((m + 4 + k) / 3)
          rw [hs]
          have hs' : min ((m + 1 + 1) / 2) ((m + 1 + 1 + (k - 1)) / 3)
              = min ((m + 2) / 2) ((m + 1 + k) / 3) := by
            congr 1 <;> omega
          rw [hs', ← h1, ← h2]
          omega
      · obtain ⟨sel, hv, hc, hs⟩ := chain_exists m k hk
        -- 选中首边、留一空位、其余按归纳构造
        refine ⟨Sel.node (PSel.cons
            (Sel.node (PSel.cons
              (Sel.node (PSel.cons sel PSel.nil false)) PSel.nil false))
            PSel.nil true), ⟨⟨⟨hv, trivial, by simp⟩, trivial, by simp⟩,
            trivial, by simp [Sel.childMatched, PSel.hasSel]⟩, ?_, ?_⟩
        · simp [conflict, pconflict, Sel.childMatched, PSel.hasSel]
          exact hc
        · simp only [score, pscore, Bool.toNat_true, Bool.toNat_false,
            add_zero, zero_add]
          have hb : (m + 1 + k) / 3 + 1 = (m + 4 + k) / 3 := by omega
          have hba : (m + 1 + k) / 3 ≤ (m + 1) / 2 := by omega
          show score sel + 1 = min ((m + 4) / 2) ((m + 4 + k) / 3)
          rw [hs, Nat.min_eq_right hba, ← hb]
          exact (Nat.min_eq_right (by omega)).symm
termination_by n _ _ => n

/-- **§4 路径闭式 (5)**：aim(P_N, k) = min(⌊N/2⌋, ⌊(N+k)/3⌋)，
其中 N = n+1 为顶点数，1 ≤ k。 -/
theorem aim_chain (n k : ℕ) (hk : 1 ≤ k) :
    aim (chain n) k = min ((n + 1) / 2) ((n + 1 + k) / 3) := by
  obtain ⟨hupper, hachieve⟩ := aim_spec (chain n) k
  obtain ⟨sel, hv, hc, hs⟩ := chain_exists n k hk
  have hle : min ((n + 1) / 2) ((n + 1 + k) / 3) ≤ aim (chain n) k := by
    rw [← hs]; exact hupper sel hv hc
  have hge : aim (chain n) k ≤ min ((n + 1) / 2) ((n + 1 + k) / 3) := by
    rcases hachieve with h0 | ⟨sel, hv, hc, hs⟩
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨h1, h2, -, -, -⟩ := chain_bounds n sel hv
      rw [← hs]
      omega
  exact le_antisymm hge hle

/-- 匹配数 ν(T)：冲突预算不受限（k = n）时的最大匹配大小。 -/
def nu (t : RTree) : ℕ := aim t (size t)

theorem nu_spec (t : RTree) :
    (∀ sel : Sel t, valid sel → score sel ≤ nu t) ∧
    (nu t = 0 ∨ ∃ sel : Sel t, valid sel ∧ score sel = nu t) := by
  obtain ⟨hupper, hachieve⟩ := aim_spec t (size t)
  constructor
  · intro sel hv
    exact hupper sel hv (conflict_lt_size t sel false)
  · rcases hachieve with h0 | ⟨sel, hv, -, hs⟩
    · exact Or.inl h0
    · exact Or.inr ⟨sel, hv, hs⟩

/-- §5 引用恒等式（Crupi–Ficarra–Lax, Theorem 3.6）：
reg(I(T)^[k]) = k + aim(T,k)（1 ≤ k ≤ ν(T)）。
此为外部代数定理，作具名假设，未形式化。 -/
def CflRegularity (reg : RTree → ℕ → ℕ) : Prop :=
  ∀ t k, 1 ≤ k → k ≤ nu t → reg t k = k + aim t k

/-- §5 应用：DP 算出 aim 后即得正则性值，工作量仍为 O(nk)。 -/
theorem reg_eq_of_cfl {reg : RTree → ℕ → ℕ} (h : CflRegularity reg)
    (t : RTree) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ nu t) :
    reg t k = k + aim t k ∧ work k t ≤ 2 * k * size t :=
  ⟨h t k hk1 hk2, work_le_two k hk1 t⟩

/-- 整题组装：§2 DP 正确性、§3 工作量界、§4 路径闭式。 -/
theorem tam_main (t : RTree) (K : ℕ) (hK : 1 ≤ K) :
    Correct t ∧ work K t ≤ 2 * K * size t ∧
    ∀ n k, 1 ≤ k → aim (chain n) k
      = min ((n + 1) / 2) ((n + 1 + k) / 3) :=
  ⟨dp_correct t, work_le_two K hK t, fun n k hk => aim_chain n k hk⟩

end Tam
