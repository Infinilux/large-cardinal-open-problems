/-
整题补齐（续 TamCorrect）：§3 截断卷积复杂度。

原文：数组截断到 min(K, s) 项（s 为部分子树顶点数）后，每次合并的
max-plus 卷积量为 O(min(K,a)·min(K,b))（a 为已处理部分大小，
b 为子节点子树大小）；势函数 Φ(s) = s² (s≤K)，2Ks-K² (s≥K)，
合并满足 Φ(a+b)-Φ(a)-Φ(b) ≥ min(K,a)·min(K,b)（原文 (4)），
望远镜求和得总卷积量 O(nK)。

本文件形式化：势函数不等式 (4)（`phi_merge`）、合并工作量函数
`work`（按原文计数模型：每次合并计 min(K,a)·min(K,b) 次卷积运算）
的界 `work_le`：work(K,T) + n ≤ Φ(K,n) ≤ 2Kn（K≥1）。
空间方面形式化数组支撑界：DP 数组在预算 b ≥ n 处为 ⊥
（`dp_support`），即每棵完成子树的数组长度至多为其顶点数，
与原文 O(n) 空间论证的数组长度部分对应。
-/
import TamCorrect

namespace Tam

/-- 原文势函数 Φ。 -/
def Φ (K s : ℕ) : ℕ := if s ≤ K then s ^ 2 else 2 * K * s - K ^ 2

/-- 原文 (4)：Φ(a+b) - Φ(a) - Φ(b) ≥ min(K,a)·min(K,b)
（写成无减法形式）。 -/
theorem phi_merge (K a b : ℕ) :
    Φ K a + Φ K b + min K a * min K b ≤ Φ K (a + b) := by
  by_cases ha : a ≤ K <;> by_cases hb : b ≤ K
  · by_cases hab : a + b ≤ K
    · simp only [Φ, if_pos ha, if_pos hb, if_pos hab,
        min_eq_right ha, min_eq_right hb]
      nlinarith [Nat.mul_le_mul_left a (Nat.le_add_right b a),
        Nat.mul_le_mul_left b (Nat.le_add_left a b)]
    · have hK : K ≤ a + b := le_of_not_ge hab
      have hsub : K ^ 2 ≤ 2 * K * (a + b) := by
        calc K ^ 2 = K * K := by ring
          _ ≤ K * (a + b) := Nat.mul_le_mul_left K hK
          _ ≤ 2 * K * (a + b) := by
              have : K * (a + b) ≤ 2 * (K * (a + b)) := by omega
              calc K * (a + b) ≤ 2 * (K * (a + b)) := this
                _ = 2 * K * (a + b) := by ring
      simp only [Φ, if_pos ha, if_pos hb, if_neg hab,
        min_eq_right ha, min_eq_right hb]
      zify [hsub]
      nlinarith [sq_nonneg ((a : ℤ) - b),
        mul_nonneg (show (0 : ℤ) ≤ a + b - K by
          have hK' : (K : ℤ) ≤ a + b := by exact_mod_cast hK
          linarith)
          (show (0 : ℤ) ≤ K by positivity),
        mul_le_mul_of_nonneg_left
          (show (a : ℤ) + b - K ≤ a by
            have : (K : ℤ) ≤ a + b := by exact_mod_cast hK
            linarith [show (0 : ℤ) ≤ b by positivity])
          (show (0 : ℤ) ≤ a + b - K by
            have hK' : (K : ℤ) ≤ a + b := by exact_mod_cast hK
            linarith)]
  · -- a ≤ K < b
    have hKb : K < b := lt_of_not_ge hb
    have hab : ¬ a + b ≤ K := by omega
    have hsub1 : K ^ 2 ≤ 2 * K * b := by
      calc K ^ 2 = K * K := by ring
        _ ≤ K * b := Nat.mul_le_mul_left K (le_of_lt hKb)
        _ ≤ 2 * K * b := by
            have : K * b ≤ 2 * (K * b) := by omega
            calc K * b ≤ 2 * (K * b) := this
              _ = 2 * K * b := by ring
    have hsub2 : K ^ 2 ≤ 2 * K * (a + b) := by
      calc K ^ 2 ≤ 2 * K * b := hsub1
        _ ≤ 2 * K * (a + b) := by
            apply Nat.mul_le_mul_left
            omega
    simp only [Φ, if_pos ha, if_neg hb, if_neg hab,
      min_eq_right ha, min_eq_left (le_of_lt hKb)]
    zify [hsub1, hsub2]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ K - a by
        have : (a : ℤ) ≤ K := by exact_mod_cast ha
        linarith)
      (show (0 : ℤ) ≤ a by positivity)]
  · -- b ≤ K < a（对称）
    have hKa : K < a := lt_of_not_ge ha
    have hab : ¬ a + b ≤ K := by omega
    have hsub1 : K ^ 2 ≤ 2 * K * a := by
      calc K ^ 2 = K * K := by ring
        _ ≤ K * a := Nat.mul_le_mul_left K (le_of_lt hKa)
        _ ≤ 2 * K * a := by
            have : K * a ≤ 2 * (K * a) := by omega
            calc K * a ≤ 2 * (K * a) := this
              _ = 2 * K * a := by ring
    have hsub2 : K ^ 2 ≤ 2 * K * (a + b) := by
      calc K ^ 2 ≤ 2 * K * a := hsub1
        _ ≤ 2 * K * (a + b) := by
            apply Nat.mul_le_mul_left
            omega
    simp only [Φ, if_neg ha, if_pos hb, if_neg hab,
      min_eq_left (le_of_lt hKa), min_eq_right hb]
    zify [hsub1, hsub2]
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ K - b by
        have : (b : ℤ) ≤ K := by exact_mod_cast hb
        linarith)
      (show (0 : ℤ) ≤ b by positivity)]
  · -- K < a, K < b
    have hKa : K < a := lt_of_not_ge ha
    have hKb : K < b := lt_of_not_ge hb
    have hab : ¬ a + b ≤ K := by omega
    have hsub : ∀ s, K < s → K ^ 2 ≤ 2 * K * s := by
      intro s hs
      calc K ^ 2 = K * K := by ring
        _ ≤ K * s := Nat.mul_le_mul_left K (le_of_lt hs)
        _ ≤ 2 * K * s := by
            have : K * s ≤ 2 * (K * s) := by omega
            calc K * s ≤ 2 * (K * s) := this
              _ = 2 * K * s := by ring
    simp only [Φ, if_neg ha, if_neg hb, if_neg hab,
      min_eq_left (le_of_lt hKa), min_eq_left (le_of_lt hKb)]
    zify [hsub a hKa, hsub b hKb, hsub (a + b) (by omega)]
    nlinarith

theorem phi_le (K n : ℕ) : Φ K n ≤ 2 * K * n := by
  unfold Φ
  by_cases h : n ≤ K
  · rw [if_pos h]
    calc n ^ 2 = n * n := by ring
      _ ≤ K * n := Nat.mul_le_mul_right n h
      _ ≤ 2 * K * n := by
          have : K * n ≤ 2 * (K * n) := by omega
          calc K * n ≤ 2 * (K * n) := this
            _ = 2 * K * n := by ring
  · rw [if_neg h]
    exact Nat.sub_le _ _

/-- 合并工作量：处理子节点列表时，每次合并计
min(K, 已处理大小)·min(K, 子树大小) 次卷积运算（原文计数模型）。 -/
def workList (K : ℕ) : List RTree → ℕ → ℕ
  | [], _ => 0
  | w :: cs, a => min K a * min K (size w) + workList K cs (a + size w)

/-- 整棵树的总卷积工作量。 -/
def work (K : ℕ) : RTree → ℕ
  | .node cs => (cs.map (work K)).sum + workList K cs 1
termination_by t => sizeOf t
decreasing_by
  simp_wf
  exact lt_of_lt_of_le (List.sizeOf_lt_of_mem ‹_›) (Nat.le_add_left _ _)

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- 望远镜求和：子节点列表的合并工作量被势函数差控制。 -/
theorem workList_le (K : ℕ) (cs : List RTree) (a : ℕ) :
    workList K cs a + Φ K a + (cs.map (fun w => Φ K (size w))).sum
      ≤ Φ K (a + (cs.map size).sum) := by
  induction cs generalizing a with
  | nil => simp [workList]
  | cons w cs ih =>
    have h1 := ih (a := a + size w)
    have h2 := phi_merge K a (size w)
    simp only [List.map_cons, List.sum_cons, workList]
    have hassoc : a + (size w + (cs.map size).sum)
        = a + size w + (cs.map size).sum := by omega
    rw [hassoc]
    omega

/-- **§3 主界**：总卷积工作量 + n ≤ Φ(K,n)（K ≥ 1）。 -/
theorem work_le : ∀ (K : ℕ), 1 ≤ K → ∀ t : RTree,
    work K t + size t ≤ Φ K (size t)
  | K, hK, .node cs => by
    have ih : ∀ w ∈ cs, work K w + size w ≤ Φ K (size w) :=
      fun w _ => work_le K hK w
    have hsum : (cs.map (fun w => work K w + size w)).sum
        ≤ (cs.map (fun w => Φ K (size w))).sum :=
      sum_map_le cs _ _ (fun w hw => ih w hw)
    have hmap : (cs.map (fun w => work K w + size w)).sum
        = (cs.map (work K)).sum + (cs.map size).sum := by
      induction cs with
      | nil => simp
      | cons w cs ih' => simp [ih']; omega
    have hlist := workList_le K cs 1
    have hΦ1 : Φ K 1 = 1 := by simp [Φ, hK]
    have hw : work K (RTree.node cs)
        = (cs.map (work K)).sum + workList K cs 1 := by rw [work]
    have hs : size (RTree.node cs) = 1 + (cs.map size).sum := by rw [size]
    rw [hw, hs]
    omega
termination_by _ _ t => sizeOf t
decreasing_by
  simp_wf
  exact lt_of_lt_of_le (List.sizeOf_lt_of_mem ‹_›) (Nat.le_add_left _ _)

/-- 总卷积工作量 O(nK)：work(K,T) ≤ 2Kn。 -/
theorem work_le_two (K : ℕ) (hK : 1 ≤ K) (t : RTree) :
    work K t ≤ 2 * K * size t :=
  le_trans (Nat.le_of_succ_le (by
    have := work_le K hK t
    have := size_pos t
    omega)) (phi_le K (size t))

/-- 冲突数小于顶点数（冲突边是子树内部边）。 -/
theorem conflict_lt_size : ∀ (t : RTree) (sel : Sel t) (μ : Bool),
    conflict μ sel < size t
  | .node cs, sel, μ => by
    have ih : ∀ w ∈ cs, ∀ (sel : Sel w) (μ : Bool),
        conflict μ sel < size w :=
      fun w _ sel μ => conflict_lt_size w sel μ
    obtain ⟨p⟩ := sel
    have hlist : ∀ (cs' : List RTree) (p : PSel cs') (μ : Bool),
        (∀ w ∈ cs', ∀ (sel : Sel w) (μ : Bool), conflict μ sel < size w) →
        pconflict μ p ≤ (cs'.map size).sum := by
      intro cs'
      induction cs' with
      | nil =>
        intro p μ _
        cases p with
        | nil => exact Nat.zero_le _
      | cons w cs' ih' =>
        intro p μ hIH
        cases p with
        | cons sel rest here =>
          have h1 : conflict here sel < size w :=
            hIH w (by simp) sel here
          have h2 := ih' rest μ
            (fun x hx => hIH x (List.mem_cons_of_mem w hx))
          show (if μ && !here && sel.childMatched then 1 else 0)
              + conflict here sel + pconflict μ rest
            ≤ (List.map size (w :: cs')).sum
          simp only [List.map_cons, List.sum_cons]
          by_cases hc : (μ && !here && sel.childMatched) = true
          · rw [if_pos hc]; omega
          · rw [if_neg hc]; omega
    show pconflict (μ || p.hasSel) p < size (RTree.node cs)
    rw [size]
    have := hlist cs p (μ || p.hasSel) ih
    omega
termination_by t _ _ => sizeOf t
decreasing_by
  simp_wf
  exact lt_of_lt_of_le (List.sizeOf_lt_of_mem ‹_›) (Nat.le_add_left _ _)

/-- 数组支撑界：预算 b ≥ n 处 DP 值为 ⊥（数组长度至多 n）。 -/
theorem dp_support (t : RTree) (s : St) {b : ℕ} (hb : size t ≤ b) :
    dp t s b = ⊥ := by
  cases h : dp t s b with
  | bot => rfl
  | coe m =>
    obtain ⟨sel, -, -, hc, -⟩ := (dp_correct t).1 s b m h
    have := conflict_lt_size t sel s.parent
    omega

end Tam
