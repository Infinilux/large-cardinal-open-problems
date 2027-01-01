import LinearDAGLowerBound
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Σ-链 reset 自动机 pastification：共享翻译、线性 DAG 界与下界链

补齐 `adjacent-math/sigma-chain-pastification/paper/LinearDAG.md` 全文：
§1 共享翻译构造与语义正确性、§2 DAG 子公式计数 O(|C|)、
§3 下界链 C_h 构造（公式下界部分在 `LinearDAGLowerBound.lean`）。

编码：AP = Fin m，Σ = Fin m → Bool；公式命题取 ℕ，前 m 个为 AP。
链有 n 个分量，分量 i 状态集 {0,…,k i - 1}，初态 q0 i，
局部字母 (a, r)：a ∈ Σ，r 为前一分量在当前字母之前的状态
（i = 0 时 r = 0 为哑元）。每字母作用为恒等或常值 reset。
|C| = Σ_i k i * |Σ_i|，|Σ_0| = 2^m，|Σ_i| = 2^m * k (i-1)（i ≥ 1）。
-/

namespace Sc

open Formula Finset

/-- Σ-链 reset 自动机。 -/
structure Chain where
  m : ℕ
  n : ℕ
  k : ℕ → ℕ
  q0 : ℕ → ℕ
  acc : ℕ → ℕ → Bool
  δ : ℕ → (Fin m → Bool) → ℕ → ℕ → ℕ
  hn : 1 ≤ n
  hk : ∀ i < n, 1 ≤ k i
  hq0 : ∀ i < n, q0 i < k i
  hδlt : ∀ i < n, ∀ a r q, q < k i → δ i a r q < k i
  hreset : ∀ i < n, ∀ a r,
    (∀ q < k i, δ i a r q = q) ∨ (∃ c < k i, ∀ q < k i, δ i a r q = c)


/-- 全部赋值 Fin m → Bool 的可计算枚举。 -/
def vecs : (m : ℕ) → List (Fin m → Bool)
  | 0 => [fun i => i.elim0]
  | m + 1 => (vecs m).flatMap fun f => [Fin.cons false f, Fin.cons true f]

theorem vecs_length (m : ℕ) : (vecs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vecs, ih, pow_succ, mul_comm]

theorem mem_vecs {m : ℕ} (a : Fin m → Bool) : a ∈ vecs m := by
  induction m with
  | zero =>
      simp only [vecs, List.mem_singleton]
      funext i; exact i.elim0
  | succ m ih =>
      simp only [vecs, List.mem_flatMap, List.mem_cons, List.mem_singleton]
      refine ⟨fun i => a i.succ, ih _, ?_⟩
      cases h : a 0
      · left; funext i
        refine Fin.cases ?_ ?_ i
        · simp [h]
        · intro j; simp
      · right; left; funext i
        refine Fin.cases ?_ ?_ i
        · simp [h]
        · intro j; simp

namespace Chain

variable (C : Chain)

/-- 分量 i 的局部字母表大小 |Σ_i|。 -/
def sigSize (i : ℕ) : ℕ := if i = 0 then 2 ^ C.m else 2 ^ C.m * C.k (i - 1)

/-- 链大小 |C| = Σ_i k i * |Σ_i|。 -/
def size : ℕ := ∑ i ∈ range C.n, C.k i * C.sigSize i

/-- 分量 i 的局部字母表（列表形式）。 -/
def letters (i : ℕ) : List ((Fin C.m → Bool) × ℕ) :=
  if i = 0 then (vecs C.m).map (·, 0)
  else (vecs C.m) ×ˢ List.range (C.k (i - 1))

theorem letters_length (i : ℕ) : (C.letters i).length = C.sigSize i := by
  unfold letters sigSize
  by_cases hi : i = 0 <;> simp [hi, vecs_length, List.length_product]

theorem mem_letters {i : ℕ} {l : (Fin C.m → Bool) × ℕ} :
    l ∈ C.letters i ↔ i = 0 ∧ l.2 = 0 ∨ i ≠ 0 ∧ l.2 < C.k (i - 1) := by
  by_cases hi : i = 0
  · subst hi
    simp only [letters, if_true, List.mem_map, mem_vecs, true_and, ne_eq,
      not_true_eq_false, false_and, or_false, and_true]
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro h; exact ⟨l.1, Prod.ext rfl h.symm⟩
  · simp only [letters, if_neg hi, ne_eq, hi, not_false_eq_true, true_and,
      false_and, false_or]
    constructor
    · intro h
      have := (@List.mem_product _ _ _ _ l.1 l.2).mp (by simpa using h)
      simpa using this.2
    · intro h
      have : (l.1, l.2) ∈ vecs C.m ×ˢ List.range (C.k (i - 1)) :=
        (@List.mem_product _ _ _ _ l.1 l.2).mpr ⟨mem_vecs l.1, by simpa using h⟩
      simpa using this

/-- 字母 (a, r) 对分量 i 是否恒等作用。 -/
def isId (i : ℕ) (l : (Fin C.m → Bool) × ℕ) : Prop :=
  ∀ q < C.k i, C.δ i l.1 l.2 q = q

instance (i : ℕ) (l : (Fin C.m → Bool) × ℕ) : Decidable (C.isId i l) :=
  decidable_of_iff (∀ q ∈ range (C.k i), C.δ i l.1 l.2 q = q) (by simp [isId, eq_comm])

/-- 恒等字母集 E_i。 -/
def E (i : ℕ) : List ((Fin C.m → Bool) × ℕ) := (C.letters i).filter (C.isId i)

/-- reset 到 q 的非恒等字母集 R_{i,q}（常值由 δ 在 0 处的值读出）。 -/
def R (i q : ℕ) : List ((Fin C.m → Bool) × ℕ) :=
  (C.letters i).filter (fun l => ¬ C.isId i l ∧ C.δ i l.1 l.2 0 = q)

/-- 一步转移：分量 i 读 (a, 前一分量旧状态)。 -/
def step (a : Fin C.m → Bool) (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  C.δ i a (if i = 0 then 0 else s (i - 1)) (s i)

/-- 从状态向量 s 出发读 w 后的状态向量。 -/
def runFrom : (ℕ → ℕ) → List (Fin C.m → Bool) → ℕ → ℕ
  | s, [] => s
  | s, a :: w => runFrom (C.step a s) w

/-- 读 w 后各分量状态（初态出发）。 -/
def run (w : List (Fin C.m → Bool)) : ℕ → ℕ := C.runFrom C.q0 w

theorem runFrom_append_singleton (s : ℕ → ℕ) (w : List (Fin C.m → Bool))
    (a : Fin C.m → Bool) : C.runFrom s (w ++ [a]) = C.step a (C.runFrom s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (s := C.step b s)

theorem run_append_singleton (w : List (Fin C.m → Bool)) (a : Fin C.m → Bool) :
    C.run (w ++ [a]) = C.step a (C.run w) :=
  C.runFrom_append_singleton C.q0 w a

theorem run_nil : C.run [] = C.q0 := rfl

/-- 状态合法性：读任意词后分量 i < n 的状态 < k i。 -/
theorem run_lt {w : List (Fin C.m → Bool)} {i : ℕ} (hi : i < C.n) :
    C.run w i < C.k i := by
  induction w using List.reverseRecOn with
  | nil => exact C.hq0 i hi
  | append_singleton w a ih =>
      rw [C.run_append_singleton]
      exact C.hδlt i hi a _ _ ih

/-- 链接受 w（非空且每分量在接受集）。 -/
def accept (w : List (Fin C.m → Bool)) : Prop :=
  w ≠ [] ∧ ∀ i < C.n, C.acc i (C.run w i) = true

instance (w : List (Fin C.m → Bool)) : Decidable (C.accept w) := by
  unfold accept; infer_instance

end Chain

/-- 大析取（foldr，共享后缀）。 -/
def bigOr : List (Formula ℕ) → Formula ℕ
  | [] => .const false
  | φ :: l => .or φ (bigOr l)

/-- 大合取（foldr，共享后缀）。 -/
def bigAnd : List (Formula ℕ) → Formula ℕ
  | [] => .const true
  | φ :: l => .and φ (bigAnd l)

theorem eval_bigOr (l : List (Formula ℕ)) (w : List (ℕ → Bool)) :
    eval (bigOr l) w = decide (∃ φ ∈ l, eval φ w = true) := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih =>
      simp only [bigOr, eval_or, ih, List.mem_cons, exists_prop]
      cases h : eval φ w <;> simp [h]

theorem eval_bigAnd (l : List (Formula ℕ)) (w : List (ℕ → Bool)) :
    eval (bigAnd l) w = decide (∀ φ ∈ l, eval φ w = true) := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih =>
      simp only [bigAnd, eval_and, ih, List.mem_cons, forall_eq_or_imp]
      cases h : eval φ w <;> simp [h]

/-- 赋值前缀测试：T j f 测前 j 个命题恰为 f（共享前缀树）。 -/
def T : (j : ℕ) → (Fin j → Bool) → Formula ℕ
  | 0, _ => .const true
  | j + 1, f => .and (T j (fun i => f i.castSucc)) (.lit j (f ⟨j, Nat.lt_succ_self j⟩))

namespace Chain

variable (C : Chain)

/-- 字母 a ∈ Σ 的完整测试 A_a。 -/
def A (a : Fin C.m → Bool) : Formula ℕ := T C.m a

/-- 字母嵌入公式字母（前 m 个命题）。 -/
def embed (a : Fin C.m → Bool) : ℕ → Bool :=
  fun j => if h : j < C.m then a ⟨j, h⟩ else false

theorem embed_apply {a : Fin C.m → Bool} {j : ℕ} (h : j < C.m) :
    C.embed a j = a ⟨j, h⟩ := dif_pos h

theorem eval_prefixT {j : ℕ} (f : Fin j → Bool) {w : List (ℕ → Bool)} (hw : w ≠ [])
    (x : ℕ → Bool) (hx : w.getLast hw = x) :
    eval (T j f) w = decide (∀ i : Fin j, x i = f i) := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
      have hlast : eval (.lit j (f ⟨j, Nat.lt_succ_self j⟩) : Formula ℕ) w
          = decide (x j = f ⟨j, Nat.lt_succ_self j⟩) := by
        unfold Formula.eval
        rw [List.getLast?_eq_getLast hw, hx]
        cases h1 : x j <;> cases h2 : f ⟨j, Nat.lt_succ_self j⟩ <;> simp [h1, h2]
      simp only [T, eval_and, ih _, hlast]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : (i : ℕ) < j
        · have := h1 ⟨i, hi⟩
          simpa using this
        · have : i = ⟨j, Nat.lt_succ_self j⟩ := by
            ext; simp; omega
          rw [this]; exact h2
      · intro h
        refine ⟨fun i => ?_, h ⟨j, Nat.lt_succ_self j⟩⟩
        have := h i.castSucc
        simpa using this

theorem eval_A {a : Fin C.m → Bool} {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval (C.A a) (w.map C.embed) = decide (w.getLast hw = a) := by
  have hne : w.map C.embed ≠ [] := by simp [hw]
  have hlast : (w.map C.embed).getLast hne = C.embed (w.getLast hw) := by
    rw [List.getLast_map]
  rw [A, eval_prefixT a hne _ hlast]
  congr 1
  refine propext ⟨?_, ?_⟩
  · intro h
    funext i
    have := h i
    rwa [C.embed_apply i.isLt] at this
  · intro h i
    rw [h, C.embed_apply i.isLt]

/-- S 一步递推（任意词尾加一字母）。 -/
theorem eval_S_append_singleton (α β : Formula ℕ) (W : List (ℕ → Bool))
    (x : ℕ → Bool) :
    eval (.S α β) (W ++ [x])
      = (eval β (W ++ [x]) || (eval α (W ++ [x]) && eval (.S α β) W)) := by
  have h : (W ++ [x]).inits.tail = W.inits.tail ++ [W ++ [x]] := by
    rw [List.inits_append]
    have hne : W.inits ≠ [] := by
      intro hh
      have := List.length_inits W
      rw [hh] at this; simp at this
    rw [List.tail_append_of_ne_nil hne]
    simp [List.inits]
  show (W ++ [x]).inits.tail.foldl _ false = _
  rw [h, List.foldl_append, eval_S]
  simp

/-- T 一步递推。 -/
theorem eval_T_append_singleton (α β : Formula ℕ) (W : List (ℕ → Bool))
    (x : ℕ → Bool) :
    eval (.T α β) (W ++ [x])
      = (eval β (W ++ [x]) && (eval α (W ++ [x]) || eval (.T α β) W)) := by
  have h : (W ++ [x]).inits.tail = W.inits.tail ++ [W ++ [x]] := by
    rw [List.inits_append]
    have hne : W.inits ≠ [] := by
      intro hh
      have := List.length_inits W
      rw [hh] at this; simp at this
    rw [List.tail_append_of_ne_nil hne]
    simp [List.inits]
  show (W ++ [x]).inits.tail.foldl _ true = _
  rw [h, List.foldl_append, eval_T]
  simp

-- 局部字母测试 P_{i,l}、恒等析取 I_i、reset 析取 B_{i,q}、
-- 状态公式 Ψ_{i,q}（互递归，P_{i+1} 只引用 Ψ_i）。
mutual
  def Ptest (C : Chain) : (i : ℕ) → (Fin C.m → Bool) × ℕ → Formula ℕ
    | 0, l => C.A l.1
    | i + 1, l => .and (C.A l.1)
        (if l.2 = C.q0 i then .Z (Psi C i l.2) else .Y (Psi C i l.2))
  termination_by i _ => 3 * i
  def Iform (C : Chain) (i : ℕ) : Formula ℕ := bigOr ((C.E i).map (Ptest C i))
  termination_by 3 * i + 1
  def Bform (C : Chain) (i q : ℕ) : Formula ℕ := bigOr ((C.R i q).map (Ptest C i))
  termination_by 3 * i + 1
  def Psi (C : Chain) (i q : ℕ) : Formula ℕ :=
    if q = C.q0 i then .or (.S (Iform C i) (Bform C i q)) (.T (.const false) (Iform C i))
    else .S (Iform C i) (Bform C i q)
  termination_by 3 * i + 2
end

/-- 最终公式 φ = ∧_i ∨_{q∈F_i} Ψ_{i,q}。 -/
def phi : Formula ℕ :=
  bigAnd ((List.range C.n).map fun i =>
    bigOr (((List.range (C.k i)).filter (fun q => C.acc i q)).map (C.Psi i)))

/-- 词 w 最后一步呈现给分量 i 的局部字母。 -/
def presented (i : ℕ) (w : List (Fin C.m → Bool)) (hw : w ≠ []) :
    (Fin C.m → Bool) × ℕ :=
  (w.getLast hw, if i = 0 then 0 else C.run w.dropLast (i - 1))

theorem presented_mem_letters {i : ℕ} (hi : i < C.n) {w : List (Fin C.m → Bool)}
    (hw : w ≠ []) : C.presented i w hw ∈ C.letters i := by
  rw [C.mem_letters]
  by_cases h0 : i = 0
  · left; exact ⟨h0, by simp [presented, h0]⟩
  · right
    refine ⟨h0, ?_⟩
    simp only [presented, if_neg h0]
    exact C.run_lt (by omega)

theorem presented_append_singleton (i : ℕ) (w : List (Fin C.m → Bool))
    (a : Fin C.m → Bool) :
    C.presented i (w ++ [a]) (by simp) =
      (a, if i = 0 then 0 else C.run w (i - 1)) := by
  simp [presented]

/-- P 测试正确性（由 Ψ_{i-1} 正确性推出，i = 0 直接）。 -/
theorem eval_Ptest_of_psi {i : ℕ} (hi : i < C.n)
    (hpsi : i ≠ 0 → ∀ q < C.k (i - 1), ∀ w : List (Fin C.m → Bool), w ≠ [] →
      eval (C.Psi (i - 1) q) (w.map C.embed) = decide (C.run w (i - 1) = q))
    {l : (Fin C.m → Bool) × ℕ} (hl : l ∈ C.letters i)
    {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval (C.Ptest i l) (w.map C.embed) = decide (l = C.presented i w hw) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have hl2 : l.2 = 0 := by
      have := (C.mem_letters.mp hl)
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd rfl h
    unfold Chain.Ptest
    rw [C.eval_A hw]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, presented, if_true]
    constructor
    · intro h; exact Prod.ext h.symm hl2
    · intro h; exact (Prod.mk.injEq .. |>.mp h).1.symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hl2 : l.2 < C.k j := by
      have := (C.mem_letters.mp hl)
      rcases this with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · simpa using h
    unfold Chain.Ptest
    rw [eval_and, C.eval_A hw]
    have hYZ : eval (if l.2 = C.q0 j then .Z (C.Psi j l.2) else .Y (C.Psi j l.2))
        (w.map C.embed) = decide (l.2 = C.run w.dropLast j) := by
      by_cases hlen : w.length = 1
      · obtain ⟨a, rfl⟩ : ∃ a, w = [a] := by
          match w with
          | [a] => exact ⟨a, rfl⟩
          | [] => simp at hw
          | _ :: _ :: _ => simp at hlen
        simp only [List.dropLast_singleton, C.run_nil]
        by_cases hr : l.2 = C.q0 j
        · rw [if_pos hr]
          show eval (.Z (C.Psi j l.2)) ([a].map C.embed) = _
          simp [eval_Z, hr]
        · rw [if_neg hr]
          show eval (.Y (C.Psi j l.2)) ([a].map C.embed) = _
          simp [eval_Y, hr]
      · have hdl : w.dropLast ≠ [] := by
          intro h
          have : w.length ≤ 1 := by
            have := List.length_dropLast (xs := w)
            rw [h] at this; simp at this; omega
          interval_cases h' : w.length <;> simp_all
        have hmap : (w.map C.embed).dropLast = w.dropLast.map C.embed := by
          rw [List.dropLast_eq_take, List.dropLast_eq_take, List.map_take]
          simp
        have hlen2 : 2 ≤ (w.map C.embed).length := by
          simp only [List.length_map]
          have : 0 < w.length := List.length_pos_of_ne_nil hw
          omega
        by_cases hr : l.2 = C.q0 j
        · rw [if_pos hr]
          show eval (.Z (C.Psi j l.2)) (w.map C.embed) = _
          rw [eval_Z, if_pos hlen2, hmap]
          have hh := hpsi (by omega) l.2 hl2 _ hdl
          rw [show j + 1 - 1 = j from rfl] at hh
          rw [hh]; congr 1; exact propext eq_comm
        · rw [if_neg hr]
          show eval (.Y (C.Psi j l.2)) (w.map C.embed) = _
          rw [eval_Y, if_pos hlen2, hmap]
          have hh := hpsi (by omega) l.2 hl2 _ hdl
          rw [show j + 1 - 1 = j from rfl] at hh
          rw [hh]; congr 1; exact propext eq_comm
    rw [hYZ]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    simp only [presented]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1.symm (by simpa using h2)
    · intro h
      have h' := Prod.mk.injEq .. |>.mp h
      exact ⟨h'.1.symm, by simpa using h'.2⟩


theorem mem_E {i : ℕ} {l : (Fin C.m → Bool) × ℕ} :
    l ∈ C.E i ↔ l ∈ C.letters i ∧ C.isId i l := by simp [E]

theorem mem_R {i q : ℕ} {l : (Fin C.m → Bool) × ℕ} :
    l ∈ C.R i q ↔ l ∈ C.letters i ∧ ¬ C.isId i l ∧ C.δ i l.1 l.2 0 = q := by
  simp [R, and_assoc]

/-- I_i 语义：当前呈现字母恒等作用。 -/
theorem eval_Iform {i : ℕ} (hi : i < C.n)
    (hptest : ∀ l ∈ C.letters i, ∀ w : List (Fin C.m → Bool), ∀ hw : w ≠ [],
      eval (C.Ptest i l) (w.map C.embed) = decide (l = C.presented i w hw))
    {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval (C.Iform i) (w.map C.embed) = decide (C.isId i (C.presented i w hw)) := by
  unfold Chain.Iform
  rw [eval_bigOr]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨φ, ⟨l, hl, rfl⟩, hφ⟩
    rw [hptest l (C.mem_E.mp hl).1 w hw] at hφ
    have : l = C.presented i w hw := of_decide_eq_true hφ
    rw [← this]; exact (C.mem_E.mp hl).2
  · intro h
    exact ⟨C.Ptest i (C.presented i w hw),
      ⟨C.presented i w hw, C.mem_E.mpr ⟨C.presented_mem_letters hi hw, h⟩, rfl⟩,
      by rw [hptest _ (C.presented_mem_letters hi hw) w hw]; simp⟩

/-- B_{i,q} 语义：当前呈现字母非恒等且 reset 到 q。 -/
theorem eval_Bform {i q : ℕ} (hi : i < C.n)
    (hptest : ∀ l ∈ C.letters i, ∀ w : List (Fin C.m → Bool), ∀ hw : w ≠ [],
      eval (C.Ptest i l) (w.map C.embed) = decide (l = C.presented i w hw))
    {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval (C.Bform i q) (w.map C.embed) =
      decide (¬ C.isId i (C.presented i w hw) ∧
        C.δ i (C.presented i w hw).1 (C.presented i w hw).2 0 = q) := by
  unfold Chain.Bform
  rw [eval_bigOr]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨φ, ⟨l, hl, rfl⟩, hφ⟩
    rw [hptest l (C.mem_R.mp hl).1 w hw] at hφ
    have hle : l = C.presented i w hw := of_decide_eq_true hφ
    obtain ⟨-, h1, h2⟩ := C.mem_R.mp hl
    rw [← hle]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨C.Ptest i (C.presented i w hw),
      ⟨C.presented i w hw,
        C.mem_R.mpr ⟨C.presented_mem_letters hi hw, h1, h2⟩, rfl⟩,
      by rw [hptest _ (C.presented_mem_letters hi hw) w hw]; simp⟩


/-- Ψ 正确性的 snoc 归纳步（P 测试正确性作为输入）。 -/
theorem eval_Psi_aux {i : ℕ} (hi : i < C.n) {q : ℕ} (hq : q < C.k i)
    (hptest : ∀ l ∈ C.letters i, ∀ w : List (Fin C.m → Bool), ∀ hw : w ≠ [],
      eval (C.Ptest i l) (w.map C.embed) = decide (l = C.presented i w hw))
    {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval (C.Psi i q) (w.map C.embed) = decide (C.run w i = q) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w a ihw =>
      have hw' : w ++ [a] ≠ [] := by simp
      have hpr : C.presented i (w ++ [a]) hw' =
          (a, if i = 0 then 0 else C.run w (i - 1)) :=
        C.presented_append_singleton i w a
      have hI : eval (C.Iform i) ((w ++ [a]).map C.embed) =
          decide (C.isId i (a, if i = 0 then 0 else C.run w (i - 1))) := by
        rw [C.eval_Iform hi hptest hw', hpr]
      have hB : eval (C.Bform i q) ((w ++ [a]).map C.embed) =
          decide (¬ C.isId i (a, if i = 0 then 0 else C.run w (i - 1)) ∧
            C.δ i a (if i = 0 then 0 else C.run w (i - 1)) 0 = q) := by
        rw [C.eval_Bform hi hptest hw', hpr]
      have hrun : C.run (w ++ [a]) i =
          C.δ i a (if i = 0 then 0 else C.run w (i - 1)) (C.run w i) := by
        rw [C.run_append_singleton]; rfl
      have hrlt : C.run w i < C.k i := by
        cases w with
        | nil => exact C.hq0 i hi
        | cons b w => exact C.run_lt hi
      have hmap : (w ++ [a]).map C.embed = w.map C.embed ++ [C.embed a] := by simp
      -- S/T 在 w 上的值
      set sVal := eval (.S (C.Iform i) (C.Bform i q)) (w.map C.embed) with hsVal
      set tVal := eval (.T (.const false) (C.Iform i)) (w.map C.embed) with htVal
      have hPsi_w : eval (C.Psi i q) (w.map C.embed) =
          if q = C.q0 i then sVal || tVal else sVal := by
        unfold Chain.Psi
        split_ifs with hq0
        · rw [eval_or]
        · rfl
      have hPsi' : eval (C.Psi i q) ((w ++ [a]).map C.embed) =
          ((eval (C.Bform i q) ((w ++ [a]).map C.embed) ||
            (eval (C.Iform i) ((w ++ [a]).map C.embed) && sVal)) ||
          (if q = C.q0 i then
            eval (C.Iform i) ((w ++ [a]).map C.embed) && tVal else false)) := by
        have hS := eval_S_append_singleton (C.Iform i) (C.Bform i q)
          (w.map C.embed) (C.embed a)
        have hT := eval_T_append_singleton (.const false) (C.Iform i)
          (w.map C.embed) (C.embed a)
        rw [← hmap] at hS hT
        unfold Chain.Psi
        split_ifs with hq0
        · rw [eval_or, hS, hT,
            show eval (.const false : Formula ℕ) ((w ++ [a]).map C.embed) = false from rfl,
            Bool.false_or, ← hsVal, ← htVal]
        · rw [hS, Bool.or_false, ← hsVal]
      rw [hPsi', hI, hB, hrun]
      by_cases hid : C.isId i (a, if i = 0 then 0 else C.run w (i - 1))
      · have hδ : C.δ i a (if i = 0 then 0 else C.run w (i - 1)) (C.run w i) =
            C.run w i := hid _ hrlt
        rw [hδ]
        simp only [hid, decide_true, not_true_eq_false, false_and, decide_false,
          Bool.false_or, Bool.true_and]
        by_cases hw0 : w = []
        · subst hw0
          have hs0 : sVal = false := rfl
          have ht0 : tVal = true := rfl
          rw [hs0, ht0]
          by_cases hq0 : q = C.q0 i
          · simp [hq0, C.run_nil]
          · simp [hq0, Ne.symm hq0, C.run_nil]
        · have ih := ihw hw0
          rw [hPsi_w] at ih
          by_cases hq0 : q = C.q0 i <;> simp [hq0] at ih ⊢ <;> exact ih
      · obtain ⟨c, hc, hδc⟩ : ∃ c < C.k i, ∀ q' < C.k i,
            C.δ i a (if i = 0 then 0 else C.run w (i - 1)) q' = c := by
          rcases C.hreset i hi a (if i = 0 then 0 else C.run w (i - 1)) with h | h
          · exact absurd h hid
          · exact h
        have hδ0 : C.δ i a (if i = 0 then 0 else C.run w (i - 1)) 0 = c :=
          hδc 0 (C.hk i hi)
        have hδ : C.δ i a (if i = 0 then 0 else C.run w (i - 1)) (C.run w i) = c :=
          hδc _ hrlt
        rw [hδ, hδ0]
        simp [hid]

/-- Ψ_{i,q} 语义正确性：分量 i 读 w 后状态为 q。 -/
theorem eval_Psi : ∀ {i : ℕ}, i < C.n → ∀ {q : ℕ}, q < C.k i →
    ∀ {w : List (Fin C.m → Bool)}, w ≠ [] →
    eval (C.Psi i q) (w.map C.embed) = decide (C.run w i = q) := by
  intro i
  induction i with
  | zero =>
      intro hi q hq w hw
      have hptest : ∀ l ∈ C.letters 0, ∀ w : List (Fin C.m → Bool), ∀ hw : w ≠ [],
          eval (C.Ptest 0 l) (w.map C.embed) = decide (l = C.presented 0 w hw) :=
        fun l hl w hw => C.eval_Ptest_of_psi hi (fun h => absurd rfl h) hl hw
      exact C.eval_Psi_aux hi hq hptest hw
  | succ j ih =>
      intro hi q hq w hw
      have hptest : ∀ l ∈ C.letters (j + 1), ∀ w : List (Fin C.m → Bool),
          ∀ hw : w ≠ [], eval (C.Ptest (j + 1) l) (w.map C.embed) =
            decide (l = C.presented (j + 1) w hw) :=
        fun l hl w hw => C.eval_Ptest_of_psi hi
          (fun _ q' hq' w' hw' => ih (by omega) hq' hw') hl hw
      exact C.eval_Psi_aux hi hq hptest hw


/-- φ 语义正确性：L(φ) = L(C)（非空词）。 -/
theorem eval_phi {w : List (Fin C.m → Bool)} (hw : w ≠ []) :
    eval C.phi (w.map C.embed) = decide (C.accept w) := by
  unfold Chain.phi
  rw [eval_bigAnd]
  apply Bool.eq_iff_iff.mpr
  unfold Chain.accept
  simp only [decide_eq_true_eq, List.mem_map, List.mem_range, hw, true_and]
  constructor
  · intro h
    refine ⟨hw, fun i hi => ?_⟩
    have := h (bigOr (((List.range (C.k i)).filter (fun q => C.acc i q)).map
      (C.Psi i))) ⟨i, hi, rfl⟩
    rw [eval_bigOr] at this
    obtain ⟨ψ, hψ, hψeval⟩ := of_decide_eq_true this
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hψ
    obtain ⟨q, ⟨hqk, hqacc⟩, rfl⟩ := hψ
    rw [C.eval_Psi hi hqk hw] at hψeval
    have : C.run w i = q := of_decide_eq_true hψeval
    rw [this]; exact hqacc
  · intro h φ hφ
    obtain ⟨i, hi, rfl⟩ := hφ
    rw [eval_bigOr]
    apply decide_eq_true_eq.mpr
    refine ⟨C.Psi i (C.run w i), ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨C.run w i, ⟨C.run_lt hi, h.2 i hi⟩, rfl⟩
    · rw [C.eval_Psi hi (C.run_lt hi) hw]; simp

/-- 下界链 C_h：h 个两状态分量，识别 L_h = Σ^h Σ*（AP = {p}）。 -/
def chainH (h : ℕ) (hh : 1 ≤ h) : Chain where
  m := 1
  n := h
  k := fun _ => 2
  q0 := fun _ => 0
  acc := fun _ q => decide (q = 1)
  δ := fun i _ r _ => if i = 0 then 1 else min r 1
  hn := hh
  hk := fun _ _ => by norm_num
  hq0 := fun _ _ => by norm_num
  hδlt := by
    intro i _ a r q _
    by_cases hi : i = 0 <;> simp [hi]
  hreset := by
    intro i _ a r
    right
    refine ⟨if i = 0 then 1 else min r 1, by by_cases hi : i = 0 <;> simp [hi],
      fun q _ => rfl⟩

/-- C_h 运行：读 m 字母后分量 i 为 1 ⟺ i < m。 -/
theorem run_chainH (h : ℕ) (hh : 1 ≤ h) (w : List (Fin 1 → Bool)) (i : ℕ) :
    (chainH h hh).run w i = if i < w.length then 1 else 0 := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
      rfl
  | append_singleton w a ih =>
      rw [show (chainH h hh).run (w ++ [a]) i =
          (chainH h hh).step a ((chainH h hh).run w) i from
        congrFun ((chainH h hh).run_append_singleton w a) i]
      unfold Chain.step
      by_cases hi : i = 0
      · subst hi
        show (1 : ℕ) = if 0 < (w ++ [a]).length then 1 else 0
        simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        show min ((chainH h hh).run w j) 1 =
          if j + 1 < (w ++ [a]).length then 1 else 0
        rw [ih j]
        simp only [List.length_append, List.length_singleton]
        by_cases hj : j < w.length <;> simp [hj]

/-- C_h 接受 ⟺ 词长 ≥ h。 -/
theorem accept_chainH (h : ℕ) (hh : 1 ≤ h) {w : List (Fin 1 → Bool)} (hw : w ≠ []) :
    (chainH h hh).accept w ↔ h ≤ w.length := by
  unfold Chain.accept
  constructor
  · intro hacc
    have hacc := hacc.2
    have := hacc (h - 1) (show h - 1 < h by omega)
    rw [run_chainH] at this
    by_contra hlt
    push Not at hlt
    simp only [show ¬ h - 1 < w.length by omega, ↓reduceIte] at this
    change decide ((0 : ℕ) = 1) = true at this
    simp at this
  · intro hlen
    refine ⟨hw, fun i hi => ?_⟩
    have hi' : i < h := hi
    show decide ((chainH h hh).run w i = 1) = true
    rw [run_chainH]
    simp [show i < w.length by omega]

/-- |C_h| = 8h - 4 = |Σ|(4h - 2)。 -/
theorem size_chainH (h : ℕ) (hh : 1 ≤ h) : (chainH h hh).size = 8 * h - 4 := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have hterm : ∀ i : ℕ, (chainH (h' + 1) hh).k i * (chainH (h' + 1) hh).sigSize i =
      if i = 0 then 4 else 8 := by
    intro i
    by_cases hi : i = 0 <;> simp [sigSize, chainH, hi]
  unfold Chain.size
  change (∑ i ∈ range (h' + 1), (chainH (h' + 1) hh).k i *
    (chainH (h' + 1) hh).sigSize i) = 8 * (h' + 1) - 4
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_range_succ']
  simp [Finset.sum_const, nsmul_eq_mul]
  omega


end Chain

end Sc
