import Mathlib.Tactic

/-!
# 半透明词自动机：具体语义、§1 单 `#` 限制、§2 减半轮次

覆盖范围：原文 `IndependentNonSemilinearity.md` 的自动机定义与 global
maximal-prefix 语义、§1（单 `#` 时只能是 `(ab|cd)*#` 后进入 `s`）、
§2（每轮减半、界 `countAB ≤ 2 ^ countCD`、极值词接受）。
§3 纤维界在兄弟模块 `SemilinearFiberBound.lean`，本模块不依赖它。

字母表 `Σ = {a,b,c,d,#}`，状态 `q₀,s,A,B₀,B,e`，`e` 为唯一 sentinel 接受态。
半透明集 `τ`（下 `tw_tau`，以列表列出其元素）：
`τ(q₀) = {ab,cd} ∪ {#x : x ∈ Σ}`（即 ab、cd、#a、#b、#c、#d、##），
`τ(s) = τ(B₀) = τ(e) = ∅`，`τ(A) = {bab}`，`τ(B) = {ab}`。
普通转移 `δ`（下 `tw_delta`）：`δ(q₀,#)=s`，`δ(s,a)=A`，
`δ(A,a)=A`、`δ(A,c)=B₀`、`δ(A,b)=e`，`δ(B₀,b)=B`，
`δ(B,b)=B`、`δ(B,d)=s`，其余未定义（拒绝）。
语义：在状态 `q` 跳过 `τ(q)*` 的最长前缀，读/删下一个字母（未定义则拒绝），
删后从剩余词左端重启；剩余词全在 `τ(q)*` 时由 sentinel 决定（仅 `e` 接受）。
-/

namespace Tw

/-- 字母表 `Σ = {a,b,c,d,#}`。 -/
inductive Sym | a | b | c | d | hash
deriving DecidableEq, Repr

/-- 状态集 `{q₀,s,A,B₀,B,e}`。 -/
inductive State | q0 | s | A | B0 | B | e
deriving DecidableEq, Repr

/-- 配对块：`AB ↦ ab`，`CD ↦ cd`。 -/
inductive Block | AB | CD
deriving DecidableEq, Repr

/-- 词的 `n` 次重复：`tw_rep w 0 = []`，`tw_rep w (n+1) = w ++ tw_rep w n`。 -/
def tw_rep : List Sym → ℕ → List Sym
  | _, 0 => []
  | w, n + 1 => w ++ tw_rep w n

/-- 配对块列拼成的词。 -/
def blocksWord : List Block → List Sym
  | [] => []
  | Block.AB :: l => [Sym.a, Sym.b] ++ blocksWord l
  | Block.CD :: l => [Sym.c, Sym.d] ++ blocksWord l

/-- 块列中 `AB` 的个数。 -/
def countAB : List Block → ℕ
  | [] => 0
  | Block.AB :: l => countAB l + 1
  | Block.CD :: l => countAB l

/-- 块列中 `CD` 的个数。 -/
def countCD : List Block → ℕ
  | [] => 0
  | Block.AB :: l => countCD l
  | Block.CD :: l => countCD l + 1

/-- 半透明集 `τ(q)`，以列表列出元素（见文件头）。 -/
def tw_tau : State → List (List Sym)
  | State.q0 =>
      [[Sym.a, Sym.b], [Sym.c, Sym.d], [Sym.hash, Sym.a], [Sym.hash, Sym.b],
       [Sym.hash, Sym.c], [Sym.hash, Sym.d], [Sym.hash, Sym.hash]]
  | State.s => []
  | State.A => [[Sym.b, Sym.a, Sym.b]]
  | State.B0 => []
  | State.B => [[Sym.a, Sym.b]]
  | State.e => []

/-- `τ(q)*`：`τ(q)` 中词的有限拼接。 -/
inductive tw_star (q : State) : List Sym → Prop
  | nil : tw_star q []
  | cons {u v : List Sym} (hu : u ∈ tw_tau q) (hv : tw_star q v) :
      tw_star q (u ++ v)

/-- 普通转移 `δ`；`none` 表示未定义（拒绝）。 -/
def tw_delta : State → Sym → Option State
  | State.q0, Sym.hash => some State.s
  | State.s, Sym.a => some State.A
  | State.A, Sym.a => some State.A
  | State.A, Sym.c => some State.B0
  | State.A, Sym.b => some State.e
  | State.B0, Sym.b => some State.B
  | State.B, Sym.b => some State.B
  | State.B, Sym.d => some State.s
  | _, _ => none

/-- 二字母块的贪心跳过：首二字母满足 `p` 就吃掉并继续，否则停。 -/
def tw_skip_pair (p : Sym → Sym → Bool) : List Sym → ℕ
  | x :: y :: r => if p x y then 2 + tw_skip_pair p r else 0
  | _ => 0

/-- `q₀` 的跳过：吃 `ab`、`cd`、`#x` 块。 -/
def tw_skip_q0 : List Sym → ℕ :=
  tw_skip_pair fun x y =>
    decide ((x = Sym.a ∧ y = Sym.b) ∨ (x = Sym.c ∧ y = Sym.d) ∨ x = Sym.hash)

/-- `A` 的跳过：吃 `bab` 块。 -/
def tw_skip_A : List Sym → ℕ
  | x :: y :: z :: r =>
      if x = Sym.b ∧ y = Sym.a ∧ z = Sym.b then 3 + tw_skip_A r else 0
  | _ => 0

/-- `B` 的跳过：吃 `ab` 块。 -/
def tw_skip_B : List Sym → ℕ :=
  tw_skip_pair fun x y => decide (x = Sym.a ∧ y = Sym.b)

/-- 各状态的跳过长度（`τ` 为空的状态跳过 0）。 -/
def tw_skip : State → List Sym → ℕ
  | State.q0 => tw_skip_q0
  | State.s => fun _ => 0
  | State.A => tw_skip_A
  | State.B0 => fun _ => 0
  | State.B => tw_skip_B
  | State.e => fun _ => 0

/-- 带燃料的运行：跳过最长半透明前缀后读/删下一字母并重启；
跳过后为空则 sentinel 决定（仅 `e` 接受）。每步词长减一。 -/
def tw_run : ℕ → State → List Sym → Bool
  | 0, _, _ => false
  | n + 1, q, w =>
      match w.drop (tw_skip q w) with
      | [] => decide (q = State.e)
      | x :: r =>
          match tw_delta q x with
          | none => false
          | some q' => tw_run n q' (w.take (tw_skip q w) ++ r)

/-- 从状态 `q` 出发接受词 `w`（燃料取词长加一，足够走完全程）。 -/
def acceptsFrom (q : State) (w : List Sym) : Prop :=
  tw_run (w.length + 1) q w = true

/-- 从初始状态 `q₀` 出发接受。 -/
def accepts (w : List Sym) : Prop := acceptsFrom State.q0 w



/-! ## 重复词与块词的基本引理 -/

/-- 重复次数相加对应拼接。 -/
theorem tw_rep_add (w : List Sym) (m n : ℕ) :
    tw_rep w m ++ tw_rep w n = tw_rep w (m + n) := by
  induction m with
  | zero => simp [tw_rep]
  | succ m ih => simp [tw_rep, List.append_assoc, ih, Nat.succ_add]

/-- 重复的右端展开：`w^(n+1) = w^n ++ w`。 -/
theorem tw_rep_succ' (w : List Sym) (n : ℕ) :
    tw_rep w (n + 1) = tw_rep w n ++ w := by
  have h := tw_rep_add w n 1
  simp [tw_rep] at h
  exact h.symm

/-- 重复词的长度。 -/
theorem tw_rep_length (w : List Sym) (n : ℕ) :
    (tw_rep w n).length = n * w.length := by
  induction n with
  | zero => simp [tw_rep]
  | succ n ih => simp [tw_rep, ih, Nat.succ_mul, List.length_append, Nat.add_comm]

/-- 块词对拼接分配。 -/
theorem tw_blocksWord_append (l₁ l₂ : List Block) :
    blocksWord (l₁ ++ l₂) = blocksWord l₁ ++ blocksWord l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b l ih => cases b <;> simp [blocksWord, ih]

/-- 块词长度是块数的两倍。 -/
theorem tw_blocksWord_length (l : List Block) :
    (blocksWord l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [blocksWord, ih] <;> omega

/-- `m` 个 `AB` 块拼成 `(ab)^m`。 -/
theorem tw_blocksWord_replicate_AB (m : ℕ) :
    blocksWord (List.replicate m Block.AB) = tw_rep [Sym.a, Sym.b] m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, blocksWord, tw_rep, ih]

/-- `k` 个 `CD` 块拼成 `(cd)^k`。 -/
theorem tw_blocksWord_replicate_CD (k : ℕ) :
    blocksWord (List.replicate k Block.CD) = tw_rep [Sym.c, Sym.d] k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, blocksWord, tw_rep, ih]

/-- `countAB` 对拼接分配。 -/
theorem tw_countAB_append (l₁ l₂ : List Block) :
    countAB (l₁ ++ l₂) = countAB l₁ + countAB l₂ := by
  induction l₁ with
  | nil => simp [countAB]
  | cons b l ih =>
      cases b
      · simp [countAB, ih]
        omega
      · simp [countAB, ih]

/-- `countCD` 对拼接分配。 -/
theorem tw_countCD_append (l₁ l₂ : List Block) :
    countCD (l₁ ++ l₂) = countCD l₁ + countCD l₂ := by
  induction l₁ with
  | nil => simp [countCD]
  | cons b l ih =>
      cases b
      · simp [countCD, ih]
      · simp [countCD, ih]
        omega

/-- 重复块的计数。 -/
theorem tw_count_replicate_AB (m : ℕ) :
    countAB (List.replicate m Block.AB) = m ∧
    countCD (List.replicate m Block.AB) = 0 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
      simp [List.replicate_succ, countAB, countCD, ih]

/-- 重复块的计数。 -/
theorem tw_count_replicate_CD (k : ℕ) :
    countAB (List.replicate k Block.CD) = 0 ∧
    countCD (List.replicate k Block.CD) = k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      simp [List.replicate_succ, countAB, countCD, ih]

/-- 块词中 `a` 的个数等于 `AB` 块数。 -/
theorem tw_count_a_blocks (l : List Block) :
    (blocksWord l).count Sym.a = countAB l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b <;> simp [blocksWord, countAB, ih]

/-- 块词中 `c` 的个数等于 `CD` 块数。 -/
theorem tw_count_c_blocks (l : List Block) :
    (blocksWord l).count Sym.c = countCD l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b <;> simp [blocksWord, countCD, ih]

/-- 块词中没有 `#`。 -/
theorem tw_count_hash_blocks (l : List Block) :
    (blocksWord l).count Sym.hash = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b <;> simp [blocksWord, ih]

/-! ## 一步转移的刻画 -/

/-- 一步读删：跳过 `k` 个字母后读 `x` 并转到 `q'`，
接受性等价于删去 `x` 后的词从 `q'` 接受。 -/
theorem tw_accepts_step {q q' : State} {w r : List Sym} {k : ℕ} {x : Sym}
    (hk : tw_skip q w = k) (hd : w.drop k = x :: r)
    (hδ : tw_delta q x = some q') :
    acceptsFrom q w ↔ acceptsFrom q' (w.take k ++ r) := by
  have hlen : (w.take k ++ r).length + 1 = w.length := by
    have h1 : (w.drop k).length = r.length + 1 := by rw [hd]; rfl
    have h2 : (w.drop k).length = w.length - k := List.length_drop
    have h3 : k ≤ w.length := by omega
    simp [List.length_append, List.length_take, h3]
    omega
  unfold acceptsFrom
  rw [hlen]
  simp only [tw_run, hk, hd, hδ]

/-- sentinel 情形：跳过后为空时，仅 `e` 接受。 -/
theorem tw_accepts_sentinel {q : State} {w : List Sym} {k : ℕ}
    (hk : tw_skip q w = k) (hd : w.drop k = []) :
    acceptsFrom q w ↔ q = State.e := by
  unfold acceptsFrom
  simp only [tw_run, hk, hd, decide_eq_true_eq]

/-- 转移未定义则拒绝。 -/
theorem tw_not_accepts_none {q : State} {w r : List Sym} {k : ℕ} {x : Sym}
    (hk : tw_skip q w = k) (hd : w.drop k = x :: r)
    (hδ : tw_delta q x = none) :
    ¬ acceptsFrom q w := by
  unfold acceptsFrom
  simp only [tw_run, hk, hd, hδ, Bool.false_eq_true, not_false_eq_true]

/-- 形如 `P ++ x :: r` 且跳过恰为 `P` 时的一步读删。 -/
theorem tw_accepts_cons {q q' : State} {P r : List Sym} {x : Sym}
    (hskip : tw_skip q (P ++ x :: r) = P.length)
    (hδ : tw_delta q x = some q') :
    acceptsFrom q (P ++ x :: r) ↔ acceptsFrom q' (P ++ r) := by
  have h := tw_accepts_step hskip (w := P ++ x :: r) (k := P.length) (r := r)
    (by rw [List.drop_left]) hδ
  rwa [List.take_left] at h

/-- 形如 `P ++ x :: r` 且跳过恰为 `P`、转移未定义时拒绝。 -/
theorem tw_not_accepts_cons {q : State} {P r : List Sym} {x : Sym}
    (hskip : tw_skip q (P ++ x :: r) = P.length)
    (hδ : tw_delta q x = none) :
    ¬ acceptsFrom q (P ++ x :: r) :=
  tw_not_accepts_none hskip (r := r) (by rw [List.drop_left]) hδ

/-- 跳过整个词时 sentinel 决定。 -/
theorem tw_accepts_whole {q : State} {P : List Sym}
    (hskip : tw_skip q P = P.length) :
    acceptsFrom q P ↔ q = State.e :=
  tw_accepts_sentinel hskip (by simp)

/-- `e` 恰接受空词。 -/
theorem tw_accepts_e {w : List Sym} :
    acceptsFrom State.e w ↔ w = [] := by
  cases w with
  | nil =>
      constructor
      · intro _; rfl
      · intro _
        exact (tw_accepts_whole (q := State.e) (P := []) rfl).mpr rfl
  | cons x r =>
      constructor
      · intro h
        exact absurd h (tw_not_accepts_cons (P := []) rfl (by cases x <;> rfl))
      · intro h; simp at h


/-! ## 前缀码与跳过的最长性 -/

/-- 同一状态的半透明词长度相同（`q₀` 全为二字母，`A`、`B` 为单点集）。 -/
theorem tw_tau_length_eq {q : State} {u v : List Sym}
    (hu : u ∈ tw_tau q) (hv : v ∈ tw_tau q) : u.length = v.length := by
  cases q <;>
    simp only [tw_tau, List.mem_cons, List.mem_nil_iff, or_false] at hu hv
  · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [hu, hv]
  · rw [hu, hv]

/-- 每个 `τ(q)` 是有限前缀码：其中词互不为真前缀，
即若 `v = u ++ t` 且 `u, v ∈ τ(q)`，则 `t = []`。 -/
theorem tw_prefix_codes (q : State) (u v t : List Sym)
    (hu : u ∈ tw_tau q) (hv : v ∈ tw_tau q) (h : v = u ++ t) : t = [] := by
  have h1 := tw_tau_length_eq hu hv
  have h2 : v.length = u.length + t.length := by
    rw [h, List.length_append]
  cases t with
  | nil => rfl
  | cons x t => simp at h2; omega

/-- `τ(q₀)` 的二字母块刻画。 -/
theorem tw_tau_q0_iff (u : List Sym) :
    u ∈ tw_tau State.q0 ↔
      ∃ x y, u = [x, y] ∧
        ((x = Sym.a ∧ y = Sym.b) ∨ (x = Sym.c ∧ y = Sym.d) ∨ x = Sym.hash) := by
  constructor
  · intro h
    simp only [tw_tau, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, rfl, by simp⟩
  · rintro ⟨x, y, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl)⟩
    · simp [tw_tau]
    · simp [tw_tau]
    · cases y <;> simp [tw_tau]

/-- `τ(B)` 的二字母块刻画。 -/
theorem tw_tau_B_iff (u : List Sym) :
    u ∈ tw_tau State.B ↔
      ∃ x y, u = [x, y] ∧ (x = Sym.a ∧ y = Sym.b) := by
  constructor
  · intro h
    simp only [tw_tau, List.mem_singleton] at h
    rw [h]
    exact ⟨Sym.a, Sym.b, rfl, rfl, rfl⟩
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    simp [tw_tau]

/-- `τ(q)*` 的分解：空词，或首块加尾。 -/
theorem tw_star_cases {q : State} {v : List Sym} (hs : tw_star q v) :
    v = [] ∨ ∃ u t, u ∈ tw_tau q ∧ v = u ++ t ∧ tw_star q t := by
  cases hs with
  | nil => exact Or.inl rfl
  | cons hu hv => exact Or.inr ⟨_, _, hu, rfl, hv⟩

/-- 二字母块贪心跳过的规格：跳过前缀在 `τ(q)*` 中且最长。 -/
theorem tw_skip_pair_spec {p : Sym → Sym → Bool} {q : State}
    (htau : ∀ u, u ∈ tw_tau q ↔ ∃ x y, u = [x, y] ∧ p x y = true)
    (w : List Sym) :
    tw_star q (w.take (tw_skip_pair p w)) ∧
      ∀ v, v <+: w → tw_star q v → v.length ≤ tw_skip_pair p w := by
  have aux : ∀ n w, w.length ≤ n →
      tw_star q (w.take (tw_skip_pair p w)) ∧
        ∀ v, v <+: w → tw_star q v → v.length ≤ tw_skip_pair p w := by
    intro n
    induction n with
    | zero =>
        intro w hw
        have hw0 : w = [] := by
          cases w with
          | nil => rfl
          | cons x w => simp at hw
        subst hw0
        refine ⟨tw_star.nil, ?_⟩
        intro v hv _
        obtain ⟨t, ht⟩ := hv
        cases v with
        | nil => simp [tw_skip_pair]
        | cons x v => simp at ht
    | succ n ih =>
        intro w hw
        cases w with
        | nil =>
            refine ⟨tw_star.nil, ?_⟩
            intro v hv _
            obtain ⟨t, ht⟩ := hv
            cases v with
            | nil => simp [tw_skip_pair]
            | cons x v => simp at ht
        | cons x w' =>
            cases w' with
            | nil =>
                refine ⟨tw_star.nil, ?_⟩
                intro v hv hs
                rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
                · simp [tw_skip_pair]
                · obtain ⟨x₁, y₁, rfl, -⟩ := (htau u).mp hu
                  have hle := hv.length_le
                  simp at hle
            | cons y r =>
                by_cases hp : p x y = true
                · have hskip : tw_skip_pair p (x :: y :: r) =
                      2 + tw_skip_pair p r := by
                    simp [tw_skip_pair, hp]
                  have hr : r.length ≤ n := by
                    simp at hw; omega
                  obtain ⟨hstar, hmax⟩ := ih r hr
                  refine ⟨?_, ?_⟩
                  · rw [hskip]
                    have htake : (x :: y :: r).take (2 + tw_skip_pair p r) =
                        [x, y] ++ r.take (tw_skip_pair p r) := by
                      simp [show 2 + tw_skip_pair p r =
                          (tw_skip_pair p r + 1) + 1 from by omega,
                        List.take_succ_cons]
                    rw [htake]
                    exact tw_star.cons ((htau _).mpr ⟨x, y, rfl, hp⟩) hstar
                  · intro v hv hs
                    rw [hskip]
                    rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, ht⟩
                    · simp
                    · obtain ⟨x₁, y₁, rfl, -⟩ := (htau u).mp hu
                      obtain ⟨s, hs_eq⟩ := hv
                      have hpre : t <+: r := ⟨s, by
                        have h := List.append_inj (s₁ := [x, y])
                          (s₂ := [x₁, y₁]) (t₁ := r) (t₂ := t ++ s)
                          (by rw [show [x, y] ++ r = x :: y :: r from rfl, ← hs_eq,
                          List.append_assoc]) rfl
                        exact h.2.symm⟩
                      have hle := hmax t hpre ht
                      simp
                      omega
                · have hskip : tw_skip_pair p (x :: y :: r) = 0 := by
                    simp [tw_skip_pair, hp]
                  refine ⟨?_, ?_⟩
                  · rw [hskip]
                    exact tw_star.nil
                  · intro v hv hs
                    rw [hskip]
                    rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
                    · simp
                    · obtain ⟨x₁, y₁, rfl, hp₁⟩ := (htau u).mp hu
                      obtain ⟨s, hs_eq⟩ := hv
                      have h := List.append_inj (s₁ := [x, y])
                        (s₂ := [x₁, y₁]) (t₁ := r) (t₂ := t ++ s)
                        (by rw [show [x, y] ++ r = x :: y :: r from rfl,
                          ← hs_eq, List.append_assoc]) rfl
                      simp at h
                      obtain ⟨rfl, rfl⟩ := h.1
                      exact absurd hp₁ hp
  exact aux w.length w le_rfl

/-- `A` 的跳过规格：跳过 `(bab)^j` 前缀且最长。 -/
theorem tw_skip_A_spec (w : List Sym) :
    tw_star State.A (w.take (tw_skip_A w)) ∧
      ∀ v, v <+: w → tw_star State.A v → v.length ≤ tw_skip_A w := by
  have aux : ∀ n w, w.length ≤ n →
      tw_star State.A (w.take (tw_skip_A w)) ∧
        ∀ v, v <+: w → tw_star State.A v → v.length ≤ tw_skip_A w := by
    intro n
    induction n with
    | zero =>
        intro w hw
        have hw0 : w = [] := by
          cases w with
          | nil => rfl
          | cons x w => simp at hw
        subst hw0
        refine ⟨tw_star.nil, ?_⟩
        intro v hv _
        obtain ⟨t, ht⟩ := hv
        cases v with
        | nil => simp [tw_skip_A]
        | cons x v => simp at ht
    | succ n ih =>
        intro w hw
        cases w with
        | nil =>
            refine ⟨tw_star.nil, ?_⟩
            intro v hv _
            obtain ⟨t, ht⟩ := hv
            cases v with
            | nil => simp [tw_skip_A]
            | cons x v => simp at ht
        | cons x w' =>
            cases w' with
            | nil =>
                refine ⟨tw_star.nil, ?_⟩
                intro v hv hs
                rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
                · simp [tw_skip_A]
                · simp only [tw_tau, List.mem_singleton] at hu
                  rw [hu] at hv
                  have hle := hv.length_le
                  simp at hle
            | cons y w'' =>
                cases w'' with
                | nil =>
                    refine ⟨tw_star.nil, ?_⟩
                    intro v hv hs
                    rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
                    · simp [tw_skip_A]
                    · simp only [tw_tau, List.mem_singleton] at hu
                      rw [hu] at hv
                      have hle := hv.length_le
                      simp at hle
                | cons z r =>
                    by_cases hcond : x = Sym.b ∧ y = Sym.a ∧ z = Sym.b
                    · obtain ⟨rfl, rfl, rfl⟩ := hcond
                      have hskip : tw_skip_A (Sym.b :: Sym.a :: Sym.b :: r) =
                          3 + tw_skip_A r := by
                        simp [tw_skip_A]
                      have hr : r.length ≤ n := by
                        simp at hw; omega
                      obtain ⟨hstar, hmax⟩ := ih r hr
                      refine ⟨?_, ?_⟩
                      · rw [hskip]
                        have htake :
                            (Sym.b :: Sym.a :: Sym.b :: r).take
                                (3 + tw_skip_A r) =
                              [Sym.b, Sym.a, Sym.b] ++ r.take (tw_skip_A r) := by
                          simp [show 3 + tw_skip_A r =
                              ((tw_skip_A r + 1) + 1) + 1 from by omega,
                            List.take_succ_cons]
                        rw [htake]
                        exact tw_star.cons (by simp [tw_tau]) hstar
                      · intro v hv hs
                        rw [hskip]
                        rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, ht⟩
                        · simp
                        · simp only [tw_tau, List.mem_singleton] at hu
                          subst hu
                          obtain ⟨s, hs_eq⟩ := hv
                          have hpre : t <+: r := ⟨s, by
                            have h := List.append_inj
                              (s₁ := [Sym.b, Sym.a, Sym.b])
                              (s₂ := [Sym.b, Sym.a, Sym.b]) (t₁ := r)
                              (t₂ := t ++ s)
                              (by rw [show [Sym.b, Sym.a, Sym.b] ++ r =
                                  Sym.b :: Sym.a :: Sym.b :: r from rfl,
                                ← hs_eq, List.append_assoc]) rfl
                            exact h.2.symm⟩
                          have hle := hmax t hpre ht
                          simp
                          omega
                    · have hskip : tw_skip_A (x :: y :: z :: r) = 0 := by
                        simp [tw_skip_A, hcond]
                      refine ⟨?_, ?_⟩
                      · rw [hskip]
                        exact tw_star.nil
                      · intro v hv hs
                        rw [hskip]
                        rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
                        · simp
                        · simp only [tw_tau, List.mem_singleton] at hu
                          subst hu
                          obtain ⟨s, hs_eq⟩ := hv
                          have h := List.append_inj (s₁ := [x, y, z])
                            (s₂ := [Sym.b, Sym.a, Sym.b]) (t₁ := r)
                            (t₂ := t ++ s)
                            (by rw [show [x, y, z] ++ r = x :: y :: z :: r
                                from rfl, ← hs_eq, List.append_assoc]) rfl
                          simp at h
                          exact absurd h.1 hcond
  exact aux w.length w le_rfl

/-- `τ` 为空且跳过为零的状态（`s`、`B₀`、`e`）的跳过规格。 -/
theorem tw_skip_empty_spec {q : State} (hτ : tw_tau q = [])
    (hskip : ∀ w, tw_skip q w = 0) (w : List Sym) :
    tw_star q (w.take (tw_skip q w)) ∧
      ∀ v, v <+: w → tw_star q v → v.length ≤ tw_skip q w := by
  refine ⟨?_, ?_⟩
  · rw [hskip]
    exact tw_star.nil
  · intro v _ hs
    rw [hskip]
    rcases tw_star_cases hs with rfl | ⟨u, t, hu, rfl, -⟩
    · simp
    · rw [hτ] at hu
      simp at hu

/-- 跳过规格（global maximal-prefix 语义的核心）：
在状态 `q` 跳过的前缀属于 `τ(q)*`，且是 `w` 的最长此类前缀。 -/
theorem tw_skip_spec (q : State) (w : List Sym) :
    tw_star q (w.take (tw_skip q w)) ∧
      ∀ v, v <+: w → tw_star q v → v.length ≤ tw_skip q w := by
  cases q with
  | q0 =>
      exact tw_skip_pair_spec (q := State.q0) (fun u => by
        simp only [decide_eq_true_eq]
        exact tw_tau_q0_iff u) w
  | s => exact tw_skip_empty_spec rfl (fun _ => rfl) w
  | A => exact tw_skip_A_spec w
  | B0 => exact tw_skip_empty_spec rfl (fun _ => rfl) w
  | B =>
      exact tw_skip_pair_spec (q := State.B) (fun u => by
        simp only [decide_eq_true_eq]
        exact tw_tau_B_iff u) w
  | e => exact tw_skip_empty_spec rfl (fun _ => rfl) w

/-! ## 跳过长度的计算引理 -/

/-- 二字母块重复的跳过。 -/
theorem tw_skip_pair_rep {p : Sym → Sym → Bool} {x y : Sym}
    (hp : p x y = true) (t : ℕ) (X : List Sym) :
    tw_skip_pair p (tw_rep [x, y] t ++ X) = 2 * t + tw_skip_pair p X := by
  induction t with
  | zero => simp [tw_rep]
  | succ t ih =>
      have h : tw_rep [x, y] (t + 1) ++ X =
          x :: y :: (tw_rep [x, y] t ++ X) := by
        simp [tw_rep]
      rw [h]
      simp [tw_skip_pair, hp, ih]
      omega

/-- `q₀` 跳过整段块词。 -/
theorem tw_skip_q0_blocks (l : List Block) (X : List Sym) :
    tw_skip_q0 (blocksWord l ++ X) = 2 * l.length + tw_skip_q0 X := by
  induction l with
  | nil => simp [blocksWord]
  | cons b l ih =>
      cases b
      · have h : blocksWord (Block.AB :: l) ++ X =
            Sym.a :: Sym.b :: (blocksWord l ++ X) := by
          simp [blocksWord]
        rw [h]
        have hskip : tw_skip_q0 (Sym.a :: Sym.b :: (blocksWord l ++ X)) =
            2 + tw_skip_q0 (blocksWord l ++ X) := by
          simp [tw_skip_q0, tw_skip_pair]
        rw [hskip, ih]
        simp
        omega
      · have h : blocksWord (Block.CD :: l) ++ X =
            Sym.c :: Sym.d :: (blocksWord l ++ X) := by
          simp [blocksWord]
        rw [h]
        have hskip : tw_skip_q0 (Sym.c :: Sym.d :: (blocksWord l ++ X)) =
            2 + tw_skip_q0 (blocksWord l ++ X) := by
          simp [tw_skip_q0, tw_skip_pair]
        rw [hskip, ih]
        simp
        omega

/-- `A` 跳过 `(bab)^j`。 -/
theorem tw_skip_A_rep (j : ℕ) (X : List Sym) :
    tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] j ++ X) =
      3 * j + tw_skip_A X := by
  induction j with
  | zero => simp [tw_rep]
  | succ j ih =>
      have h : tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++ X =
          Sym.b :: Sym.a :: Sym.b ::
            (tw_rep [Sym.b, Sym.a, Sym.b] j ++ X) := by
        simp [tw_rep]
      rw [h]
      simp [tw_skip_A, ih]
      omega

/-- `B` 跳过 `(ab)^t`。 -/
theorem tw_skip_B_rep (t : ℕ) (X : List Sym) :
    tw_skip_B (tw_rep [Sym.a, Sym.b] t ++ X) = 2 * t + tw_skip_B X :=
  tw_skip_pair_rep rfl t X

/-- `A` 在以 `a` 开头处停下。 -/
theorem tw_skip_A_cons_a (X : List Sym) : tw_skip_A (Sym.a :: X) = 0 := by
  cases X with
  | nil => rfl
  | cons y X => cases X <;> simp [tw_skip_A]

/-- `A` 在 `cd` 前停下。 -/
theorem tw_skip_A_cd (X : List Sym) :
    tw_skip_A ([Sym.c, Sym.d] ++ X) = 0 := by
  cases X <;> simp [tw_skip_A]

/-- `A` 在 `bc` 前停下（`b` 不构成 `bab`）。 -/
theorem tw_skip_A_bc (X : List Sym) :
    tw_skip_A ([Sym.b, Sym.c] ++ X) = 0 := by
  cases X <;> simp [tw_skip_A]

/-- `B` 在以 `b` 开头处停下。 -/
theorem tw_skip_B_cons_b (X : List Sym) : tw_skip_B (Sym.b :: X) = 0 := by
  cases X <;> simp [tw_skip_B, tw_skip_pair]

/-- `B` 在以 `d` 开头处停下。 -/
theorem tw_skip_B_cons_d (X : List Sym) : tw_skip_B (Sym.d :: X) = 0 := by
  cases X <;> simp [tw_skip_B, tw_skip_pair]


/-! ## §1 单 `#` 限制 -/

/-- `τ(q)*` 对拼接封闭。 -/
theorem tw_star_append {q : State} {u v : List Sym}
    (hu : tw_star q u) (hv : tw_star q v) : tw_star q (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | cons hu _ ih =>
      rw [List.append_assoc]
      exact tw_star.cons hu ih

/-- `τ(q₀)*` 中不含 `#` 的词恰是块词。 -/
theorem tw_star_q0_blocks {w : List Sym} (hs : tw_star State.q0 w)
    (hc : w.count Sym.hash = 0) : ∃ l, w = blocksWord l := by
  induction hs with
  | nil => exact ⟨[], rfl⟩
  | cons hu hv ih =>
      rename_i u v
      rw [List.count_append] at hc
      have hcu : u.count Sym.hash = 0 := by omega
      have hcv : v.count Sym.hash = 0 := by omega
      obtain ⟨l, hl⟩ := ih hcv
      obtain ⟨x, y, rfl, hxy⟩ := (tw_tau_q0_iff u).mp hu
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · exact ⟨Block.AB :: l, by simp [blocksWord, hl]⟩
      · exact ⟨Block.CD :: l, by simp [blocksWord, hl]⟩
      · exfalso
        have h1 : ([Sym.hash, y]).count Sym.hash ≥ 1 := by
          cases y <;> simp
        omega

/-- 块词加末尾 `#`：`q₀` 跳过全部块、读 `#` 进入 `s`。 -/
theorem tw_accepts_blocks_hash (l : List Block) :
    accepts (blocksWord l ++ [Sym.hash]) ↔
      acceptsFrom State.s (blocksWord l) := by
  have hskip : tw_skip State.q0 (blocksWord l ++ [Sym.hash]) =
      (blocksWord l).length := by
    show tw_skip_q0 (blocksWord l ++ [Sym.hash]) = (blocksWord l).length
    rw [tw_skip_q0_blocks, tw_blocksWord_length]
    simp [tw_skip_q0, tw_skip_pair]
  have h := tw_accepts_cons hskip (P := blocksWord l) (x := Sym.hash)
    (r := []) rfl
  simpa [accepts] using h

/-- §1：恰含一个 `#` 的接受词必为块词加末尾 `#`，
且删去 `#` 后从 `s` 接受该块词。 -/
theorem tw_accepts_one_hash {w : List Sym}
    (hcount : w.count Sym.hash = 1) (ha : accepts w) :
    ∃ l : List Block, w = blocksWord l ++ [Sym.hash] ∧
      acceptsFrom State.s (blocksWord l) := by
  unfold accepts at ha
  obtain ⟨hstar, hmax⟩ := tw_skip_spec State.q0 w
  cases hd : w.drop (tw_skip State.q0 w) with
  | nil =>
      rw [tw_accepts_sentinel rfl hd] at ha
      simp at ha
  | cons x r =>
      cases hδ : tw_delta State.q0 x with
      | none =>
          exact absurd ha (tw_not_accepts_none rfl hd hδ)
      | some q' =>
          have hx : x = Sym.hash ∧ q' = State.s := by
            cases x <;> simp [tw_delta] at hδ ⊢
            exact hδ.symm
          obtain ⟨rfl, rfl⟩ := hx
          have hstep := (tw_accepts_step rfl hd hδ).mp ha
          have hr : r = [] := by
            cases r with
            | nil => rfl
            | cons y r' =>
                exfalso
                have hmem : [Sym.hash, y] ∈ tw_tau State.q0 := by
                  cases y <;> simp [tw_tau]
                have hstarp : tw_star State.q0
                    (w.take (tw_skip State.q0 w) ++ [Sym.hash, y]) :=
                  tw_star_append hstar (by
                    simpa using tw_star.cons hmem tw_star.nil)
                have hsplit := List.take_append_drop (tw_skip State.q0 w) w
                rw [hd] at hsplit
                have hpre : w.take (tw_skip State.q0 w) ++ [Sym.hash, y] <+: w :=
                  ⟨r', by
                    calc (w.take (tw_skip State.q0 w) ++ [Sym.hash, y]) ++ r'
                        = w.take (tw_skip State.q0 w) ++
                            (Sym.hash :: y :: r') := by
                          simp [List.append_assoc]
                      _ = w := hsplit⟩
                have hle := hmax _ hpre hstarp
                have hk : tw_skip State.q0 w ≤ w.length := by
                  have hlen := List.length_drop (l := w)
                    (i := tw_skip State.q0 w)
                  rw [hd] at hlen
                  simp at hlen
                  omega
                simp [List.length_append, List.length_take, hk] at hle
          subst hr
          have hw : w = w.take (tw_skip State.q0 w) ++ [Sym.hash] := by
            have hsplit := List.take_append_drop (tw_skip State.q0 w) w
            rw [hd] at hsplit
            exact hsplit.symm
          have hc0 : (w.take (tw_skip State.q0 w)).count Sym.hash = 0 := by
            rw [hw, List.count_append] at hcount
            have h1 : ([Sym.hash]).count Sym.hash = 1 := rfl
            omega
          obtain ⟨l, hl⟩ := tw_star_q0_blocks hstar hc0
          refine ⟨l, by rw [hw, hl], ?_⟩
          rwa [hl, List.append_nil] at hstep


/-! ## §2 减半轮次：阶段引理 -/

/-- `B` 阶段：`(ab)^t (bab)^r d u` 中逐个删去 `bab` 的首 `b`，
最终跳过 `(ab)^(t+r)` 读 `d` 回到 `s`，词为 `(ab)^(t+r) u`。 -/
theorem tw_B_phase (r t : ℕ) (u : List Block) :
    acceptsFrom State.B
        (tw_rep [Sym.a, Sym.b] t ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
          [Sym.d] ++ blocksWord u) ↔
      acceptsFrom State.s (tw_rep [Sym.a, Sym.b] (t + r) ++ blocksWord u) := by
  induction r generalizing t with
  | zero =>
      simp only [tw_rep, List.append_nil, Nat.add_zero]
      have heq : tw_rep [Sym.a, Sym.b] t ++ [Sym.d] ++ blocksWord u =
          tw_rep [Sym.a, Sym.b] t ++ Sym.d :: blocksWord u := by simp
      rw [heq]
      apply tw_accepts_cons (q := State.B) (q' := State.s)
        (P := tw_rep [Sym.a, Sym.b] t) (x := Sym.d)
        (r := blocksWord u) _ rfl
      show tw_skip_B (tw_rep [Sym.a, Sym.b] t ++ Sym.d :: blocksWord u) =
        (tw_rep [Sym.a, Sym.b] t).length
      rw [tw_skip_B_rep, tw_skip_B_cons_d]
      simp [tw_rep_length, Nat.mul_comm]
  | succ r ih =>
      have heq : tw_rep [Sym.a, Sym.b] t ++
            tw_rep [Sym.b, Sym.a, Sym.b] (r + 1) ++ [Sym.d] ++ blocksWord u =
          tw_rep [Sym.a, Sym.b] t ++
            Sym.b :: ([Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
              [Sym.d] ++ blocksWord u) := by
        simp [tw_rep, List.append_assoc]
      rw [heq]
      have hstep := tw_accepts_cons (q := State.B) (q' := State.B)
        (P := tw_rep [Sym.a, Sym.b] t) (x := Sym.b)
        (r := [Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
          [Sym.d] ++ blocksWord u) (by
          show tw_skip_B (tw_rep [Sym.a, Sym.b] t ++
              Sym.b :: ([Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
                [Sym.d] ++ blocksWord u)) =
            (tw_rep [Sym.a, Sym.b] t).length
          rw [tw_skip_B_rep, tw_skip_B_cons_b]
          simp [tw_rep_length, Nat.mul_comm]) rfl
      rw [hstep]
      have heq2 : tw_rep [Sym.a, Sym.b] t ++
            ([Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
              [Sym.d] ++ blocksWord u) =
          tw_rep [Sym.a, Sym.b] (t + 1) ++ tw_rep [Sym.b, Sym.a, Sym.b] r ++
            [Sym.d] ++ blocksWord u := by
        rw [tw_rep_succ']
        simp [List.append_assoc]
      rw [heq2, ih (t + 1), show t + 1 + r = t + (r + 1) from by omega]

/-- `A` 偶删除阶段：`(bab)^j b (ab)^(2r+1) rest` 中 `A` 逐个删 `a`，
化为 `(bab)^(j+r+1) rest`。 -/
theorem tw_A_del_even (r j : ℕ) (rest : List Sym) :
    acceptsFrom State.A
        (tw_rep [Sym.b, Sym.a, Sym.b] j ++ [Sym.b] ++
          tw_rep [Sym.a, Sym.b] (2 * r + 1) ++ rest) ↔
      acceptsFrom State.A (tw_rep [Sym.b, Sym.a, Sym.b] (j + r + 1) ++ rest) := by
  induction r generalizing j with
  | zero =>
      have heq : tw_rep [Sym.b, Sym.a, Sym.b] j ++ [Sym.b] ++
            tw_rep [Sym.a, Sym.b] (2 * 0 + 1) ++ rest =
          tw_rep [Sym.b, Sym.a, Sym.b] (j + 0 + 1) ++ rest := by
        rw [show j + 0 + 1 = j + 1 from rfl,
          tw_rep_succ' [Sym.b, Sym.a, Sym.b] j]
        simp [tw_rep, List.append_assoc]
      rw [heq]
  | succ r ih =>
      have heq : tw_rep [Sym.b, Sym.a, Sym.b] j ++ [Sym.b] ++
            tw_rep [Sym.a, Sym.b] (2 * (r + 1) + 1) ++ rest =
          tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
            Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r + 1) ++ rest) := by
        rw [show 2 * (r + 1) + 1 = 2 + (2 * r + 1) from by omega,
          ← tw_rep_add [Sym.a, Sym.b] 2 (2 * r + 1),
          tw_rep_succ' [Sym.b, Sym.a, Sym.b] j]
        simp [tw_rep, List.append_assoc]
      rw [heq]
      have hstep := tw_accepts_cons (q := State.A) (q' := State.A)
        (P := tw_rep [Sym.b, Sym.a, Sym.b] (j + 1)) (x := Sym.a)
        (r := [Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r + 1) ++ rest) (by
          show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
              Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r + 1) ++
                rest)) =
            (tw_rep [Sym.b, Sym.a, Sym.b] (j + 1)).length
          rw [tw_skip_A_rep, tw_skip_A_cons_a]
          simp [tw_rep_length, Nat.mul_comm]) rfl
      rw [hstep]
      have heq2 : tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
            ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r + 1) ++ rest) =
          tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++ [Sym.b] ++
            tw_rep [Sym.a, Sym.b] (2 * r + 1) ++ rest := by
        simp [List.append_assoc]
      rw [heq2, ih (j + 1),
        show j + 1 + r + 1 = j + (r + 1) + 1 from by omega]

/-- `A` 奇删除阶段：`(bab)^j b (ab)^(2r) rest` 中 `A` 逐个删 `a`，
化为 `(bab)^(j+r) b rest`。 -/
theorem tw_A_del_odd (r j : ℕ) (rest : List Sym) :
    acceptsFrom State.A
        (tw_rep [Sym.b, Sym.a, Sym.b] j ++ [Sym.b] ++
          tw_rep [Sym.a, Sym.b] (2 * r) ++ rest) ↔
      acceptsFrom State.A
        (tw_rep [Sym.b, Sym.a, Sym.b] (j + r) ++ [Sym.b] ++ rest) := by
  induction r generalizing j with
  | zero => simp [tw_rep]
  | succ r ih =>
      have heq : tw_rep [Sym.b, Sym.a, Sym.b] j ++ [Sym.b] ++
            tw_rep [Sym.a, Sym.b] (2 * (r + 1)) ++ rest =
          tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
            Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r) ++ rest) := by
        rw [show 2 * (r + 1) = 2 + 2 * r from by omega,
          ← tw_rep_add [Sym.a, Sym.b] 2 (2 * r),
          tw_rep_succ' [Sym.b, Sym.a, Sym.b] j]
        simp [tw_rep, List.append_assoc]
      rw [heq]
      have hstep := tw_accepts_cons (q := State.A) (q' := State.A)
        (P := tw_rep [Sym.b, Sym.a, Sym.b] (j + 1)) (x := Sym.a)
        (r := [Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r) ++ rest) (by
          show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
              Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r) ++ rest)) =
            (tw_rep [Sym.b, Sym.a, Sym.b] (j + 1)).length
          rw [tw_skip_A_rep, tw_skip_A_cons_a]
          simp [tw_rep_length, Nat.mul_comm]) rfl
      rw [hstep]
      have heq2 : tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++
            ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * r) ++ rest) =
          tw_rep [Sym.b, Sym.a, Sym.b] (j + 1) ++ [Sym.b] ++
            tw_rep [Sym.a, Sym.b] (2 * r) ++ rest := by
        simp [List.append_assoc]
      rw [heq2, ih (j + 1), show j + 1 + r = j + (r + 1) from by omega]


/-- 偶轮次（有燃料）：`s` 在 `(ab)^(2h) cd u`（`h>0`）接受
当且仅当在 `(ab)^h u` 接受。一轮消耗一个 `cd` 并把活跃段减半。 -/
theorem tw_round_even_fuel {h : ℕ} {u : List Block} (hh : 0 < h) :
    acceptsFrom State.s
        (tw_rep [Sym.a, Sym.b] (2 * h) ++ [Sym.c, Sym.d] ++ blocksWord u) ↔
      acceptsFrom State.s (tw_rep [Sym.a, Sym.b] h ++ blocksWord u) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  have heq : tw_rep [Sym.a, Sym.b] (2 * (h + 1)) ++ [Sym.c, Sym.d] ++
        blocksWord u =
      [] ++ Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * h + 1) ++
        [Sym.c, Sym.d] ++ blocksWord u) := by
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 from by omega]
    simp [tw_rep, List.append_assoc]
  rw [heq, tw_accepts_cons (q := State.s) (q' := State.A) (P := [])
    (x := Sym.a) rfl rfl]
  simp only [List.nil_append, List.append_assoc]
  have hA := tw_A_del_even h 0 ([Sym.c, Sym.d] ++ blocksWord u)
  simp only [show tw_rep [Sym.b, Sym.a, Sym.b] 0 = [] from rfl,
    List.nil_append, zero_add, List.append_assoc] at hA
  rw [hA]
  have heq2 : tw_rep [Sym.b, Sym.a, Sym.b] (h + 1) ++
        ([Sym.c, Sym.d] ++ blocksWord u) =
      tw_rep [Sym.b, Sym.a, Sym.b] (h + 1) ++
        Sym.c :: ([Sym.d] ++ blocksWord u) := by
    simp
  rw [heq2, tw_accepts_cons (q := State.A) (q' := State.B0)
    (P := tw_rep [Sym.b, Sym.a, Sym.b] (h + 1)) (x := Sym.c)
    (r := [Sym.d] ++ blocksWord u) (by
      show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] (h + 1) ++
          Sym.c :: ([Sym.d] ++ blocksWord u)) =
        (tw_rep [Sym.b, Sym.a, Sym.b] (h + 1)).length
      rw [tw_skip_A_rep]
      have h0 : tw_skip_A (Sym.c :: ([Sym.d] ++ blocksWord u)) = 0 := by
        simpa using tw_skip_A_cd (blocksWord u)
      rw [h0]
      simp [tw_rep_length, Nat.mul_comm]) rfl]
  have heq3 : tw_rep [Sym.b, Sym.a, Sym.b] (h + 1) ++
        ([Sym.d] ++ blocksWord u) =
      [] ++ Sym.b :: ([Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] h ++
        [Sym.d] ++ blocksWord u) := by
    simp [tw_rep, List.append_assoc]
  rw [heq3, tw_accepts_cons (q := State.B0) (q' := State.B) (P := [])
    (x := Sym.b) rfl rfl]
  simp only [List.nil_append]
  have heq4 : [Sym.a, Sym.b] ++ tw_rep [Sym.b, Sym.a, Sym.b] h ++
        [Sym.d] ++ blocksWord u =
      tw_rep [Sym.a, Sym.b] 1 ++ tw_rep [Sym.b, Sym.a, Sym.b] h ++
        [Sym.d] ++ blocksWord u := by
    simp [tw_rep]
  rw [heq4, tw_B_phase h 1 u, show 1 + h = h + 1 from by omega]

/-- 偶轮次（无燃料）：`s` 在 `(ab)^(2h)`（`h>0`）拒绝，
`A` 跳过 `(bab)^h` 后 sentinel 拒绝。 -/
theorem tw_round_even_nofuel {h : ℕ} (hh : 0 < h) :
    ¬ acceptsFrom State.s (tw_rep [Sym.a, Sym.b] (2 * h)) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  intro ha
  have heq : tw_rep [Sym.a, Sym.b] (2 * (h + 1)) =
      [] ++ Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * h + 1)) := by
    rw [show 2 * (h + 1) = (2 * h + 1) + 1 from by omega]
    simp [tw_rep]
  rw [heq, tw_accepts_cons (q := State.s) (q' := State.A) (P := [])
    (x := Sym.a) rfl rfl] at ha
  simp only [List.nil_append] at ha
  have hA := tw_A_del_even h 0 []
  simp only [show tw_rep [Sym.b, Sym.a, Sym.b] 0 = [] from rfl,
    List.nil_append, List.append_nil, zero_add] at hA
  rw [hA] at ha
  have hskip : tw_skip State.A (tw_rep [Sym.b, Sym.a, Sym.b] (h + 1)) =
      (tw_rep [Sym.b, Sym.a, Sym.b] (h + 1)).length := by
    show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] (h + 1)) = _
    have h := tw_skip_A_rep (h + 1) []
    simp only [List.append_nil] at h
    rw [h]
    simp [tw_skip_A, tw_rep_length, Nat.mul_comm]
  exact absurd ((tw_accepts_whole hskip).mp ha) (by simp)

/-- 奇轮次（有燃料）：`s` 在 `(ab)^(2h+1) cd u` 拒绝，
`A` 读余下的 `b` 进入 `e`，但词非空。 -/
theorem tw_round_odd_fuel {h : ℕ} {u : List Block} :
    ¬ acceptsFrom State.s
      (tw_rep [Sym.a, Sym.b] (2 * h + 1) ++ [Sym.c, Sym.d] ++ blocksWord u) := by
  intro ha
  have heq : tw_rep [Sym.a, Sym.b] (2 * h + 1) ++ [Sym.c, Sym.d] ++
        blocksWord u =
      [] ++ Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * h) ++
        [Sym.c, Sym.d] ++ blocksWord u) := by
    simp [tw_rep, List.append_assoc]
  rw [heq, tw_accepts_cons (q := State.s) (q' := State.A) (P := [])
    (x := Sym.a) rfl rfl] at ha
  simp only [List.nil_append, List.append_assoc] at ha
  have hA := tw_A_del_odd h 0 ([Sym.c, Sym.d] ++ blocksWord u)
  simp only [show tw_rep [Sym.b, Sym.a, Sym.b] 0 = [] from rfl,
    List.nil_append, zero_add, List.append_assoc] at hA
  rw [hA] at ha
  have heq2 : tw_rep [Sym.b, Sym.a, Sym.b] h ++
        ([Sym.b] ++ ([Sym.c, Sym.d] ++ blocksWord u)) =
      tw_rep [Sym.b, Sym.a, Sym.b] h ++
        Sym.b :: ([Sym.c, Sym.d] ++ blocksWord u) := by
    simp
  rw [heq2, tw_accepts_cons (q := State.A) (q' := State.e)
    (P := tw_rep [Sym.b, Sym.a, Sym.b] h) (x := Sym.b)
    (r := [Sym.c, Sym.d] ++ blocksWord u) (by
      show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] h ++
          Sym.b :: ([Sym.c, Sym.d] ++ blocksWord u)) =
        (tw_rep [Sym.b, Sym.a, Sym.b] h).length
      rw [tw_skip_A_rep]
      have h0 : tw_skip_A (Sym.b :: ([Sym.c, Sym.d] ++ blocksWord u)) = 0 := by
        simpa using tw_skip_A_bc ([Sym.d] ++ blocksWord u)
      rw [h0]
      simp [tw_rep_length, Nat.mul_comm]) rfl] at ha
  have hempty := tw_accepts_e.mp ha
  simp at hempty

/-- 奇轮次（无燃料）：`s` 在 `(ab)^(2h+1)` 接受当且仅当 `h = 0`。 -/
theorem tw_round_odd_nofuel {h : ℕ} :
    acceptsFrom State.s (tw_rep [Sym.a, Sym.b] (2 * h + 1)) ↔ h = 0 := by
  have heq : tw_rep [Sym.a, Sym.b] (2 * h + 1) =
      [] ++ Sym.a :: ([Sym.b] ++ tw_rep [Sym.a, Sym.b] (2 * h)) := by
    simp [tw_rep]
  rw [heq, tw_accepts_cons (q := State.s) (q' := State.A) (P := [])
    (x := Sym.a) rfl rfl]
  simp only [List.nil_append]
  have hA := tw_A_del_odd h 0 []
  simp only [show tw_rep [Sym.b, Sym.a, Sym.b] 0 = [] from rfl,
    List.nil_append, List.append_nil, zero_add] at hA
  rw [hA]
  have heq2 : tw_rep [Sym.b, Sym.a, Sym.b] h ++ [Sym.b] =
      tw_rep [Sym.b, Sym.a, Sym.b] h ++ Sym.b :: [] := by
    simp
  rw [heq2, tw_accepts_cons (q := State.A) (q' := State.e)
    (P := tw_rep [Sym.b, Sym.a, Sym.b] h) (x := Sym.b) (r := []) (by
      show tw_skip_A (tw_rep [Sym.b, Sym.a, Sym.b] h ++ Sym.b :: []) =
        (tw_rep [Sym.b, Sym.a, Sym.b] h).length
      rw [tw_skip_A_rep]
      simp [tw_skip_A, tw_rep_length, Nat.mul_comm]) rfl]
  simp only [List.append_nil]
  rw [tw_accepts_e]
  constructor
  · intro hrep
    have hlen := congrArg List.length hrep
    simp [tw_rep_length] at hlen
    omega
  · intro hh
    rw [hh]
    rfl

/-- `m = 0` 有燃料：`s` 读 `c` 未定义，拒绝。 -/
theorem tw_s_zero_fuel {u : List Block} :
    ¬ acceptsFrom State.s ([Sym.c, Sym.d] ++ blocksWord u) := by
  have heq : [Sym.c, Sym.d] ++ blocksWord u =
      [] ++ Sym.c :: ([Sym.d] ++ blocksWord u) := by
    simp
  rw [heq]
  exact tw_not_accepts_cons (q := State.s) (P := []) (x := Sym.c) rfl rfl

/-- `m = 0` 无燃料：`s` sentinel 拒绝。 -/
theorem tw_s_zero_nofuel : ¬ acceptsFrom State.s [] := by
  intro ha
  have h := (tw_accepts_whole (q := State.s) (P := []) rfl).mp ha
  simp at h


/-! ## 界与极值词 -/

/-- 无燃料时 `s` 在 `(ab)^m` 接受蕴含 `m ≤ 1`。 -/
theorem tw_s_rep_ab_bound {m : ℕ}
    (ha : acceptsFrom State.s (tw_rep [Sym.a, Sym.b] m)) : m ≤ 1 := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
  · cases h with
    | zero =>
        exact absurd (by simpa [tw_rep] using ha) tw_s_zero_nofuel
    | succ h =>
        exact absurd ha (tw_round_even_nofuel (by omega))
  · have hh := tw_round_odd_nofuel.mp ha
    omega

/-- 块列分解：全是 `AB`，或首个 `CD` 前有 `m` 个 `AB`。 -/
theorem tw_block_decomp (l : List Block) :
    (∃ m, l = List.replicate m Block.AB) ∨
      ∃ m u, l = List.replicate m Block.AB ++ Block.CD :: u := by
  induction l with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b l ih =>
      cases b with
      | AB =>
          rcases ih with ⟨m, rfl⟩ | ⟨m, u, rfl⟩
          · exact Or.inl ⟨m + 1, by simp [List.replicate_succ]⟩
          · exact Or.inr ⟨m + 1, u, by simp [List.replicate_succ]⟩
      | CD =>
          exact Or.inr ⟨0, l, by simp⟩

/-- 界的归纳形式：对 `CD` 个数归纳。 -/
theorem tw_bound_aux : ∀ k l, countCD l = k →
    acceptsFrom State.s (blocksWord l) → countAB l ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
      intro l hk ha
      rcases tw_block_decomp l with ⟨m, rfl⟩ | ⟨m, u, rfl⟩
      · rw [tw_blocksWord_replicate_AB] at ha
        rw [(tw_count_replicate_AB m).1]
        have := tw_s_rep_ab_bound ha
        simp
        omega
      · rw [tw_countCD_append] at hk
        simp [countCD, (tw_count_replicate_AB m).2] at hk
  | succ k ih =>
      intro l hk ha
      rcases tw_block_decomp l with ⟨m, rfl⟩ | ⟨m, u, rfl⟩
      · rw [tw_blocksWord_replicate_AB] at ha
        rw [(tw_count_replicate_AB m).1]
        have h1 := tw_s_rep_ab_bound ha
        have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      · have hblocks : blocksWord (List.replicate m Block.AB ++ Block.CD :: u) =
            tw_rep [Sym.a, Sym.b] m ++ [Sym.c, Sym.d] ++ blocksWord u := by
          rw [tw_blocksWord_append, tw_blocksWord_replicate_AB]
          simp [blocksWord, List.append_assoc]
        rw [hblocks] at ha
        have hAB : countAB (List.replicate m Block.AB ++ Block.CD :: u) =
            m + countAB u := by
          rw [tw_countAB_append]
          simp [countAB, (tw_count_replicate_AB m).1]
        have hCD : countCD (List.replicate m Block.AB ++ Block.CD :: u) =
            countCD u + 1 := by
          rw [tw_countCD_append]
          simp [countCD, (tw_count_replicate_AB m).2]
        rw [hCD] at hk
        have hku : countCD u = k := by omega
        obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' m
        · cases h with
          | zero =>
              simp only [tw_rep, List.nil_append] at ha
              exact absurd ha tw_s_zero_fuel
          | succ h =>
              have ha' := (tw_round_even_fuel (h := h + 1) (u := u)
                (by omega)).mp ha
              have hih := ih (List.replicate (h + 1) Block.AB ++ u) (by
                rw [tw_countCD_append]
                simp [(tw_count_replicate_AB (h + 1)).2, hku]) (by
                rw [tw_blocksWord_append, tw_blocksWord_replicate_AB]
                exact ha')
              rw [tw_countAB_append, (tw_count_replicate_AB (h + 1)).1] at hih
              rw [hAB]
              have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              omega
        · exact absurd ha tw_round_odd_fuel

/-- §2 界：`s` 接受块词则 `AB` 个数至多是 `2` 的 `CD` 个数次幂。 -/
theorem tw_bound {l : List Block}
    (ha : acceptsFrom State.s (blocksWord l)) :
    countAB l ≤ 2 ^ countCD l :=
  tw_bound_aux (countCD l) l rfl ha

/-- §2 极值词：`(ab)^(2^k) (cd)^k #` 被接受。 -/
theorem tw_extremal (k : ℕ) :
    accepts (tw_rep [Sym.a, Sym.b] (2 ^ k) ++
      tw_rep [Sym.c, Sym.d] k ++ [Sym.hash]) := by
  induction k with
  | zero =>
      have heq : tw_rep [Sym.a, Sym.b] (2 ^ 0) ++ tw_rep [Sym.c, Sym.d] 0 ++
            [Sym.hash] =
          blocksWord [Block.AB] ++ [Sym.hash] := by
        simp [tw_rep, blocksWord]
      rw [heq, tw_accepts_blocks_hash]
      have h := (tw_round_odd_nofuel (h := 0)).mpr rfl
      simpa [tw_rep, blocksWord] using h
  | succ k ih =>
      have hgoal : accepts (tw_rep [Sym.a, Sym.b] (2 ^ (k + 1)) ++
            tw_rep [Sym.c, Sym.d] (k + 1) ++ [Sym.hash]) ↔
          acceptsFrom State.s
            (tw_rep [Sym.a, Sym.b] (2 ^ k) ++
              blocksWord (List.replicate k Block.CD)) := by
        have e1 : tw_rep [Sym.a, Sym.b] (2 ^ (k + 1)) ++
              tw_rep [Sym.c, Sym.d] (k + 1) ++ [Sym.hash] =
            blocksWord (List.replicate (2 ^ (k + 1)) Block.AB ++
              List.replicate (k + 1) Block.CD) ++ [Sym.hash] := by
          rw [tw_blocksWord_append, tw_blocksWord_replicate_AB,
            tw_blocksWord_replicate_CD]
        rw [e1, tw_accepts_blocks_hash, tw_blocksWord_append,
          tw_blocksWord_replicate_AB, tw_blocksWord_replicate_CD]
        have e2 : tw_rep [Sym.a, Sym.b] (2 ^ (k + 1)) ++
              tw_rep [Sym.c, Sym.d] (k + 1) =
            tw_rep [Sym.a, Sym.b] (2 * 2 ^ k) ++ [Sym.c, Sym.d] ++
              blocksWord (List.replicate k Block.CD) := by
          rw [pow_succ', tw_blocksWord_replicate_CD]
          simp [tw_rep, List.append_assoc]
        rw [e2]
        exact tw_round_even_fuel (h := 2 ^ k)
          (u := List.replicate k Block.CD) (pow_pos (by norm_num) k)
      apply hgoal.mpr
      have e3 : tw_rep [Sym.a, Sym.b] (2 ^ k) ++ tw_rep [Sym.c, Sym.d] k ++
            [Sym.hash] =
          blocksWord (List.replicate (2 ^ k) Block.AB ++
            List.replicate k Block.CD) ++ [Sym.hash] := by
        rw [tw_blocksWord_append, tw_blocksWord_replicate_AB,
          tw_blocksWord_replicate_CD]
      rw [e3, tw_accepts_blocks_hash, tw_blocksWord_append,
        tw_blocksWord_replicate_AB] at ih
      exact ih

end Tw
