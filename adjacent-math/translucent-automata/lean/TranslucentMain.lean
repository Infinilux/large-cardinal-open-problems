import TranslucentBound
import TranslucentTable
import TranslucentDSU
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# 主组装：分块掩码 + 并查集实现模拟器，总字操作 `O(n)`（原文 §2–§4）

原文 `LinearWordRAMMembership.md` 主结论：固定 nrDFAwtl 与字母表，
成员问题可用 `O(n)` 次字操作（`O(log n)` 位整数）、`O(n)` 字内存判定，
故在原文 log-cost RAM 模型下 `O(n log n)`。

组装方式（按原文路线）：块长 `B = ta_B n`，块数 `N = ta_N n B`；
每字母一块一个掩码 `ta_mask`、一个并查集（节点 `Fin (N+1)`，末节点哨兵）；
后继查询先查表 `ta_table`（起始块），无则并查集 `dsu_find` 找下一非空块再查表；
删除更新掩码，块变空时 `dsu_union_empty`。有界模拟器（`TranslucentBound`）
步数 `≤ n(|Q|+1)+|Q|+1`，每步对每个可见字母各查一次后继。
成本为抽象字操作计数：查表/掩码更新/状态更新记常数，find/union 用
`TranslucentDSU` 的势函数摊还界望远镜求和。
-/

namespace Ta

variable {A Q : Type*} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
variable (M : Ta_Machine A Q) {n : ℕ} (w : Fin n → A)

/-- 块长与块数缩写。 -/
abbrev ta_blk (n : ℕ) : ℕ := ta_B n
abbrev ta_nblk (n : ℕ) : ℕ := ta_N n (ta_B n)

/-- 位置 `p`（自然数）处是否有剩余字母 `a`（越界为假）。 -/
def ta_at (s : Finset (Fin n)) (a : A) (p : ℕ) : Bool :=
  if hp : p < n then decide (⟨p, hp⟩ ∈ s ∧ w ⟨p, hp⟩ = a) else false

theorem ta_at_true {s : Finset (Fin n)} {a : A} {p : ℕ} :
    ta_at w s a p = true ↔ ∃ hp : p < n, ⟨p, hp⟩ ∈ s ∧ w ⟨p, hp⟩ = a := by
  unfold ta_at
  split_ifs with hp
  · simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hp, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hp', -⟩
    exact hp hp'

/-- 字母 `a` 在块 `k` 的掩码（原文 §2）。 -/
def ta_bmask (s : Finset (Fin n)) (a : A) (k : ℕ) : ℕ :=
  ta_mask (fun j => ta_at w s a (k * ta_B n + j)) (ta_B n)

/-- 掩码为零 ⟺ 块内无剩余 `a`。 -/
theorem ta_bmask_eq_zero_iff {s : Finset (Fin n)} {a : A} {k : ℕ} :
    ta_bmask w s a k = 0 ↔ ∀ j < ta_B n, ta_at w s a (k * ta_B n + j) = false := by
  constructor
  · intro hmask j hj
    have hbit := ta_testBit_mask (fun j => ta_at w s a (k * ta_B n + j)) hj
    rw [ta_bmask] at hmask
    rw [hmask] at hbit
    simpa using hbit.symm
  · intro hall
    unfold ta_bmask
    -- 逐位为假的掩码为零：对 B 归纳
    have hgen : ∀ B, (∀ j < B, ta_at w s a (k * ta_B n + j) = false) →
        ta_mask (fun j => ta_at w s a (k * ta_B n + j)) B = 0 := by
      intro B
      induction B with
      | zero => intro _; rfl
      | succ B ih =>
        intro h
        rw [ta_mask, ih (fun j hj => h j (by omega)), h B (by omega)]
        simp
    exact hgen _ hall

/-- 字母 `a` 的空块集（并查集的 `E`）：块号 `< N` 且掩码为零的节点。 -/
def ta_emptyBlocks (s : Finset (Fin n)) (a : A) : Finset (Fin (ta_nblk n + 1)) :=
  Finset.univ.filter fun k => k.val < ta_nblk n ∧ ta_bmask w s a k.val = 0

theorem ta_mem_emptyBlocks {s : Finset (Fin n)} {a : A} {k : Fin (ta_nblk n + 1)} :
    k ∈ ta_emptyBlocks w s a ↔ k.val < ta_nblk n ∧ ta_bmask w s a k.val = 0 := by
  simp [ta_emptyBlocks]

/-- 单字母后继的刻画（与 `ta_query` 刻画平行）。 -/
theorem ta_succ_eq_some_iff {s : Finset (Fin n)} {h : ℕ} {a : A} {x : Fin n} :
    ta_succ w s h a = some x ↔
      x ∈ s ∧ h ≤ x.val ∧ w x = a ∧
        ∀ y ∈ s, h ≤ y.val → w y = a → x ≤ y := by
  unfold ta_succ
  split_ifs with hc
  · constructor
    · intro hx
      have hm := Finset.min'_mem _ hc
      rw [Finset.mem_filter] at hm
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨hm.1, hm.2.1, hm.2.2, fun y hy hyh hya =>
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hyh, hya⟩)⟩
    · rintro ⟨hx, hxh, hxa, hmin⟩
      have hmem : x ∈ s.filter (fun x => h ≤ x.val ∧ w x = a) :=
        Finset.mem_filter.mpr ⟨hx, hxh, hxa⟩
      have h1 := Finset.min'_le _ x hmem
      have hm := Finset.min'_mem _ hc
      rw [Finset.mem_filter] at hm
      have h2 := hmin _ hm.1 hm.2.1 hm.2.2
      exact congrArg some (le_antisymm h1 h2)
  · constructor
    · intro hx; cases hx
    · rintro ⟨hx, hxh, hxa, -⟩
      exact absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxh, hxa⟩⟩ hc

theorem ta_succ_eq_none_iff {s : Finset (Fin n)} {h : ℕ} {a : A} :
    ta_succ w s h a = none ↔ ∀ y ∈ s, h ≤ y.val → w y ≠ a := by
  unfold ta_succ
  split_ifs with hc
  · constructor
    · intro hx; cases hx
    · intro hall
      obtain ⟨y, hy⟩ := hc
      rw [Finset.mem_filter] at hy
      exact hall y hy.1 hy.2.1 hy.2.2
  · constructor
    · intro _ y hy hyh hya
      exact hc ⟨y, Finset.mem_filter.mpr ⟨hy, hyh, hya⟩⟩
    · intro _; rfl


/-! ## 后继查询实现：查表 + 并查集（原文 §2–§3） -/

/-- 后继查询实现：先查起始块掩码表，无则并查集找下一非空块再查表。
返回（新并查集，成本，结果位置）。 -/
def ta_queryDSU (d : Dsu (ta_nblk n + 1)) (s : Finset (Fin n)) (a : A) (h : ℕ) :
    Dsu (ta_nblk n + 1) × ℕ × Option (Fin n) :=
  if hh : h < n then
    let k := h / ta_B n
    let r := h % ta_B n
    match ta_table (ta_B n) (ta_bmask w s a k) r with
    | some j =>
      (d, 1, if hp : k * ta_B n + j < n then some ⟨k * ta_B n + j, hp⟩ else none)
    | none =>
      have hk : k < ta_nblk n := ta_div_lt_N (ta_B_pos n) hh
      let res := dsu_find d ⟨k + 1, by omega⟩
      if hk' : res.2.2 < ta_nblk n then
        match ta_table (ta_B n) (ta_bmask w s a res.2.2) 0 with
        | some j =>
          (res.1, res.2.1 + 2,
            if hp : res.2.2 * ta_B n + j < n then some ⟨res.2.2 * ta_B n + j, hp⟩
            else none)
        | none => (res.1, res.2.1 + 2, none)
      else (res.1, res.2.1 + 2, none)
  else (d, 1, none)

/-- 掩码位为真 ⟹ 该位置剩余且字母为 `a`。 -/
theorem ta_bit_true {s : Finset (Fin n)} {a : A} {k j : ℕ} (hj : j < ta_B n)
    (hbit : Nat.testBit (ta_bmask w s a k) j = true) :
    ∃ hp : k * ta_B n + j < n, ⟨k * ta_B n + j, hp⟩ ∈ s ∧
      w ⟨k * ta_B n + j, hp⟩ = a := by
  have h := ta_testBit_mask (fun j => ta_at w s a (k * ta_B n + j)) hj
  rw [ta_bmask] at hbit
  rw [hbit] at h
  exact (ta_at_true w).mp h.symm

/-- 剩余字母 `a` 的位置使对应掩码位为真。 -/
theorem ta_bit_of_mem {s : Finset (Fin n)} {a : A} {y : Fin n}
    (hy : y ∈ s) (hya : w y = a) :
    Nat.testBit (ta_bmask w s a (y.val / ta_B n)) (y.val % ta_B n) = true := by
  have hB := ta_B_pos n
  have hdecomp : y.val = (y.val / ta_B n) * ta_B n + y.val % ta_B n :=
    (ta_pos_decomp hB).1
  have h := ta_testBit_mask (fun j => ta_at w s a ((y.val / ta_B n) * ta_B n + j))
    (show y.val % ta_B n < ta_B n from Nat.mod_lt _ (by omega))
  unfold ta_bmask
  rw [h, ta_at_true]
  exact ⟨by omega, by
    have hfin : (⟨(y.val / ta_B n) * ta_B n + y.val % ta_B n, by omega⟩ : Fin n) = y := Fin.ext (by show (y.val / ta_B n) * ta_B n + y.val % ta_B n = y.val; omega)
    rw [hfin]; exact hy, by
    have hfin : (⟨(y.val / ta_B n) * ta_B n + y.val % ta_B n, by omega⟩ : Fin n) = y := Fin.ext (by show (y.val / ta_B n) * ta_B n + y.val % ta_B n = y.val; omega)
    rw [hfin]; exact hya⟩

/-- 查询实现正确性 + 成本/势界。 -/
theorem ta_queryDSU_spec {d : Dsu (ta_nblk n + 1)} {s : Finset (Fin n)}
    {a : A} {h : ℕ} (hh : h ≤ n) (hinv : dsu_inv d (ta_emptyBlocks w s a)) :
    (ta_queryDSU w d s a h).2.2 = ta_succ w s h a ∧
    dsu_inv (ta_queryDSU w d s a h).1 (ta_emptyBlocks w s a) ∧
    (ta_queryDSU w d s a h).2.1 + dsu_pot (ta_queryDSU w d s a h).1 ≤
      dsu_pot d + 4 := by
  by_cases hhn : h < n
  · set k := h / ta_B n with hkdef
    set r := h % ta_B n with hrdef
    have hB := ta_B_pos n
    have hrB : r < ta_B n := Nat.mod_lt _ (by omega)
    have hdecomp : h = k * ta_B n + r := (ta_pos_decomp hB).1
    have hkN : k < ta_nblk n := ta_div_lt_N hB hhn
    cases htab : ta_table (ta_B n) (ta_bmask w s a k) r with
    | some j =>
      have hq : ta_queryDSU w d s a h =
          (d, 1, if hp : k * ta_B n + j < n then some ⟨k * ta_B n + j, hp⟩
            else none) := by
        simp [ta_queryDSU, hhn, ← hkdef, ← hrdef, htab]
      rw [ta_table_eq_some_iff] at htab
      obtain ⟨hrj, hjB, hbit, hmin⟩ := htab
      obtain ⟨hp, hmem, hlet⟩ := ta_bit_true w hjB hbit
      rw [hq]
      simp only [dif_pos hp]
      refine ⟨?_, hinv, by omega⟩
      symm
      rw [ta_succ_eq_some_iff]
      refine ⟨hmem, by calc h = k * ta_B n + r := hdecomp
          _ ≤ k * ta_B n + j := by omega, hlet, ?_⟩
      intro y hy hyh hya
      -- y 若在 pos 之前，则落在块 k 的 [r, j) 偏移内，位为真与查表最小矛盾
      by_contra hlt
      push_neg at hlt
      have hylt : y.val < k * ta_B n + j := hlt
      set i := y.val - k * ta_B n with hidef
      have hi1 : r ≤ i := by omega
      have hi2 : i < j := by omega
      have hbiti : Nat.testBit (ta_bmask w s a k) i = true := by
        have h := ta_testBit_mask (fun j => ta_at w s a (k * ta_B n + j))
          (show i < ta_B n by omega)
        unfold ta_bmask
        rw [h, ta_at_true]
        exact ⟨by omega, by
          have hfin : (⟨k * ta_B n + i, by omega⟩ : Fin n) = y := Fin.ext (by show k * ta_B n + i = y.val; omega)
          rw [hfin]; exact hy, by
          have hfin : (⟨k * ta_B n + i, by omega⟩ : Fin n) = y := Fin.ext (by show k * ta_B n + i = y.val; omega)
          rw [hfin]; exact hya⟩
      rw [hmin i hi1 hi2] at hbiti
      cases hbiti
    | none =>
      have htab_eq := htab
      rw [ta_table_eq_none_iff] at htab
      -- 并查集找下一非空块
      obtain ⟨d1, c1, k', hres⟩ :
          ∃ d1 c1 k', dsu_find d ⟨k + 1, by omega⟩ = (d1, c1, k') := ⟨_, _, _, rfl⟩
      have hfind := dsu_find_spec hinv (⟨k + 1, by omega⟩ : Fin (ta_nblk n + 1))
      rw [hres] at hfind
      dsimp only at hfind
      obtain ⟨hinv1, hk1le, hk'lt, hk'notE, hk'E, hcost⟩ := hfind
      have hk1le' : k + 1 ≤ k' := hk1le
      have hk'lt' : k' < ta_nblk n + 1 := hk'lt
      have hcost' : c1 + dsu_pot d1 ≤ dsu_pot d + 2 := hcost
      -- 关键：剩余 a 位置 y ≥ h 的块号 > k，且块号 < k' 时与空块矛盾
      have hblock : ∀ y : Fin n, y ∈ s → h ≤ y.val → w y = a →
          k' ≤ y.val / ta_B n := by
        intro y hy hyh hya
        by_contra hlt
        push_neg at hlt
        set ky := y.val / ta_B n with hky
        have hkyN : ky < ta_nblk n := ta_div_lt_N hB y.isLt
        have hkky : k ≤ ky := Nat.div_le_div_right hyh
        have hkyne : ky ≠ k := by
          intro he
          have hbit := ta_bit_of_mem w hy hya
          rw [← hky, he] at hbit
          have hge : r ≤ y.val % ta_B n := by
            have h1 : y.val = ky * ta_B n + y.val % ta_B n := (ta_pos_decomp hB).1
            rw [he] at h1
            omega
          rw [htab _ hge (Nat.mod_lt _ (by omega))] at hbit
          cases hbit
        have hmemE : (⟨ky, by omega⟩ : Fin (ta_nblk n + 1)) ∈ ta_emptyBlocks w s a :=
          hk'E _ (by simp; omega) (by simp; omega)
        rw [ta_mem_emptyBlocks] at hmemE
        have hbit := ta_bit_of_mem w hy hya
        have hzero : ∀ j < ta_B n, ta_at w s a (ky * ta_B n + j) = false :=
          (ta_bmask_eq_zero_iff w).mp hmemE.2
        have h := ta_testBit_mask (fun j => ta_at w s a (ky * ta_B n + j))
          (show y.val % ta_B n < ta_B n from Nat.mod_lt _ (by omega))
        rw [hzero _ (Nat.mod_lt _ (by omega))] at h
        unfold ta_bmask at hbit
        rw [h] at hbit
        cases hbit
      by_cases hk'N : k' < ta_nblk n
      · -- k' 非空块：查表偏移 0 必有结果
        have hmaskne : ta_bmask w s a k' ≠ 0 := by
          intro hzero
          exact hk'notE (by omega) ((ta_mem_emptyBlocks w).mpr ⟨hk'N, hzero⟩)
        cases htab2 : ta_table (ta_B n) (ta_bmask w s a k') 0 with
        | none =>
          exfalso
          rw [ta_table_eq_none_iff] at htab2
          exact hmaskne ((ta_bmask_eq_zero_iff w).mpr (fun j hj => by
            have h := ta_testBit_mask (fun j => ta_at w s a (k' * ta_B n + j)) hj
            have hfalse : Nat.testBit
                (ta_mask (fun j => ta_at w s a (k' * ta_B n + j)) (ta_B n)) j =
                false := htab2 j (Nat.zero_le j) hj
            rw [hfalse] at h
            exact h.symm))
        | some j =>
          have htab2_eq := htab2
          rw [ta_table_eq_some_iff] at htab2
          obtain ⟨-, hjB, hbit, hmin⟩ := htab2
          obtain ⟨hp, hmem, hlet⟩ := ta_bit_true w hjB hbit
          have hq : ta_queryDSU w d s a h =
              (d1, c1 + 2, if hp : k' * ta_B n + j < n then
                some ⟨k' * ta_B n + j, hp⟩ else none) := by
            simp [ta_queryDSU, hhn, ← hkdef, ← hrdef, htab_eq, hres, hk'N, htab2_eq]
          rw [hq]
          simp only [dif_pos hp]
          refine ⟨?_, hinv1, by show c1 + 2 + dsu_pot d1 ≤ dsu_pot d + 4; have h := hcost'; omega⟩
          symm
          rw [ta_succ_eq_some_iff]
          refine ⟨hmem, by
            show h ≤ k' * ta_B n + j
            have hmul : (k + 1) * ta_B n ≤ k' * ta_B n :=
              Nat.mul_le_mul_right _ hk1le'
            have hexp : (k + 1) * ta_B n = k * ta_B n + ta_B n := by ring
            omega, hlet, ?_⟩
          intro y hy hyh hya
          have hky := hblock y hy hyh hya
          by_contra hlt
          push_neg at hlt
          have hylt : y.val < k' * ta_B n + j := hlt
          have hky_eq : y.val / ta_B n = k' := by
            apply le_antisymm _ hky
            have h1 : (k' + 1) * ta_B n = k' * ta_B n + ta_B n := by ring
            have h2 : y.val < (k' + 1) * ta_B n := by
              calc y.val < k' * ta_B n + j := hylt
                _ ≤ k' * ta_B n + ta_B n := by omega
                _ = (k' + 1) * ta_B n := by ring
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < ta_B n)).mpr h2)
          have hk'le_y : k' * ta_B n ≤ y.val := by
            rw [← hky_eq]; exact Nat.div_mul_le_self _ _
          set i := y.val - k' * ta_B n with hidef
          have hi2 : i < j := by omega
          have hbiti : Nat.testBit (ta_bmask w s a k') i = true := by
            have h := ta_testBit_mask (fun j => ta_at w s a (k' * ta_B n + j))
              (show i < ta_B n by omega)
            unfold ta_bmask
            rw [h, ta_at_true]
            exact ⟨by omega, by
              have hfin : (⟨k' * ta_B n + i, by omega⟩ : Fin n) = y := Fin.ext (by show k' * ta_B n + i = y.val; omega)
              rw [hfin]; exact hy, by
              have hfin : (⟨k' * ta_B n + i, by omega⟩ : Fin n) = y := Fin.ext (by show k' * ta_B n + i = y.val; omega)
              rw [hfin]; exact hya⟩
          rw [hmin i (Nat.zero_le i) hi2] at hbiti
          cases hbiti
      · -- k' = N 哨兵：无后继
        have hk'eq : k' = ta_nblk n := by omega
        have hq : ta_queryDSU w d s a h = (d1, c1 + 2, none) := by
          simp [ta_queryDSU, hhn, ← hkdef, ← hrdef, htab_eq, hres, hk'N]
        rw [hq]
        dsimp only
        refine ⟨?_, hinv1, by show c1 + 2 + dsu_pot d1 ≤ dsu_pot d + 4; have h := hcost'; omega⟩
        symm
        rw [ta_succ_eq_none_iff]
        intro y hy hyh hya
        have hky := hblock y hy hyh hya
        have hkyN : y.val / ta_B n < ta_nblk n := ta_div_lt_N hB y.isLt
        omega
  · have hq : ta_queryDSU w d s a h = (d, 1, none) := by
      simp [ta_queryDSU, hhn]
    rw [hq]
    dsimp only
    refine ⟨?_, hinv, by omega⟩
    symm
    rw [ta_succ_eq_none_iff]
    intro y _ hyh _
    have := y.isLt
    omega


/-! ## 删除更新：掩码减位、块变空时 union（原文 §2–§3） -/

/-- 掩码只依赖 `P` 在 `[0, B)` 上的值。 -/
theorem ta_mask_congr {P P' : ℕ → Bool} {B : ℕ}
    (h : ∀ j < B, P j = P' j) : ta_mask P B = ta_mask P' B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [ta_mask, ta_mask, ih (fun j hj => h j (by omega)), h B (by omega)]

/-- 删除位置 `x` 不影响其他字母、其他块的掩码。 -/
theorem ta_bmask_erase_of_ne {s : Finset (Fin n)} {x : Fin n} {a : A} {k : ℕ}
    (h : a ≠ w x ∨ k ≠ x.val / ta_B n) :
    ta_bmask w (s.erase x) a k = ta_bmask w s a k := by
  unfold ta_bmask
  apply ta_mask_congr
  intro j hj
  unfold ta_at
  by_cases hp : k * ta_B n + j < n
  · rw [dif_pos hp, dif_pos hp]
    by_cases hpx : (⟨k * ta_B n + j, hp⟩ : Fin n) = x
    · have hval : k * ta_B n + j = x.val := by rw [← hpx]
      cases h with
      | inl ha =>
        have h1 : w ⟨k * ta_B n + j, hp⟩ ≠ a := by
          rw [hpx]; exact fun hh => ha hh.symm
        simp [h1]
      | inr hk =>
        exfalso
        apply hk
        have hB := ta_B_pos n
        have h2 : x.val / ta_B n = k := by
          rw [← hval]
          apply Nat.div_eq_of_lt_le
          · omega
          · have hexp : (k + 1) * ta_B n = k * ta_B n + ta_B n := by ring
            omega
        exact h2.symm
    · simp [Finset.mem_erase, hpx]
  · rw [dif_neg hp, dif_neg hp]


/-- 删除前 `x` 所在块对字母 `w x` 非空。 -/
theorem ta_bmask_ne_zero_of_mem {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    ta_bmask w s (w x) (x.val / ta_B n) ≠ 0 := by
  intro hzero
  have hbit := ta_bit_of_mem w hx rfl
  have hall := (ta_bmask_eq_zero_iff w).mp hzero
  have hfalse := hall (x.val % ta_B n)
    (Nat.mod_lt _ (by have := ta_B_pos n; omega))
  have h := ta_testBit_mask
    (fun j => ta_at w s (w x) ((x.val / ta_B n) * ta_B n + j))
    (show x.val % ta_B n < ta_B n from
      Nat.mod_lt _ (by have := ta_B_pos n; omega))
  rw [hfalse] at h
  unfold ta_bmask at hbit
  rw [h] at hbit
  cases hbit

/-- 删除后空块集的变化：只有 `x` 的块可能新变空。 -/
theorem ta_emptyBlocks_erase {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) (a : A) :
    ta_emptyBlocks w (s.erase x) a =
      if a = w x ∧ ta_bmask w (s.erase x) a (x.val / ta_B n) = 0 then
        insert ⟨x.val / ta_B n, by
          have hlt := ta_div_lt_N (ta_B_pos n) x.isLt; unfold ta_nblk; omega⟩
          (ta_emptyBlocks w s a)
      else ta_emptyBlocks w s a := by
  by_cases hcase : a = w x ∧ ta_bmask w (s.erase x) a (x.val / ta_B n) = 0
  · rw [if_pos hcase]
    ext t
    rw [ta_mem_emptyBlocks, Finset.mem_insert, ta_mem_emptyBlocks]
    by_cases ht : t.val = x.val / ta_B n
    · have htN : t.val < ta_nblk n := by
        rw [ht]; exact ta_div_lt_N (ta_B_pos n) x.isLt
      constructor
      · intro _
        left
        exact Fin.ext ht
      · intro _
        exact ⟨htN, by rw [ht]; exact hcase.2⟩
    · have hmask : ta_bmask w (s.erase x) a t.val = ta_bmask w s a t.val :=
        ta_bmask_erase_of_ne w (Or.inr ht)
      constructor
      · rintro ⟨htN, hm⟩
        right
        exact ⟨htN, by rw [← hmask]; exact hm⟩
      · rintro (rfl | ⟨htN, hm⟩)
        · exact absurd rfl ht
        · exact ⟨htN, by rw [hmask]; exact hm⟩
  · rw [if_neg hcase]
    ext t
    rw [ta_mem_emptyBlocks, ta_mem_emptyBlocks]
    by_cases ht : t.val = x.val / ta_B n ∧ a = w x
    · have hm1 : ta_bmask w (s.erase x) a t.val ≠ 0 := by
        rw [ht.1]
        exact fun hz => hcase ⟨ht.2, hz⟩
      have hm2 : ta_bmask w s a t.val ≠ 0 := by
        rw [ht.1, ht.2]
        exact ta_bmask_ne_zero_of_mem w hx
      simp [hm1, hm2]
    · have hmask : ta_bmask w (s.erase x) a t.val = ta_bmask w s a t.val := by
        apply ta_bmask_erase_of_ne
        by_cases ha : a = w x
        · right
          intro hk
          exact ht ⟨hk, ha⟩
        · left; exact ha
      rw [hmask]

/-- 删除更新：块变空则 union，否则不动。返回（新并查集族，成本）。 -/
def ta_deleteDSU (dsus : A → Dsu (ta_nblk n + 1)) (s : Finset (Fin n)) (x : Fin n) :
    (A → Dsu (ta_nblk n + 1)) × ℕ :=
  if ta_bmask w (s.erase x) (w x) (x.val / ta_B n) = 0 then
    let res := dsu_union_empty (dsus (w x))
      ⟨x.val / ta_B n, by
        have hlt := ta_div_lt_N (ta_B_pos n) x.isLt; unfold ta_nblk; omega⟩
      (by have hlt := ta_div_lt_N (ta_B_pos n) x.isLt
          show x.val / ta_B n + 1 < ta_nblk n + 1
          unfold ta_nblk; omega)
    (Function.update dsus (w x) res.1, res.2 + 1)
  else (dsus, 1)

/-- 势和在单点更新下的变化。 -/
theorem ta_pot_sum_update (dsus : A → Dsu (ta_nblk n + 1)) (a : A)
    (d' : Dsu (ta_nblk n + 1)) :
    (∑ a', dsu_pot (Function.update dsus a d' a')) + dsu_pot (dsus a) =
      (∑ a', dsu_pot (dsus a')) + dsu_pot d' := by
  have h : (fun a' => dsu_pot (Function.update dsus a d' a')) =
      Function.update (fun a' => dsu_pot (dsus a')) a (dsu_pot d') := by
    funext a'
    by_cases ha' : a' = a
    · subst ha'; simp [Function.update_self]
    · simp [Function.update_of_ne ha']
  have h1 := Finset.add_sum_erase Finset.univ
    (fun a' => dsu_pot (Function.update dsus a d' a')) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun a' => dsu_pot (dsus a')) (Finset.mem_univ a)
  have h3 : (∑ a' ∈ Finset.univ.erase a,
        dsu_pot (Function.update dsus a d' a')) =
      ∑ a' ∈ Finset.univ.erase a, dsu_pot (dsus a') := by
    apply Finset.sum_congr rfl
    intro a' ha'
    rw [Finset.mem_erase] at ha'
    rw [Function.update_of_ne ha'.1]
  simp only [Function.update_self] at h1
  omega

/-- 删除更新规格：不变量保持（对新剩余集），成本 + 新势和 ≤ 旧势和 + 9。 -/
theorem ta_deleteDSU_spec {dsus : A → Dsu (ta_nblk n + 1)}
    {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s)
    (hinv : ∀ a, dsu_inv (dsus a) (ta_emptyBlocks w s a)) :
    (∀ a, dsu_inv ((ta_deleteDSU w dsus s x).1 a)
      (ta_emptyBlocks w (s.erase x) a)) ∧
    (ta_deleteDSU w dsus s x).2 +
        (∑ a, dsu_pot ((ta_deleteDSU w dsus s x).1 a)) ≤
      (∑ a, dsu_pot (dsus a)) + 9 := by
  by_cases hmask : ta_bmask w (s.erase x) (w x) (x.val / ta_B n) = 0
  · obtain ⟨d1, c1, hres⟩ :
        ∃ d1 c1, dsu_union_empty (dsus (w x))
          ⟨x.val / ta_B n, by
            have hlt := ta_div_lt_N (ta_B_pos n) x.isLt; unfold ta_nblk; omega⟩
          (by have hlt := ta_div_lt_N (ta_B_pos n) x.isLt
              show x.val / ta_B n + 1 < ta_nblk n + 1
              unfold ta_nblk; omega) = (d1, c1) :=
      ⟨_, _, rfl⟩
    have hdel : ta_deleteDSU w dsus s x =
        (Function.update dsus (w x) d1, c1 + 1) := by
      simp [ta_deleteDSU, hmask, hres]
    have hknotE : (⟨x.val / ta_B n, by
          have hlt := ta_div_lt_N (ta_B_pos n) x.isLt; unfold ta_nblk; omega⟩ :
        Fin (ta_nblk n + 1)) ∉ ta_emptyBlocks w s (w x) := by
      rw [ta_mem_emptyBlocks]
      simp only [not_and]
      intro _
      exact ta_bmask_ne_zero_of_mem w hx
    have hunion := dsu_union_empty_spec (hinv (w x)) hknotE
      (by have hlt := ta_div_lt_N (ta_B_pos n) x.isLt; unfold ta_nblk; omega :
        x.val / ta_B n + 1 < ta_nblk n + 1)
    rw [hres] at hunion
    dsimp only at hunion
    obtain ⟨hinv1, hcost1⟩ := hunion
    rw [hdel]
    dsimp only
    constructor
    · intro a
      by_cases ha : a = w x
      · subst ha
        rw [Function.update_self, ta_emptyBlocks_erase w hx (w x),
          if_pos ⟨rfl, hmask⟩]
        exact hinv1
      · rw [Function.update_of_ne ha, ta_emptyBlocks_erase w hx a,
          if_neg (fun h => ha h.1)]
        exact hinv a
    · have hsum := ta_pot_sum_update dsus (w x) d1
      omega
  · have hdel : ta_deleteDSU w dsus s x = (dsus, 1) := by
      simp [ta_deleteDSU, hmask]
    rw [hdel]
    refine ⟨fun a => ?_, by simp; omega⟩
    rw [ta_emptyBlocks_erase w hx a]
    by_cases ha : a = w x
    · rw [if_neg (fun h => hmask (by rw [← ha]; exact h.2))]
      exact hinv a
    · rw [if_neg (fun h => ha h.1)]
      exact hinv a


/-! ## 每步对每个可见字母各查一次后继，取最小（原文 §1） -/

/-- 依次对列表中字母查后继，更新各自并查集。 -/
def ta_queryAll (dsus : A → Dsu (ta_nblk n + 1)) (s : Finset (Fin n)) (h : ℕ) :
    List A → (A → Dsu (ta_nblk n + 1)) × ℕ × List (Option (Fin n))
  | [] => (dsus, 0, [])
  | a :: l =>
    let res := ta_queryDSU w (dsus a) s a h
    let rest := ta_queryAll (Function.update dsus a res.1) s h l
    (rest.1, res.2.1 + rest.2.1, res.2.2 :: rest.2.2)

/-- 批量查询规格：结果逐字母等于 `ta_succ`，不变量保持，
成本 + 新势和 ≤ 旧势和 + 4·列表长。 -/
theorem ta_queryAll_spec {s : Finset (Fin n)} {h : ℕ} (hh : h ≤ n) :
    ∀ (l : List A) (dsus : A → Dsu (ta_nblk n + 1)),
      (∀ a, dsu_inv (dsus a) (ta_emptyBlocks w s a)) →
      (∀ a, dsu_inv ((ta_queryAll w dsus s h l).1 a) (ta_emptyBlocks w s a)) ∧
      (ta_queryAll w dsus s h l).2.2 = l.map (fun a => ta_succ w s h a) ∧
      (ta_queryAll w dsus s h l).2.1 +
          (∑ a, dsu_pot ((ta_queryAll w dsus s h l).1 a)) ≤
        (∑ a, dsu_pot (dsus a)) + 4 * l.length := by
  intro l
  induction l with
  | nil =>
    intro dsus hinv
    exact ⟨hinv, rfl, by simp [ta_queryAll]⟩
  | cons a l ih =>
    intro dsus hinv
    obtain ⟨d1, c1, r1, hres⟩ :
        ∃ d1 c1 r1, ta_queryDSU w (dsus a) s a h = (d1, c1, r1) := ⟨_, _, _, rfl⟩
    have hq := ta_queryDSU_spec w hh (hinv a)
    rw [hres] at hq
    dsimp only at hq
    obtain ⟨hr1, hinv1, hcost1⟩ := hq
    have hinv' : ∀ a', dsu_inv (Function.update dsus a d1 a')
        (ta_emptyBlocks w s a') := by
      intro a'
      by_cases ha' : a' = a
      · subst ha'; rwa [Function.update_self]
      · rw [Function.update_of_ne ha']; exact hinv a'
    obtain ⟨hinv2, hres2, hcost2⟩ := ih (Function.update dsus a d1) hinv'
    have hstep : ta_queryAll w dsus s h (a :: l) =
        ((ta_queryAll w (Function.update dsus a d1) s h l).1,
          c1 + (ta_queryAll w (Function.update dsus a d1) s h l).2.1,
          r1 :: (ta_queryAll w (Function.update dsus a d1) s h l).2.2) := by
      simp [ta_queryAll, hres]
    rw [hstep]
    refine ⟨hinv2, by simp only [List.map_cons, hres2, hr1], ?_⟩
    have hsum := ta_pot_sum_update dsus a d1
    simp only [List.length_cons]
    omega

/-- 候选结果取最小。 -/
def ta_minOpt : List (Option (Fin n)) → Option (Fin n)
  | [] => none
  | none :: l => ta_minOpt l
  | some x :: l =>
    match ta_minOpt l with
    | none => some x
    | some y => some (min x y)

theorem ta_minOpt_eq_none_iff {l : List (Option (Fin n))} :
    ta_minOpt l = none ↔ ∀ y, some y ∉ l := by
  induction l with
  | nil => simp [ta_minOpt]
  | cons o l ih =>
    cases o with
    | none =>
      simp only [ta_minOpt, List.mem_cons, reduceCtorEq, false_or]
      exact ih
    | some z =>
      cases hmin : ta_minOpt l with
      | none =>
        simp only [ta_minOpt, hmin, List.mem_cons, Option.some.injEq]
        constructor
        · intro h; cases h
        · intro h; exact absurd (h z (Or.inl rfl)) (by simp)
      | some y =>
        simp only [ta_minOpt, hmin, List.mem_cons, Option.some.injEq]
        constructor
        · intro h; cases h
        · intro h; exact absurd (h z (Or.inl rfl)) (by simp)

theorem ta_minOpt_eq_some_iff {l : List (Option (Fin n))} {x : Fin n} :
    ta_minOpt l = some x ↔
      some x ∈ l ∧ ∀ y, some y ∈ l → x ≤ y := by
  induction l generalizing x with
  | nil => simp [ta_minOpt]
  | cons o l ih =>
    cases o with
    | none =>
      simp only [ta_minOpt, List.mem_cons, reduceCtorEq, false_or]
      exact ih
    | some z =>
      cases hmin : ta_minOpt l with
      | none =>
        have hnone : ∀ y, some y ∉ l := ta_minOpt_eq_none_iff.mp hmin
        simp only [ta_minOpt, hmin, List.mem_cons, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Or.inl rfl, fun y hy => by
            cases hy with
            | inl hy => rw [hy]
            | inr hy => exact absurd hy (hnone y)⟩
        · rintro ⟨rfl | hx, -⟩
          · rfl
          · exact absurd hx (hnone x)
      | some y =>
        obtain ⟨hy_mem, hy_min⟩ := ih.mp hmin
        simp only [ta_minOpt, hmin, List.mem_cons, Option.some.injEq]
        constructor
        · intro hxz
          constructor
          · cases le_total z y with
            | inl hzy =>
              rw [min_eq_left hzy] at hxz
              exact Or.inl hxz.symm
            | inr hyz =>
              rw [min_eq_right hyz] at hxz
              exact Or.inr (hxz ▸ hy_mem)
          · intro y' hy'
            cases hy' with
            | inl hy' =>
              have hle := min_le_left z y
              omega
            | inr hy' =>
              have h1 : min z y ≤ y := min_le_right z y
              have h2 := hy_min y' hy'
              omega
        · rintro ⟨rfl | hx, hmin'⟩
          · exact min_eq_left (hmin' y (Or.inr hy_mem))
          · have h1 : x ≤ z := hmin' z (Or.inl rfl)
            have h2 : x ≤ y := hmin' y (Or.inr hy_mem)
            have h3 : y ≤ x := hy_min x hx
            exact le_antisymm (le_trans (min_le_right z y) h3) (le_min h1 h2)

/-- 查得的最小后继即 `ta_query`（可见字母表完整时）。 -/
theorem ta_query_eq_minOpt {q : Q} {s : Finset (Fin n)} {h : ℕ}
    {vis : List A} (hvis : ∀ a, a ∈ vis ↔ M.τ q a = false) :
    ta_query M w q s h =
      ta_minOpt (vis.map fun a => ta_succ w s h a) := by
  cases hquery : ta_query M w q s h with
  | none =>
    symm
    rw [ta_minOpt_eq_none_iff]
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨a, ha, hsucc⟩ := hy
    rw [ta_query_eq_none_iff] at hquery
    obtain ⟨hy', hyh, hya, -⟩ := (ta_succ_eq_some_iff w).mp hsucc
    have hτ := hquery y hy' hyh
    rw [hya] at hτ
    rw [(hvis a).mp ha] at hτ
    cases hτ
  | some x =>
    symm
    rw [ta_minOpt_eq_some_iff]
    obtain ⟨hx, hxh, hτx, hmin⟩ := (ta_query_eq_some_iff M w).mp hquery
    constructor
    · rw [List.mem_map]
      refine ⟨w x, (hvis _).mpr hτx, ?_⟩
      rw [ta_succ_eq_some_iff]
      exact ⟨hx, hxh, rfl, fun y hy hyh hya =>
        hmin y hy hyh (by rw [hya]; exact hτx)⟩
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨a, ha, hsucc⟩ := hy
      obtain ⟨hy', hyh, hya, -⟩ := (ta_succ_eq_some_iff w).mp hsucc
      exact hmin y hy' hyh (by rw [hya]; exact (hvis a).mp ha)

/-! ## 执行：有界模拟 + 数据结构同步更新 -/

/-- 执行状态：有界模拟配置 + 每字母并查集。 -/
abbrev Ta_EState (A Q : Type*) (n : ℕ) :=
  Ta_BCfg Q n × (A → Dsu (ta_nblk n + 1))

/-- 执行不变量：配置合法，且运行中每字母并查集不变量对当前剩余集成立。 -/
def ta_einv (st : Ta_EState A Q n) : Prop :=
  ta_ok st.1.cfg ∧
    ∀ q s h, st.1.cfg = .run q s h →
      ∀ a, dsu_inv (st.2 a) (ta_emptyBlocks w s a)

/-- 执行一步：查全部可见字母后继（取最小即 `ta_query`），
按有界模拟转移，删除时同步更新数据结构。成本含常数簿记 5。 -/
def ta_execStep (vis : Q → List A) (st : Ta_EState A Q n) :
    Ta_EState A Q n × ℕ :=
  match hcfg : st.1.cfg with
  | .halt _ => (st, 0)
  | .run q s h =>
    let qr := ta_queryAll w st.2 s h (vis q)
    let bcfg' := ta_bstep M w st.1
    match ta_query M w q s h with
    | some x =>
      if ∃ q', M.δ q (w x) = some q' then
        let dr := ta_deleteDSU w qr.1 s x
        ((bcfg', dr.1), qr.2.1 + dr.2 + 5)
      else ((bcfg', qr.1), qr.2.1 + 5)
    | none => ((bcfg', qr.1), qr.2.1 + 5)

/-- 执行步在停机配置上的展开。 -/
theorem ta_execStep_halt {vis : Q → List A} {st : Ta_EState A Q n} {b : Bool}
    (hcfg : st.1.cfg = .halt b) : ta_execStep M w vis st = (st, 0) := by
  unfold ta_execStep; rw [hcfg]

/-- 执行步在运行配置上的展开。 -/
theorem ta_execStep_run {vis : Q → List A} {st : Ta_EState A Q n}
    {q : Q} {s : Finset (Fin n)} {h : ℕ} (hcfg : st.1.cfg = .run q s h) :
    ta_execStep M w vis st =
      match ta_query M w q s h with
      | some x =>
        if ∃ q', M.δ q (w x) = some q' then
          ((ta_bstep M w st.1,
            (ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).1),
            (ta_queryAll w st.2 s h (vis q)).2.1 +
              (ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).2 + 5)
        else ((ta_bstep M w st.1, (ta_queryAll w st.2 s h (vis q)).1),
          (ta_queryAll w st.2 s h (vis q)).2.1 + 5)
      | none => ((ta_bstep M w st.1, (ta_queryAll w st.2 s h (vis q)).1),
          (ta_queryAll w st.2 s h (vis q)).2.1 + 5) := by
  unfold ta_execStep; rw [hcfg]

/-- 有界模拟保持合法性。 -/
theorem ta_ok_bstep {b : Ta_BCfg Q n} (hb : ta_ok b.cfg) :
    ta_ok (ta_bstep M w b).cfg := by
  cases hcfg : b.cfg with
  | halt b' => rw [hcfg] at hb; rw [ta_bstep_halt M w hcfg, hcfg]; exact hb
  | run q s h =>
    rw [hcfg] at hb
    rw [ta_bstep_run M w hcfg]
    cases hsim : ta_sim M w (Ta_Cfg.run q s h) with
    | halt b' => trivial
    | run q' s' h' =>
      dsimp only
      by_cases hs : s' = s
      · rw [if_pos hs]
        by_cases hmem : Ta_Cfg.run q' s' h' ∈ b.seen
        · rw [if_pos hmem]; trivial
        · rw [if_neg hmem]
          have hok := ta_ok_sim M w (c := Ta_Cfg.run q s h) hb
          rw [hsim] at hok
          exact hok
      · rw [if_neg hs]
        have hok := ta_ok_sim M w (c := Ta_Cfg.run q s h) hb
        rw [hsim] at hok
        exact hok

/-- 执行步规格：配置走有界模拟一步、不变量保持、
成本 + 新势和 ≤ 旧势和 + 4|A| + 14，且查得的最小后继即 `ta_query`。 -/
theorem ta_execStep_spec {vis : Q → List A}
    (hvis_len : ∀ q, (vis q).length ≤ Fintype.card A)
    {st : Ta_EState A Q n} (hst : ta_einv w st) :
    (ta_execStep M w vis st).1.1 = ta_bstep M w st.1 ∧
    ta_einv w (ta_execStep M w vis st).1 ∧
    (ta_execStep M w vis st).2 + (∑ a, dsu_pot ((ta_execStep M w vis st).1.2 a)) ≤
      (∑ a, dsu_pot (st.2 a)) + (4 * Fintype.card A + 14) := by
  obtain ⟨hok, hinv⟩ := hst
  cases hcfg : st.1.cfg with
  | halt b =>
    have hstep : ta_execStep M w vis st = (st, 0) :=
      ta_execStep_halt M w hcfg
    rw [hstep]
    refine ⟨?_, ⟨hok, hinv⟩, by dsimp only; omega⟩
    rw [ta_bstep_halt M w hcfg]
  | run q s h =>
    have hh : h ≤ n := by rw [hcfg] at hok; exact hok
    obtain ⟨hinv1, hres1, hcost1⟩ :=
      ta_queryAll_spec w hh (vis q) st.2 (hinv q s h hcfg)
    have hvis_len := hvis_len q
    cases hquery : ta_query M w q s h with
    | none =>
      have hstep : ta_execStep M w vis st =
          ((ta_bstep M w st.1, (ta_queryAll w st.2 s h (vis q)).1),
            (ta_queryAll w st.2 s h (vis q)).2.1 + 5) := by
        rw [ta_execStep_run M w hcfg, hquery]
      rw [hstep]
      refine ⟨rfl, ⟨ta_ok_bstep M w hok, ?_⟩, by
        show (ta_queryAll w st.2 s h (vis q)).2.1 + 5 +
            (∑ a, dsu_pot ((ta_queryAll w st.2 s h (vis q)).1 a)) ≤
          (∑ a, dsu_pot (st.2 a)) + (4 * Fintype.card A + 14)
        have hmul := Nat.mul_le_mul_left 4 hvis_len
        omega⟩
      intro q' s' h' hcfg'
      -- 无删除：s' = s（端标记落回）或停机
      have hs' : s' = s := by
        rw [ta_bstep_run M w hcfg] at hcfg'
        have hsim : ta_sim M w (Ta_Cfg.run q s h) = ta_end M q s := by
          simp [ta_sim, hquery]
        rw [hsim] at hcfg'
        dsimp only at hcfg'
        unfold ta_end at hcfg'
        cases hδe : M.δe q with
        | none => rw [hδe] at hcfg'; cases hcfg'
        | some e =>
          cases e with
          | inl b => rw [hδe] at hcfg'; cases hcfg'
          | inr q'' =>
            rw [hδe] at hcfg'
            dsimp only at hcfg'
            by_cases hmem : Ta_Cfg.run q'' s 0 ∈ st.1.seen
            · rw [if_pos rfl, if_pos hmem] at hcfg'; cases hcfg'
            · rw [if_pos rfl, if_neg hmem] at hcfg'
              cases hcfg'; rfl
      rw [hs']
      exact hinv1
    | some x =>
      have hx : x ∈ s := ((ta_query_eq_some_iff M w).mp hquery).1
      by_cases hδ : ∃ q', M.δ q (w x) = some q'
      · have hδex := hδ
        obtain ⟨q', hδ'⟩ := hδ
        have hstep : ta_execStep M w vis st =
            ((ta_bstep M w st.1,
              (ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).1),
              (ta_queryAll w st.2 s h (vis q)).2.1 +
                (ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).2 + 5) := by
          rw [ta_execStep_run M w hcfg, hquery]; dsimp only; rw [if_pos hδex]
        obtain ⟨hinv2, hcost2⟩ := ta_deleteDSU_spec w hx hinv1
        rw [hstep]
        refine ⟨rfl, ⟨ta_ok_bstep M w hok, ?_⟩, by
          show (ta_queryAll w st.2 s h (vis q)).2.1 +
              (ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).2 + 5 +
              (∑ a, dsu_pot
                ((ta_deleteDSU w (ta_queryAll w st.2 s h (vis q)).1 s x).1 a)) ≤
            (∑ a, dsu_pot (st.2 a)) + (4 * Fintype.card A + 14)
          have hmul := Nat.mul_le_mul_left 4 hvis_len
          omega⟩
        intro q'' s' h' hcfg'
        have hs' : s' = s.erase x := by
          rw [ta_bstep_run M w hcfg] at hcfg'
          have hsim : ta_sim M w (Ta_Cfg.run q s h) = .run q' (s.erase x) (x.val + 1) := by
            simp [ta_sim, hquery, ta_read, hδ']
          rw [hsim] at hcfg'
          dsimp only at hcfg'
          by_cases hs : s.erase x = s
          · rw [if_pos hs] at hcfg'
            by_cases hmem : Ta_Cfg.run q' (s.erase x) (x.val + 1) ∈ st.1.seen
            · rw [if_pos hmem] at hcfg'; cases hcfg'
            · rw [if_neg hmem] at hcfg'; cases hcfg'; rfl
          · rw [if_neg hs] at hcfg'; cases hcfg'; rfl
        rw [hs']
        exact hinv2
      · have hstep : ta_execStep M w vis st =
            ((ta_bstep M w st.1, (ta_queryAll w st.2 s h (vis q)).1),
              (ta_queryAll w st.2 s h (vis q)).2.1 + 5) := by
          rw [ta_execStep_run M w hcfg, hquery]; dsimp only; rw [if_neg hδ]
        rw [hstep]
        refine ⟨rfl, ⟨ta_ok_bstep M w hok, ?_⟩, by
          show (ta_queryAll w st.2 s h (vis q)).2.1 + 5 +
              (∑ a, dsu_pot ((ta_queryAll w st.2 s h (vis q)).1 a)) ≤
            (∑ a, dsu_pot (st.2 a)) + (4 * Fintype.card A + 14)
          have hmul := Nat.mul_le_mul_left 4 hvis_len
          omega⟩
        intro q' s' h' hcfg'
        -- δ 无定义：模拟停机拒绝，bcfg' 停机，与 run 矛盾
        exfalso
        rw [ta_bstep_run M w hcfg] at hcfg'
        have hδnone : M.δ q (w x) = none := by
          cases hδ' : M.δ q (w x) with
          | none => rfl
          | some q' => exact absurd ⟨q', hδ'⟩ hδ
        have hsim : ta_sim M w (Ta_Cfg.run q s h) = .halt false := by
          simp [ta_sim, hquery, ta_read, hδnone]
        rw [hsim] at hcfg'
        dsimp only at hcfg'
        cases hcfg'

/-- 执行 `t` 步，返回（末状态，总成本）。 -/
def ta_exec (vis : Q → List A) : ℕ → Ta_EState A Q n → Ta_EState A Q n × ℕ
  | 0, st => (st, 0)
  | t + 1, st =>
    let r := ta_execStep M w vis st
    let rest := ta_exec vis t r.1
    (rest.1, r.2 + rest.2)

/-- 多步执行规格：配置为有界模拟 `t` 步、不变量保持、成本摊还界。 -/
theorem ta_exec_spec {vis : Q → List A}
    (hvis_len : ∀ q, (vis q).length ≤ Fintype.card A) :
    ∀ (t : ℕ) (st : Ta_EState A Q n),
    ta_einv w st →
    (ta_exec M w vis t st).1.1 = (ta_bstep M w)^[t] st.1 ∧
    ta_einv w (ta_exec M w vis t st).1 ∧
    (ta_exec M w vis t st).2 + (∑ a, dsu_pot ((ta_exec M w vis t st).1.2 a)) ≤
      (∑ a, dsu_pot (st.2 a)) + t * (4 * Fintype.card A + 14) := by
  intro t
  induction t with
  | zero =>
    intro st hst
    exact ⟨rfl, hst, by simp [ta_exec]⟩
  | succ t ih =>
    intro st hst
    obtain ⟨hcfg1, hinv1, hcost1⟩ := ta_execStep_spec M w hvis_len hst
    obtain ⟨hcfg2, hinv2, hcost2⟩ := ih (ta_execStep M w vis st).1 hinv1
    have hexec : ta_exec M w vis (t + 1) st =
        ((ta_exec M w vis t (ta_execStep M w vis st).1).1,
          (ta_execStep M w vis st).2 + (ta_exec M w vis t (ta_execStep M w vis st).1).2) := rfl
    rw [hexec]
    dsimp only
    refine ⟨?_, hinv2, by
      have hmul : (t + 1) * (4 * Fintype.card A + 14) =
          t * (4 * Fintype.card A + 14) + (4 * Fintype.card A + 14) := by ring
      omega⟩
    rw [hcfg2, hcfg1, ← Function.iterate_succ_apply, Function.iterate_succ_apply']


/-! ## 初始化：每字母 union 全部初始空块（原文 §3） -/

/-- 依次 union 列表中的空块。 -/
def ta_unionList (d : Dsu (ta_nblk n + 1)) : List (Fin (ta_nblk n + 1)) →
    Dsu (ta_nblk n + 1) × ℕ
  | [] => (d, 0)
  | k :: l =>
    if hk : k.val < ta_nblk n then
      let res := dsu_union_empty d k (by omega)
      let rest := ta_unionList res.1 l
      (rest.1, res.2 + rest.2)
    else ta_unionList d l

theorem ta_unionList_spec {E : Finset (Fin (ta_nblk n + 1))} :
    ∀ (l : List (Fin (ta_nblk n + 1))) (d : Dsu (ta_nblk n + 1)),
      dsu_inv d E → l.Nodup →
      (∀ k ∈ l, k ∉ E ∧ k.val < ta_nblk n) →
      dsu_inv (ta_unionList d l).1 (E ∪ l.toFinset) ∧
      (ta_unionList d l).2 + dsu_pot (ta_unionList d l).1 ≤
        dsu_pot d + 8 * l.length := by
  intro l
  induction l generalizing E with
  | nil =>
    intro d hinv _ _
    exact ⟨by simpa [ta_unionList] using hinv, by simp [ta_unionList]⟩
  | cons k l ih =>
    intro d hinv hnodup hvalid
    obtain ⟨hkE, hkN⟩ := hvalid k (List.Mem.head l)
    obtain ⟨d1, c1, hres⟩ :
        ∃ d1 c1, dsu_union_empty d k (by omega : k.val + 1 < ta_nblk n + 1) =
          (d1, c1) := ⟨_, _, rfl⟩
    have hunion := dsu_union_empty_spec hinv hkE
      (by omega : k.val + 1 < ta_nblk n + 1)
    rw [hres] at hunion
    dsimp only at hunion
    obtain ⟨hinv1, hcost1⟩ := hunion
    have hstep : ta_unionList d (k :: l) =
        ((ta_unionList d1 l).1, c1 + (ta_unionList d1 l).2) := by
      conv_lhs => unfold ta_unionList
      rw [dif_pos hkN, hres]
    rw [List.nodup_cons] at hnodup
    obtain ⟨hinv2, hcost2⟩ := ih d1 hinv1 hnodup.2 (fun k' hk' => by
      obtain ⟨hk'E, hk'N⟩ := hvalid k' (List.Mem.tail k hk')
      refine ⟨?_, hk'N⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hnodup.1 (he ▸ hk'), hk'E⟩)
    rw [hstep]
    dsimp only
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    have hE : insert k E ∪ l.toFinset = E ∪ (k :: l).toFinset := by
      ext t
      simp [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
    rwa [hE] at hinv2

/-- 初始并查集族：每字母从 `dsu_init` union 全部初始空块。 -/
def ta_initDSUs (blocks : A → List (Fin (ta_nblk n + 1))) :
    (A → Dsu (ta_nblk n + 1)) × ℕ :=
  (fun a => (ta_unionList (dsu_init (ta_nblk n + 1)) (blocks a)).1,
    ∑ a, (ta_unionList (dsu_init (ta_nblk n + 1)) (blocks a)).2)

theorem ta_initDSUs_spec {blocks : A → List (Fin (ta_nblk n + 1))}
    (s : Finset (Fin n))
    (hblocks : ∀ a, (blocks a).toFinset = ta_emptyBlocks w s a ∧
      (blocks a).Nodup) :
    (∀ a, dsu_inv ((ta_initDSUs blocks).1 a) (ta_emptyBlocks w s a)) ∧
    (ta_initDSUs blocks).2 + (∑ a, dsu_pot ((ta_initDSUs blocks).1 a)) ≤
      Fintype.card A * ((ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) +
        8 * (ta_nblk n + 1)) := by
  have hper : ∀ a, dsu_inv ((ta_initDSUs blocks).1 a) (ta_emptyBlocks w s a) ∧
      (ta_unionList (dsu_init (ta_nblk n + 1)) (blocks a)).2 +
        dsu_pot ((ta_initDSUs blocks).1 a) ≤
        (ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) +
          8 * (ta_nblk n + 1) := by
    intro a
    obtain ⟨hinv, hcost⟩ := ta_unionList_spec (E := ∅)
      (blocks a) (dsu_init (ta_nblk n + 1))
      (dsu_init_inv _) (hblocks a).2 (fun k hk => by
        have hk' : k ∈ ta_emptyBlocks w s a := by
          rw [← (hblocks a).1]
          exact List.mem_toFinset.mpr hk
        rw [ta_mem_emptyBlocks] at hk'
        exact ⟨by simp, hk'.1⟩)
    refine ⟨?_, ?_⟩
    · have hE : (∅ : Finset (Fin (ta_nblk n + 1))) ∪ (blocks a).toFinset =
          ta_emptyBlocks w s a := by
        rw [(hblocks a).1]; simp
      rw [hE] at hinv
      exact hinv
    · have hlen : (blocks a).length ≤ ta_nblk n + 1 := by
        have h1 : (blocks a).length = (blocks a).toFinset.card :=
          (List.toFinset_card_of_nodup (hblocks a).2).symm
        rw [h1, (hblocks a).1]
        calc (ta_emptyBlocks w s a).card ≤ Finset.univ.card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = ta_nblk n + 1 := by simp
      rw [dsu_pot_init] at hcost
      show (ta_unionList (dsu_init (ta_nblk n + 1)) (blocks a)).2 +
          dsu_pot (ta_unionList (dsu_init (ta_nblk n + 1)) (blocks a)).1 ≤ _
      omega
  refine ⟨fun a => (hper a).1, ?_⟩
  calc (ta_initDSUs blocks).2 + (∑ a, dsu_pot ((ta_initDSUs blocks).1 a))
      = ∑ a, ((ta_unionList (dsu_init (ta_nblk n + 1))
          (blocks a)).2 +
          dsu_pot ((ta_initDSUs blocks).1 a)) := by
        rw [Finset.sum_add_distrib]
        rfl
    _ ≤ ∑ _a : A, ((ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) +
          8 * (ta_nblk n + 1)) :=
        Finset.sum_le_sum fun a _ => (hper a).2
    _ = Fintype.card A * ((ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) +
          8 * (ta_nblk n + 1)) := by
        simp [Finset.sum_const, Finset.card_univ]

/-! ## 总界：`O(n)` 字操作、`O(n log n)` log-cost（原文 §4 结论） -/

/-- 初始势因子界：`(N+1)(log2(N+1)+1) ≤ 20(n+1)`。 -/
theorem ta_pot_factor_le :
    (ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) ≤ 20 * (n + 1) := by
  have hB := ta_B_pos n
  -- (N+1)·B ≤ n + 2B
  have hNB : (ta_nblk n + 1) * ta_B n ≤ n + 2 * ta_B n := by
    have h1 : ta_nblk n * ta_B n ≤ n + ta_B n - 1 := by
      unfold ta_nblk ta_N
      exact Nat.div_mul_le_self _ _
    have hexp : (ta_nblk n + 1) * ta_B n = ta_nblk n * ta_B n + ta_B n := by ring
    omega
  -- log2(N+1)+1 ≤ 5B
  have hlog : Nat.log2 (ta_nblk n + 1) + 1 ≤ 5 * ta_B n := by
    have hN1 : ta_nblk n + 1 ≤ n + 2 := by
      have h := ta_N_le (n := n) (B := ta_B n) hB
      show ta_N n (ta_B n) + 1 ≤ n + 2
      omega
    have h2B : Nat.log2 n ≤ 2 * ta_B n + 1 := by
      have hBdef : ta_B n = max 1 (Nat.log2 n / 2) := rfl
      omega
    have hlt : ta_nblk n + 1 < 2 ^ (2 * ta_B n + 3) := by
      have h3 : n < 2 ^ (Nat.log2 n + 1) := by
        rw [Nat.log2_eq_log_two]
        exact Nat.lt_pow_succ_log_self (by decide) n
      have h4 : (2 : ℕ) ^ (Nat.log2 n + 1) ≤ 2 ^ (2 * ta_B n + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : (2 : ℕ) ^ (2 * ta_B n + 2) < 2 ^ (2 * ta_B n + 3) :=
        Nat.pow_lt_pow_succ (by decide)
      have hpos : 0 < (2 : ℕ) ^ (2 * ta_B n + 2) := pow_pos (by decide) _
      have h6 : (2 : ℕ) ^ (2 * ta_B n + 3) = 2 * 2 ^ (2 * ta_B n + 2) := by
        have hexp : 2 * ta_B n + 3 = (2 * ta_B n + 2) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      omega
    have hloglt : Nat.log2 (ta_nblk n + 1) < 2 * ta_B n + 3 := by
      rw [Nat.log2_eq_log_two, Nat.log_lt_iff_lt_pow (by decide) (by omega)]
      exact hlt
    omega
  calc (ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1)
      ≤ (ta_nblk n + 1) * (5 * ta_B n) := Nat.mul_le_mul_left _ hlog
    _ = 5 * ((ta_nblk n + 1) * ta_B n) := by ring
    _ ≤ 5 * (n + 2 * ta_B n) := Nat.mul_le_mul_left 5 hNB
    _ ≤ 20 * (n + 1) := by
        have hBle : ta_B n ≤ n + 1 := by
          unfold ta_B
          have h1 : Nat.log2 n ≤ n := Nat.log2_le_self n
          omega
        have h2 : 5 * (n + 2 * ta_B n) ≤ 5 * (n + 2 * (n + 1)) := by
          apply Nat.mul_le_mul_left
          omega
        omega

/-- 内存字数：每字母并查集 4 数组 × (N+1) + 掩码 N，输入 n 字。 -/
def ta_mem (n : ℕ) : ℕ :=
  Fintype.card A * (4 * (ta_nblk n + 1) + ta_nblk n) + n

/-- 主定理：固定机器与字母表，成员判定可用 `O(n)` 字操作、`O(n)` 字内存完成
（常数只依赖 `|A|`、`|Q|`），接受性与语义一致；
log-cost 乘因子 `log2(n+2)+1` 即原文 `O(n log n)`。
`vis`/`blocks` 是可见字母表与初始空块的枚举（存在性由有限性给出）。 -/
theorem ta_main (q₀ : Q) :
    ∃ (vis : Q → List A) (blocks : A → List (Fin (ta_nblk n + 1)))
      (C k cost : ℕ) (b' : Bool),
      (∀ q a, a ∈ vis q ↔ M.τ q a = false) ∧
      (∀ a, (blocks a).toFinset = ta_emptyBlocks w Finset.univ a ∧
        (blocks a).Nodup) ∧
      k ≤ n * (Fintype.card Q + 1) + Fintype.card Q + 1 ∧
      cost ≤ C * (n + 1) ∧
      cost * (Nat.log2 (n + 2) + 1) ≤ C * (n + 1) * (Nat.log2 (n + 2) + 1) ∧
      ta_mem (A := A) n ≤ C * (n + 1) ∧
      ((ta_exec M w vis k
        (ta_binit (.run q₀ Finset.univ 0),
          (ta_initDSUs blocks).1)).1.1.cfg =
        .halt b') ∧
      (b' = true ↔ ta_accepts_sem M w (.run q₀ Finset.univ 0)) := by
  classical
  obtain ⟨vis, hvis, hvis_nodup⟩ :
      ∃ vis : Q → List A, (∀ q a, a ∈ vis q ↔ M.τ q a = false) ∧
        ∀ q, (vis q).Nodup :=
    ⟨fun q => (Finset.univ.filter fun a => M.τ q a = false).toList,
      fun q a => by simp, fun q => Finset.nodup_toList _⟩
  have hvis_len : ∀ q, (vis q).length ≤ Fintype.card A := by
    intro q
    have h1 : (vis q).length = (vis q).toFinset.card :=
      (List.toFinset_card_of_nodup (hvis_nodup q)).symm
    rw [h1]
    calc (vis q).toFinset.card ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card A := Finset.card_univ
  obtain ⟨blocks, hblocks⟩ :
      ∃ blocks : A → List (Fin (ta_nblk n + 1)),
        ∀ a, (blocks a).toFinset = ta_emptyBlocks w Finset.univ a ∧
          (blocks a).Nodup :=
    ⟨fun a => (ta_emptyBlocks w Finset.univ a).toList,
      fun a => ⟨Finset.toList_toFinset _, Finset.nodup_toList _⟩⟩
  obtain ⟨⟨k, hk, b', hb'⟩, haccept⟩ :=
    ta_bounded_main M w (c := .run q₀ Finset.univ 0) (by simp)
  set st₀ : Ta_EState A Q n :=
    (ta_binit (.run q₀ Finset.univ 0), (ta_initDSUs blocks).1) with hst₀
  have hinv0 : ta_einv w st₀ := by
    refine ⟨by show ta_ok (Ta_Cfg.run q₀ Finset.univ 0); simp, ?_⟩
    intro q s h hcfg
    have hs : s = Finset.univ := by
      have hcfg0 : st₀.1.cfg = Ta_Cfg.run q₀ Finset.univ 0 := rfl
      rw [hcfg0] at hcfg
      cases hcfg
      rfl
    rw [hs]
    exact (ta_initDSUs_spec w Finset.univ hblocks).1
  obtain ⟨hcfgk, -, hcostk⟩ := ta_exec_spec M w hvis_len k st₀ hinv0
  -- 总成本 = 建表 + 掩码/翻译初始化 + 并查集初始化 + 执行
  set cost := ta_table_cost (ta_B n) +
    (Fintype.card A * ta_nblk n * ta_B n + n) +
    (ta_initDSUs blocks).2 + (ta_exec M w vis k st₀).2 with hcost
  have hcost_bound : cost ≤ (8 + (2 * Fintype.card A + 1) + 36 * Fintype.card A +
      (Fintype.card Q + 2) * (4 * Fintype.card A + 14)) * (n + 1) := by
    -- 成本界：逐项估计后 omega
    have htable := ta_table_cost_le n
    have hmask : Fintype.card A * ta_nblk n * ta_B n + n ≤
        (2 * Fintype.card A + 1) * (n + 1) := by
      have hNB : ta_nblk n * ta_B n ≤ 2 * (n + 1) := by
        have h1 : ta_nblk n * ta_B n ≤ n + ta_B n := by
          have h2 : ta_nblk n * ta_B n ≤ n + ta_B n - 1 := by
            unfold ta_nblk ta_N
            exact Nat.div_mul_le_self _ _
          omega
        have hBle : ta_B n ≤ n + 1 := by
          unfold ta_B
          have := Nat.log2_le_self n
          omega
        omega
      calc Fintype.card A * ta_nblk n * ta_B n + n
          = Fintype.card A * (ta_nblk n * ta_B n) + n := by ring
        _ ≤ Fintype.card A * (2 * (n + 1)) + (n + 1) := by
            have := Nat.mul_le_mul_left (Fintype.card A) hNB
            omega
        _ = (2 * Fintype.card A + 1) * (n + 1) := by ring
    have hinit := (ta_initDSUs_spec w Finset.univ hblocks).2
    have hpot := ta_pot_factor_le (n := n)
    have hN1 : ta_nblk n + 1 ≤ 2 * (n + 1) := by
      have h := ta_N_le (n := n) (B := ta_B n) (ta_B_pos n)
      show ta_N n (ta_B n) + 1 ≤ 2 * (n + 1)
      omega
    have hinit' : (ta_initDSUs blocks).2 +
        (∑ a, dsu_pot ((ta_initDSUs blocks).1 a)) ≤
        36 * Fintype.card A * (n + 1) := by
      calc (ta_initDSUs blocks).2 +
            (∑ a, dsu_pot ((ta_initDSUs blocks).1 a))
          ≤ Fintype.card A * ((ta_nblk n + 1) * (Nat.log2 (ta_nblk n + 1) + 1) +
              8 * (ta_nblk n + 1)) := hinit
        _ ≤ Fintype.card A * (20 * (n + 1) + 8 * (2 * (n + 1))) := by
            apply Nat.mul_le_mul_left
            have h8 : 8 * (ta_nblk n + 1) ≤ 16 * (n + 1) := by omega
            omega
        _ = 36 * Fintype.card A * (n + 1) := by ring
    have hk' : k ≤ (Fintype.card Q + 2) * (n + 1) := by
      have h1 : n * (Fintype.card Q + 1) + Fintype.card Q + 1 ≤
          (Fintype.card Q + 2) * (n + 1) := by
        have hexp : (Fintype.card Q + 2) * (n + 1) =
            n * (Fintype.card Q + 1) + Fintype.card Q + 1 + (n + 1) := by ring
        omega
      omega
    have hexec : (ta_exec M w vis k st₀).2 ≤
        (∑ a, dsu_pot ((ta_initDSUs blocks).1 a)) +
          (Fintype.card Q + 2) * (4 * Fintype.card A + 14) * (n + 1) := by
      have h1 : k * (4 * Fintype.card A + 14) ≤
          ((Fintype.card Q + 2) * (n + 1)) * (4 * Fintype.card A + 14) :=
        Nat.mul_le_mul_right _ hk'
      have h2 : (∑ a, dsu_pot (st₀.2 a)) =
          ∑ a, dsu_pot ((ta_initDSUs blocks).1 a) := rfl
      have h3 : ((Fintype.card Q + 2) * (n + 1)) * (4 * Fintype.card A + 14) =
          (Fintype.card Q + 2) * (4 * Fintype.card A + 14) * (n + 1) := by ring
      omega
    -- 合并
    have hC : (8 + (2 * Fintype.card A + 1) + 36 * Fintype.card A +
        (Fintype.card Q + 2) * (4 * Fintype.card A + 14)) * (n + 1) =
        8 * (n + 1) + (2 * Fintype.card A + 1) * (n + 1) +
        36 * Fintype.card A * (n + 1) +
        (Fintype.card Q + 2) * (4 * Fintype.card A + 14) * (n + 1) := by ring
    rw [hC]
    omega
  have hmem_bound : ta_mem (A := A) n ≤
      (10 * Fintype.card A + 1) * (n + 1) := by
    have hN1 : ta_nblk n + 1 ≤ 2 * (n + 1) := by
      have h := ta_N_le (n := n) (B := ta_B n) (ta_B_pos n)
      show ta_N n (ta_B n) + 1 ≤ 2 * (n + 1)
      omega
    unfold ta_mem
    have h1 : Fintype.card A * (4 * (ta_nblk n + 1) + ta_nblk n) ≤
        Fintype.card A * (10 * (n + 1)) := by
      apply Nat.mul_le_mul_left
      omega
    have h2 : Fintype.card A * (10 * (n + 1)) =
        10 * Fintype.card A * (n + 1) := by ring
    have h3 : (10 * Fintype.card A + 1) * (n + 1) =
        10 * Fintype.card A * (n + 1) + (n + 1) := by ring
    omega
  refine ⟨vis, blocks, 8 + (2 * Fintype.card A + 1) + 36 * Fintype.card A +
    (Fintype.card Q + 2) * (4 * Fintype.card A + 14) +
    (10 * Fintype.card A + 1), k, cost, b', hvis, hblocks, hk, ?_, ?_, ?_, ?_, ?_⟩
  · calc cost ≤ (8 + (2 * Fintype.card A + 1) + 36 * Fintype.card A +
          (Fintype.card Q + 2) * (4 * Fintype.card A + 14)) * (n + 1) :=
        hcost_bound
      _ ≤ _ := by
          apply Nat.mul_le_mul_right
          omega
  · apply Nat.mul_le_mul_right
    calc cost ≤ (8 + (2 * Fintype.card A + 1) + 36 * Fintype.card A +
            (Fintype.card Q + 2) * (4 * Fintype.card A + 14)) * (n + 1) :=
          hcost_bound
      _ ≤ _ := by
          apply Nat.mul_le_mul_right
          omega
  · calc ta_mem (A := A) n ≤ (10 * Fintype.card A + 1) * (n + 1) := hmem_bound
      _ ≤ _ := by
          apply Nat.mul_le_mul_right
          omega
  · rw [hcfgk]
    exact hb'
  · constructor
    · intro hb
      apply haccept.mp
      exact ⟨k, by subst hb; exact hb'⟩
    · intro hacc
      obtain ⟨k', hk'⟩ := haccept.mpr hacc
      -- 有界模拟停机后不动，接受步与停机步比较
      by_cases hkk : k' ≤ k
      · have h1 : (ta_bstep M w)^[k] (ta_binit (.run q₀ Finset.univ 0)) =
            (ta_bstep M w)^[k - k']
              ((ta_bstep M w)^[k'] (ta_binit (.run q₀ Finset.univ 0))) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkk]
        have h2 : ∀ t (b : Ta_BCfg Q n), b.cfg = .halt true →
            ((ta_bstep M w)^[t] b).cfg = .halt true := by
          intro t
          induction t with
          | zero => intro b hb; exact hb
          | succ t ih =>
            intro b hb
            rw [Function.iterate_succ_apply', ta_bstep_halt M w (ih b hb),
              ih b hb]
        have h3 := h2 (k - k') _ hk'
        have h4 : ((ta_bstep M w)^[k] (ta_binit (.run q₀ Finset.univ 0))).cfg =
            .halt true := (congrArg Ta_BCfg.cfg h1).trans h3
        rw [hb'] at h4
        cases h4
        rfl
      · have h1 : (ta_bstep M w)^[k'] (ta_binit (.run q₀ Finset.univ 0)) =
            (ta_bstep M w)^[k' - k]
              ((ta_bstep M w)^[k] (ta_binit (.run q₀ Finset.univ 0))) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        have h2 : ∀ t (b : Ta_BCfg Q n), b.cfg = .halt b' →
            ((ta_bstep M w)^[t] b).cfg = .halt b' := by
          intro t
          induction t with
          | zero => intro b hb; exact hb
          | succ t ih =>
            intro b hb
            rw [Function.iterate_succ_apply', ta_bstep_halt M w (ih b hb),
              ih b hb]
        have h3 := h2 (k' - k) _ hb'
        have h4 : ((ta_bstep M w)^[k'] (ta_binit (.run q₀ Finset.univ 0))).cfg =
            .halt b' := (congrArg Ta_BCfg.cfg h1).trans h3
        rw [hk'] at h4
        cases h4
        rfl

end Ta
