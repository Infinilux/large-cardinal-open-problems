import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Common

/-!
# 并查集后继结构与秩摊还界（原文 §3–§4）

原文：`adjacent-math/translucent-automata/paper/LinearWordRAMMembership.md`
§3「Successors of blocks by disjoint sets」与 §4「Elementary amortized bound」。

形式化范围：单个字母的块后继并查集。节点 `Fin m`（`m` = 块数 + 1，
末节点为哨兵，永不声明为空）。状态 `Dsu m` 含真实数据
`parent / rank / mx / sz`（`mx`、`sz` 只在根处有意义，`mx` 存分量最大
节点本身）。不变量 `DsuInv d rootOf E` 以 ghost 量打包：`rootOf v` 为
`v` 所属分量的根，`E` 为已声明空的块集；对外接口用存在量化
`dsu_inv d E := ∃ rootOf, DsuInv d rootOf E`，主组装只需跟踪 `E`。

核心不变量：根即 `parent v = v ⟺ rootOf v = v`；非根边秩严格递增；
根处 `sz` 为分量大小且 `2 ^ rank ≤ sz`（故 `rank ≤ log2 m`，单列为
`rank_le` 字段）；后继不变量 `mx_succ`：`mx (rootOf k)` 是最小的
不在 `E` 中的 `≥ k` 下标；`mx_mem`：该最大节点确在本分量内
（合并时保证其余分量的后继不变，原文「分量 = 连续空块 + 一个非空块」
的等价打包）。

操作：`dsu_find` 带路径压缩（递归、燃料 `log2 m + 1`，秩严格递增
保证够用），返回后继下标；`dsu_union_empty k` 把 `k` 所在分量与
`k+1` 所在分量按秩合并并把 `k` 加入 `E`。势函数
`dsu_pot d = ∑ v, (log2 m + 1 - rank (parent v))`（原文 §4 的
「父秩只升、每节点非末边至多收费 `O(log N)` 次」的势函数形式）：
单步 `find` 成本 + 势 ≤ 2 + 旧势，单步 `union` ≤ 8 + 旧势，
任意操作序列总成本 ≤ 8 · 操作数 + 初始势（`dsu_run_spec`），
初始势 = `m · (log2 m + 1)`。

未做：§2 分块掩码查表、§1 模拟与本结构的组装、log-cost RAM 结论。
全文件无 `sorry`、无 `noncomputable` 实例；`rootOf / E` 只是不变量的
ghost 量，操作真实更新 `parent / rank / mx / sz`。
-/

namespace Ta

/-- 并查集状态：`parent` 父指针，`rank` 秩，`mx` 分量最大节点（根处），
`sz` 分量大小（根处）。 -/
structure Dsu (m : ℕ) where
  parent : Fin m → Fin m
  rank : Fin m → ℕ
  mx : Fin m → Fin m
  sz : Fin m → ℕ

/-- 不变量（ghost：`rootOf` 每节点所属根，`E` 已声明空集）。 -/
structure DsuInv {m : ℕ} (d : Dsu m) (rootOf : Fin m → Fin m)
    (E : Finset (Fin m)) : Prop where
  root_self : ∀ v, rootOf (rootOf v) = rootOf v
  root_parent : ∀ v, rootOf (d.parent v) = rootOf v
  isRoot : ∀ v, d.parent v = v ↔ rootOf v = v
  rank_lt : ∀ v, d.parent v ≠ v → d.rank v < d.rank (d.parent v)
  rank_le : ∀ v, d.rank v ≤ Nat.log2 m
  sz_root : ∀ r, rootOf r = r →
    d.sz r = (Finset.univ.filter fun v => rootOf v = r).card
  pow_le_sz : ∀ r, rootOf r = r → 2 ^ d.rank r ≤ d.sz r
  mx_mem : ∀ v, rootOf (d.mx (rootOf v)) = rootOf v
  mx_succ : ∀ v, v.val ≤ (d.mx (rootOf v)).val ∧ d.mx (rootOf v) ∉ E ∧
    ∀ j : Fin m, v.val ≤ j.val → j.val < (d.mx (rootOf v)).val → j ∈ E

/-- 对外不变量：只跟踪已声明空集 `E`，`rootOf` 存在量化。 -/
def dsu_inv {m : ℕ} (d : Dsu m) (E : Finset (Fin m)) : Prop :=
  ∃ rootOf, DsuInv d rootOf E

/-- 势函数（原文 §4）：每节点按父秩计 `log2 m + 1 - rank (parent v)`。 -/
def dsu_pot {m : ℕ} (d : Dsu m) : ℕ :=
  ∑ v, (Nat.log2 m + 1 - d.rank (d.parent v))

/-- 初始状态：每节点自成一分量，秩 0，`mx` 为自身，`sz = 1`。 -/
def dsu_init (m : ℕ) : Dsu m where
  parent := id
  rank := fun _ => 0
  mx := id
  sz := fun _ => 1

/-- 初始不变量：`E = ∅`，`rootOf = id`。 -/
theorem dsu_init_inv (m : ℕ) : dsu_inv (dsu_init m) ∅ := by
  refine ⟨id, fun v => rfl, fun v => rfl, fun v => Iff.rfl,
    fun v h => absurd rfl h, fun v => Nat.zero_le _, ?_,
    fun r _ => le_rfl, fun v => rfl, ?_⟩
  · intro r _
    have h : (Finset.univ.filter fun v : Fin m => v = r) = {r} := by
      ext v; simp [eq_comm]
    show 1 = (Finset.univ.filter fun v : Fin m => v = r).card
    rw [h]; simp
  · intro v
    exact ⟨le_rfl, by simp [dsu_init], fun j hj1 hj2 => absurd hj2 (by
      show ¬ j.val < v.val; omega)⟩

/-- 初始势恰为 `m * (log2 m + 1)`。 -/
theorem dsu_pot_init (m : ℕ) :
    dsu_pot (dsu_init m) = m * (Nat.log2 m + 1) := by
  simp [dsu_pot, dsu_init, Finset.sum_const, Finset.card_univ]

/-- 秩沿父指针升到根：`rank v ≤ rank (rootOf v)`，等号仅当 `v` 是根。
对 `log2 m - rank v` 强归纳（父秩更大、且不超过 `log2 m`）。 -/
lemma dsu_rank_le_root {m : ℕ} {d : Dsu m} {rootOf : Fin m → Fin m}
    {E : Finset (Fin m)} (hinv : DsuInv d rootOf E) (v : Fin m) :
    d.rank v ≤ d.rank (rootOf v) ∧
    (d.rank v = d.rank (rootOf v) → d.parent v = v) := by
  suffices h : ∀ n v, Nat.log2 m - d.rank v = n →
      d.rank v ≤ d.rank (rootOf v) ∧
      (d.rank v = d.rank (rootOf v) → d.parent v = v) from h _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases hpk : d.parent v = v
    · have hr : rootOf v = v := (hinv.isRoot v).mp hpk
      exact ⟨by rw [hr], fun _ => hpk⟩
    · have hlt := hinv.rank_lt v hpk
      have hle := hinv.rank_le (d.parent v)
      have ih' := ih (Nat.log2 m - d.rank (d.parent v)) (by omega) (d.parent v) rfl
      rw [hinv.root_parent v] at ih'
      have ih1 := ih'.1
      exact ⟨by omega, fun heq => by exfalso; omega⟩

/-- 两函数仅在 `k` 处可不同，则总和差由 `k` 处项决定。 -/
lemma dsu_sum_eq_add_of_eq_off {m : ℕ} (f g : Fin m → ℕ) (k : Fin m)
    (h : ∀ v, v ≠ k → f v = g v) :
    (∑ v, f v) + g k = (∑ v, g v) + f k := by
  have hS : ∑ v ∈ Finset.univ.erase k, f v = ∑ v ∈ Finset.univ.erase k, g v :=
    Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)
  omega

/-- 改一个节点的父指针时势函数的变化（只有该节点项变）。 -/
lemma dsu_pot_update_parent {m : ℕ} (d : Dsu m) (k r : Fin m) :
    dsu_pot { d with parent := Function.update d.parent k r } +
        (Nat.log2 m + 1 - d.rank (d.parent k)) =
      dsu_pot d + (Nat.log2 m + 1 - d.rank r) := by
  have h := dsu_sum_eq_add_of_eq_off
    (fun v => Nat.log2 m + 1 - d.rank (Function.update d.parent k r v))
    (fun v => Nat.log2 m + 1 - d.rank (d.parent v)) k
    (fun v hv => by rw [Function.update_apply, ite_eq_right hv])
  simp only [Function.update_self] at h
  exact h

/-- 带路径压缩的 find（燃料版）：返回（新状态，成本，根）。
成本 = 路径边数 + 1（根检查）。燃料须大于 `log2 m - rank k`：
路径上秩严格递增且不超过 `log2 m`。 -/
def dsu_findAux {m : ℕ} : ℕ → Dsu m → Fin m → Dsu m × ℕ × Fin m
  | 0, d, k => (d, 0, k)
  | fuel + 1, d, k =>
      if d.parent k = k then (d, 1, k)
      else
        let res := dsu_findAux fuel d (d.parent k)
        ({ res.1 with parent := Function.update res.1.parent k res.2.2 },
          res.2.1 + 1, res.2.2)

/-- find 规格：不变量保持（`E`、`rootOf` 不变），返回根，
成本 + 新势 ≤ 旧势 + 2（非末边压缩使父秩严格变大、势至少降 1；
末边与根检查由常数 2 吸收，原文 §4）。 -/
lemma dsu_findAux_spec {m : ℕ} {rootOf : Fin m → Fin m} {E : Finset (Fin m)} :
    ∀ (fuel : ℕ) (d : Dsu m) (k : Fin m), DsuInv d rootOf E →
      Nat.log2 m < d.rank k + fuel →
      DsuInv (dsu_findAux fuel d k).1 rootOf E ∧
      (dsu_findAux fuel d k).2.2 = rootOf k ∧
      (dsu_findAux fuel d k).2.1 + dsu_pot (dsu_findAux fuel d k).1 ≤
        dsu_pot d + 2 ∧
      (d.parent k = k → (dsu_findAux fuel d k).1 = d ∧
        (dsu_findAux fuel d k).2.1 = 1) ∧
      (∀ v, d.rank v < d.rank k →
        (dsu_findAux fuel d k).1.parent v = d.parent v) ∧
      (dsu_findAux fuel d k).1.rank = d.rank ∧
      (dsu_findAux fuel d k).1.mx = d.mx ∧
      (dsu_findAux fuel d k).1.sz = d.sz := by
  intro fuel
  induction fuel with
  | zero =>
    intro d k hinv hfuel
    have hle := hinv.rank_le k
    exfalso; omega
  | succ fuel ih =>
    intro d k hinv hfuel
    by_cases hpk : d.parent k = k
    · have hr : rootOf k = k := (hinv.isRoot k).mp hpk
      have hstep : dsu_findAux (fuel + 1) d k = (d, 1, k) := by
        simp [dsu_findAux, hpk]
      rw [hstep]
      exact ⟨hinv, hr.symm,
        by show 1 + dsu_pot d ≤ dsu_pot d + 2; omega,
        fun _ => ⟨rfl, rfl⟩, fun v _ => rfl, rfl, rfl, rfl⟩
    · have hlt : d.rank k < d.rank (d.parent k) := hinv.rank_lt k hpk
      obtain ⟨d1, c1, r, hres⟩ :
          ∃ d1 c1 r, dsu_findAux fuel d (d.parent k) = (d1, c1, r) :=
        ⟨_, _, _, rfl⟩
      have ih' := ih d (d.parent k) hinv (by omega)
      rw [hres] at ih'
      obtain ⟨hinv1, hr, hcost1, hroot1, hpar1, hrank1, hmx1, hsz1⟩ := ih'
      rw [hinv.root_parent k] at hr
      dsimp only at hinv1 hr hcost1 hroot1 hpar1 hrank1 hmx1 hsz1
      have hstep : dsu_findAux (fuel + 1) d k =
          ({ d1 with parent := Function.update d1.parent k r }, c1 + 1, r) := by
        simp [dsu_findAux, hpk, hres]
      rw [hstep]
      set d' := { d1 with parent := Function.update d1.parent k r } with hd'
      have hpar' : ∀ v, d'.parent v = if v = k then r else d1.parent v := by
        intro v; simp [hd', Function.update_apply]
      have hrank' : d'.rank = d.rank := hrank1
      have hinv' : DsuInv d' rootOf E := by
        refine ⟨hinv1.root_self, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v
          by_cases hv : v = k
          · subst hv; simp [hpar', hr, hinv.root_self]
          · rw [hpar', ite_eq_right hv]; exact hinv1.root_parent v
        · intro v
          by_cases hv : v = k
          · subst hv; simp [hpar', hr]
          · rw [hpar', ite_eq_right hv]; exact hinv1.isRoot v
        · intro v hv
          by_cases hvk : v = k
          · rw [hpar', ite_eq_left hvk] at hv ⊢
            have hle := (dsu_rank_le_root hinv k).1
            have hne : d.rank k ≠ d.rank (rootOf k) :=
              fun heq => hpk ((dsu_rank_le_root hinv k).2 heq)
            have e1 : d'.rank v = d.rank k := by rw [hrank', hvk]
            have e2 : d'.rank r = d.rank (rootOf k) := by rw [hrank', hr]
            omega
          · rw [hpar', ite_eq_right hvk] at hv ⊢
            exact hinv1.rank_lt v hv
        · intro v; rw [hrank']; exact hinv.rank_le v
        · intro r0 hr0; exact hinv1.sz_root r0 hr0
        · intro r0 hr0; exact hinv1.pow_le_sz r0 hr0
        · intro v; exact hinv1.mx_mem v
        · intro v; exact hinv1.mx_succ v
      have hpar1k : d1.parent k = d.parent k := hpar1 k hlt
      have hpot : dsu_pot d' + (Nat.log2 m + 1 - d.rank (d.parent k)) =
          dsu_pot d1 + (Nat.log2 m + 1 - d.rank r) := by
        have h := dsu_pot_update_parent d1 k r
        have e1 : d1.rank (d.parent k) = d.rank (d.parent k) := by
          rw [hrank1]
        have e2 : d1.rank r = d.rank r := by rw [hrank1]
        rw [hpar1k, e1, e2] at h
        exact h
      have hcost : c1 + 1 + dsu_pot d' ≤ dsu_pot d + 2 := by
        by_cases hpr : d.parent k = r
        · have hpp : d.parent (d.parent k) = d.parent k := by
            rw [hpr, hr]
            exact (hinv.isRoot _).mpr (hinv.root_self k)
          obtain ⟨hd1, hc1⟩ := hroot1 hpp
          have heq : d.rank (d.parent k) = d.rank r := by rw [hpr]
          rw [hd1] at hpot
          omega
        · have hlt2 : d.rank (d.parent k) < d.rank r := by
            have hle := (dsu_rank_le_root hinv (d.parent k)).1
            rw [hinv.root_parent k, ← hr] at hle
            rcases eq_or_lt_of_le hle with heq | hlt2
            · exfalso; apply hpr
              have heq' : d.rank (d.parent k) =
                  d.rank (rootOf (d.parent k)) := by
                rw [hinv.root_parent k, ← hr]; exact heq
              have hroot : rootOf (d.parent k) = d.parent k :=
                (hinv.isRoot _).mp ((dsu_rank_le_root hinv (d.parent k)).2 heq')
              rw [hinv.root_parent k, ← hr] at hroot
              exact hroot.symm
            · exact hlt2
          have hrle : d.rank r ≤ Nat.log2 m := hinv.rank_le r
          omega
      have hpar_out : ∀ v, d.rank v < d.rank k →
          d'.parent v = d.parent v := by
        intro v hv
        have hvk : v ≠ k := by rintro rfl; exact lt_irrefl _ hv
        rw [hpar', ite_eq_right hvk]
        exact hpar1 v (lt_trans hv hlt)
      exact ⟨hinv', hr, hcost, fun h => (hpk h).elim, hpar_out,
        hrank', hmx1, hsz1⟩

/-- find（对外）：返回（新状态，成本，分量最大下标 = 最小非空块 ≥ k）。 -/
def dsu_find {m : ℕ} (d : Dsu m) (k : Fin m) : Dsu m × ℕ × ℕ :=
  let res := dsu_findAux (Nat.log2 m + 1) d k
  (res.1, res.2.1, (res.1.mx res.2.2).val)

/-- find 对外规格：不变量保持、返回后继下标、成本 + 新势 ≤ 旧势 + 2。 -/
theorem dsu_find_spec {m : ℕ} {d : Dsu m} {E : Finset (Fin m)}
    (hinv : dsu_inv d E) (k : Fin m) :
    dsu_inv (dsu_find d k).1 E ∧
    k.val ≤ (dsu_find d k).2.2 ∧
    (dsu_find d k).2.2 < m ∧
    (∀ h : (dsu_find d k).2.2 < m, (⟨(dsu_find d k).2.2, h⟩ : Fin m) ∉ E) ∧
    (∀ j : Fin m, k.val ≤ j.val → j.val < (dsu_find d k).2.2 → j ∈ E) ∧
    (dsu_find d k).2.1 + dsu_pot (dsu_find d k).1 ≤ dsu_pot d + 2 := by
  obtain ⟨rootOf, hinv⟩ := hinv
  obtain ⟨d1, c1, r, hres⟩ :
      ∃ d1 c1 r, dsu_findAux (Nat.log2 m + 1) d k = (d1, c1, r) :=
    ⟨_, _, _, rfl⟩
  have h := dsu_findAux_spec (Nat.log2 m + 1) d k hinv (by omega)
  rw [hres] at h
  obtain ⟨hinv1, hr, hcost, -, -, -, hmx1, -⟩ := h
  dsimp only at hinv1 hr hcost hmx1
  have hfind : dsu_find d k = (d1, c1, (d1.mx r).val) := by
    simp [dsu_find, hres]
  rw [hfind]
  have hmx : d1.mx r = d.mx (rootOf k) := by rw [hmx1, hr]
  obtain ⟨h1, h2, h3⟩ := hinv.mx_succ k
  refine ⟨⟨rootOf, hinv1⟩, ?_, ?_, ?_, ?_, hcost⟩
  · rw [hmx]; exact h1
  · rw [hmx]; exact (d.mx (rootOf k)).isLt
  · intro h
    have he : (⟨(d1.mx r).val, h⟩ : Fin m) = d.mx (rootOf k) := by
      apply Fin.ext
      show (d1.mx r).val = (d.mx (rootOf k)).val
      rw [hmx]
    rw [he]; exact h2
  · intro j hj1 hj2
    rw [hmx] at hj2
    exact h3 j hj1 hj2

/-- 把根 `l` 挂到根 `w` 下：更新 `parent l`，`w` 处写新 `mx / sz`，
`bump` 时 `rank w` 加一（等秩合并）。 -/
def dsu_attach {m : ℕ} (d : Dsu m) (w l : Fin m) (newMx : Fin m)
    (newSz : ℕ) (bump : Bool) : Dsu m :=
  ⟨Function.update d.parent l w,
   if bump then Function.update d.rank w (d.rank w + 1) else d.rank,
   Function.update d.mx w newMx,
   Function.update d.sz w newSz⟩

/-- 合并核心：`a = rootOf k`、`b = rootOf (k+1)`、`k ∉ E` 时，
把 `{a, b}` 两分量按 `{w, l} = {a, b}` 挂接（秩条件 `hrank`，
等秩才 `bump`），新不变量对 `insert k E` 成立。
要点：旧 `a` 分量 `mx = k`，`b` 分量 `mx` 是新的最小非空；
其余分量靠 `mx_mem` 知其 `mx ≠ k`、后继不变。 -/
lemma dsu_attach_inv {m : ℕ} {d : Dsu m} {rootOf : Fin m → Fin m}
    {E : Finset (Fin m)} (hinv : DsuInv d rootOf E)
    {k : Fin m} (hk1 : k.val + 1 < m) (hk : k ∉ E)
    {a b w l : Fin m} {bump : Bool}
    (ha : a = rootOf k) (hb : b = rootOf ⟨k.val + 1, hk1⟩)
    (hw : w = a ∨ w = b) (hl : l = a ∨ l = b) (hwl : w ≠ l)
    (hrank : d.rank l < if bump then d.rank w + 1 else d.rank w)
    (hbump : bump = true → d.rank a = d.rank b) :
    DsuInv (dsu_attach d w l (d.mx b) (d.sz a + d.sz b) bump)
      (fun v => if rootOf v = a ∨ rootOf v = b then w else rootOf v)
      (insert k E) := by
  have ha_root : rootOf a = a := by rw [ha]; exact hinv.root_self k
  have hb_root : rootOf b = b := by rw [hb]; exact hinv.root_self _
  have hw_root : rootOf w = w := by
    rcases hw with rfl | rfl <;> assumption
  have hl_root : rootOf l = l := by
    rcases hl with rfl | rfl <;> assumption
  have hpar_w : d.parent w = w := (hinv.isRoot w).mpr hw_root
  obtain ⟨ha1, -, ha3⟩ := hinv.mx_succ k
  rw [← ha] at ha1 ha3
  have hmxa : d.mx a = k := by
    apply Fin.ext
    by_contra hne
    exact hk (ha3 k le_rfl (lt_of_le_of_ne ha1 (fun h => hne h.symm)))
  obtain ⟨hb1, hb2, hb3⟩ := hinv.mx_succ ⟨k.val + 1, hk1⟩
  rw [← hb] at hb1 hb2 hb3
  have hb1' : k.val + 1 ≤ (d.mx b).val := hb1
  have hb3' : ∀ j : Fin m, k.val + 1 ≤ j.val →
      j.val < (d.mx b).val → j ∈ E := hb3
  have hab : a ≠ b := by
    rintro rfl
    rw [hmxa] at hb1'
    omega
  have hother : (w = a ∧ l = b) ∨ (w = b ∧ l = a) := by
    rcases hw with rfl | rfl <;> rcases hl with rfl | rfl
    · exact absurd rfl hwl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hwl
  have hcardA : d.sz a =
      (Finset.univ.filter fun v => rootOf v = a).card :=
    hinv.sz_root a ha_root
  have hcardB : d.sz b =
      (Finset.univ.filter fun v => rootOf v = b).card :=
    hinv.sz_root b hb_root
  have hdisj : Disjoint (Finset.univ.filter fun v => rootOf v = a)
      (Finset.univ.filter fun v => rootOf v = b) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hab (hv1.symm.trans hv2)
  have hsz_le : d.sz a + d.sz b ≤ m := by
    rw [hcardA, hcardB, ← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hpow_bump : bump = true → 2 ^ (d.rank w + 1) ≤ d.sz a + d.sz b := by
    intro hbump'
    have heq := hbump hbump'
    have hwrank : d.rank w = d.rank a := by
      rcases hw with rfl | rfl
      · rfl
      · exact heq.symm
    have hpa := hinv.pow_le_sz a ha_root
    have hpb := hinv.pow_le_sz b hb_root
    rw [← heq] at hpb
    rw [hwrank, pow_succ]
    omega
  have hrank'_le : (if bump then d.rank w + 1 else d.rank w) ≤
      Nat.log2 m := by
    by_cases hbump' : bump = true
    · rw [ite_eq_left hbump']
      have h2 := hpow_bump hbump'
      have hm : 0 < m := by omega
      exact (Nat.le_log2 hm.ne').mpr (le_trans h2 hsz_le)
    · rw [ite_eq_right hbump']
      exact hinv.rank_le w
  have hpar : ∀ v, (dsu_attach d w l (d.mx b) (d.sz a + d.sz b) bump).parent v =
      if v = l then w else d.parent v := by
    intro v; simp [dsu_attach, Function.update_apply]
  have hrank' : ∀ v, (dsu_attach d w l (d.mx b) (d.sz a + d.sz b) bump).rank v =
      if bump = true ∧ v = w then d.rank w + 1 else d.rank v := by
    intro v
    by_cases hb' : bump = true <;> by_cases hv : v = w <;>
      simp [dsu_attach, hb', hv]
  have hmx' : ∀ v, (dsu_attach d w l (d.mx b) (d.sz a + d.sz b) bump).mx v =
      if v = w then d.mx b else d.mx v := by
    intro v; simp [dsu_attach, Function.update_apply]
  have hsz' : ∀ v, (dsu_attach d w l (d.mx b) (d.sz a + d.sz b) bump).sz v =
      if v = w then d.sz a + d.sz b else d.sz v := by
    intro v; simp [dsu_attach, Function.update_apply]
  have hclass : ∀ r, (if rootOf r = a ∨ rootOf r = b then w else rootOf r) = r →
      r = w ∨ (rootOf r = r ∧ r ≠ w ∧ r ≠ a ∧ r ≠ b) := by
    intro r hr
    by_cases h : rootOf r = a ∨ rootOf r = b
    · rw [ite_eq_left h] at hr; exact Or.inl hr.symm
    · rw [ite_eq_right h] at hr
      refine Or.inr ⟨hr, ?_, ?_, ?_⟩
      · rintro rfl; exact h (by rw [hw_root]; exact hw)
      · rintro rfl; exact h (Or.inl hr)
      · rintro rfl; exact h (Or.inr hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases h : rootOf v = a ∨ rootOf v = b
    · have hw' : rootOf w = a ∨ rootOf w = b := by rw [hw_root]; exact hw
      simp [h, hw']
    · simp [h, hinv.root_self v]
  · intro v
    by_cases hv : v = l
    · rw [hpar, ite_eq_left hv]
      have hw' : rootOf w = a ∨ rootOf w = b := by rw [hw_root]; exact hw
      have hv' : rootOf v = a ∨ rootOf v = b := by
        rw [hv, hl_root]; exact hl
      simp [hw', hv']
    · rw [hpar, ite_eq_right hv]
      by_cases h : rootOf v = a ∨ rootOf v = b
      · have hp : rootOf (d.parent v) = a ∨ rootOf (d.parent v) = b := by
          rw [hinv.root_parent v]; exact h
        simp [h, hp]
      · have hp : ¬ (rootOf (d.parent v) = a ∨ rootOf (d.parent v) = b) := by
          rw [hinv.root_parent v]; exact h
        simp [h, hinv.root_parent v]
  · intro v
    by_cases hv : v = l
    · rw [hpar, ite_eq_left hv]
      have hv' : rootOf v = a ∨ rootOf v = b := by
        rw [hv, hl_root]; exact hl
      simp [hv']
    · by_cases hv2 : v = w
      · rw [hpar, ite_eq_right hv, hv2, hpar_w]
        have hw' : rootOf w = a ∨ rootOf w = b := by rw [hw_root]; exact hw
        simp [hw']
      · rw [hpar, ite_eq_right hv]
        by_cases h : rootOf v = a ∨ rootOf v = b
        · have h1 : d.parent v ≠ v := by
            intro hp
            have hroot : rootOf v = v := (hinv.isRoot v).mp hp
            rcases h with h | h <;> rcases hother with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp_all
          have h2 : w ≠ v := fun hh => hv2 hh.symm
          simp [h, h1, h2]
        · simp [h]; exact hinv.isRoot v
  · intro v hv
    by_cases hvk : v = l
    · rw [hpar, ite_eq_left hvk] at hv ⊢
      rw [hrank' v, hrank' w]
      have hvw : v ≠ w := fun hh => hwl (hvk.symm.trans hh).symm
      have hrv : d.rank v = d.rank l := by rw [hvk]
      by_cases hb' : bump = true
      · rw [ite_eq_left hb'] at hrank
        simp [hb', hvw]; omega
      · rw [ite_eq_right hb'] at hrank
        simp [hb', hvw]; omega
    · rw [hpar, ite_eq_right hvk] at hv ⊢
      have hvw : v ≠ w := by rintro rfl; exact hv hpar_w
      rw [hrank' v, hrank' (d.parent v)]
      have h1 : d.rank v < d.rank (d.parent v) := hinv.rank_lt v hv
      by_cases hb' : bump = true ∧ d.parent v = w
      · simp [hb', hvw]
        have heq : d.rank (d.parent v) = d.rank w := by rw [hb'.2]
        omega
      · simp [hb', hvw]; exact h1
  · intro v
    rw [hrank' v]
    by_cases hb' : bump = true ∧ v = w
    · simp [hb']
      have hle := hrank'_le
      rw [ite_eq_left hb'.1] at hle
      exact hle
    · simp [hb']; exact hinv.rank_le v
  · intro r hr
    rcases hclass r hr with hrw_eq | ⟨hrroot, hrw, hra, hrb⟩
    · rw [hrw_eq, hsz', ite_eq_left rfl]
      have hfilter : (Finset.univ.filter fun v =>
            (if rootOf v = a ∨ rootOf v = b then w else rootOf v) = w) =
          (Finset.univ.filter fun v => rootOf v = a) ∪
          (Finset.univ.filter fun v => rootOf v = b) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · intro hv
          by_cases h : rootOf v = a ∨ rootOf v = b
          · exact h
          · rw [ite_eq_right h] at hv
            exfalso; apply h
            rcases hw with hw | hw
            · exact Or.inl (by rw [hv, hw])
            · exact Or.inr (by rw [hv, hw])
        · intro hv; rw [ite_eq_left hv]
      rw [hfilter, Finset.card_union_of_disjoint hdisj, ← hcardA, ← hcardB]
    · rw [hsz', ite_eq_right hrw]
      have hfilter : (Finset.univ.filter fun v =>
            (if rootOf v = a ∨ rootOf v = b then w else rootOf v) = r) =
          (Finset.univ.filter fun v => rootOf v = r) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          by_cases hv2 : rootOf v = a ∨ rootOf v = b
          · rw [ite_eq_left hv2] at hv
            exact absurd hv.symm hrw
          · rwa [ite_eq_right hv2] at hv
        · intro hv
          have hv2 : ¬ (rootOf v = a ∨ rootOf v = b) := by
            rw [hv]; push Not; exact ⟨hra, hrb⟩
          rw [ite_eq_right hv2, hv]
      rw [hfilter]; exact hinv.sz_root r hrroot
  · intro r hr
    rcases hclass r hr with hrw_eq | ⟨hrroot, hrw, -, -⟩
    · rw [hrw_eq, hsz', ite_eq_left rfl, hrank' w]
      by_cases hb' : bump = true
      · simp [hb']; exact hpow_bump hb'
      · simp [hb']
        have hp := hinv.pow_le_sz w hw_root
        have hszw : d.sz w ≤ d.sz a + d.sz b := by
          rcases hw with rfl | rfl <;> omega
        omega
    · rw [hsz', ite_eq_right hrw, hrank' r]
      simp [hrw]
      exact hinv.pow_le_sz r hrroot
  · intro v
    by_cases h : rootOf v = a ∨ rootOf v = b
    · have hmxb_root : rootOf (d.mx b) = b := by
        have hmem := hinv.mx_mem ⟨k.val + 1, hk1⟩
        rwa [← hb] at hmem
      simp [h, hmx' w, hmxb_root]
    · have hrw : rootOf v ≠ w := by
        intro hh; apply h; rw [hh]; exact hw
      have hmx_root : rootOf (d.mx (rootOf v)) = rootOf v := hinv.mx_mem v
      simp [h, hmx' (rootOf v), hrw, hmx_root]
  · intro v
    by_cases h : rootOf v = a ∨ rootOf v = b
    · rw [ite_eq_left h, hmx' w, ite_eq_left rfl]
      refine ⟨?_, ?_, ?_⟩
      · rcases h with h | h
        · have h1 := (hinv.mx_succ v).1
          rw [h, hmxa] at h1
          omega
        · have h1 := (hinv.mx_succ v).1
          rwa [h] at h1
      · simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hb2⟩
        intro hh; rw [hh] at hb1'; omega
      · intro j hj1 hj2
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [Finset.mem_insert, hjk, false_or]
          rcases h with h | h
          · rcases lt_trichotomy j.val k.val with hlt | heq | hgt
            · exact (hinv.mx_succ v).2.2 j hj1 (by rw [h, hmxa]; exact hlt)
            · exfalso; exact hjk (Fin.ext heq)
            · exact hb3' j (by omega) hj2
          · exact (hinv.mx_succ v).2.2 j hj1 (by rw [h]; exact hj2)
    · have hrw : rootOf v ≠ w := by
        intro hh; apply h; rw [hh]; exact hw
      simp only [ite_eq_right h, hmx' (rootOf v), ite_eq_right hrw]
      obtain ⟨h1, h2, h3⟩ := hinv.mx_succ v
      refine ⟨h1, ?_, fun j hj1 hj2 =>
        Finset.mem_insert_of_mem (h3 j hj1 hj2)⟩
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, h2⟩
      intro hh
      have hmx_root := hinv.mx_mem v
      rw [hh, ← ha] at hmx_root
      exact h (Or.inl hmx_root.symm)

/-- 挂接不增势：`l` 项父秩不降，其余项父秩只升（`bump` 时）。 -/
lemma dsu_attach_pot_le {m : ℕ} {d : Dsu m} {w l : Fin m} {newMx : Fin m}
    {newSz : ℕ} {bump : Bool}
    (hpar_l : d.parent l = l)
    (hrank : d.rank l ≤ if bump then d.rank w + 1 else d.rank w) :
    dsu_pot (dsu_attach d w l newMx newSz bump) ≤ dsu_pot d := by
  have hpar : ∀ v, (dsu_attach d w l newMx newSz bump).parent v =
      if v = l then w else d.parent v := by
    intro v; simp [dsu_attach, Function.update_apply]
  have hrank' : ∀ x, (dsu_attach d w l newMx newSz bump).rank x =
      if bump = true ∧ x = w then d.rank w + 1 else d.rank x := by
    intro x
    by_cases hb : bump = true <;> by_cases hx : x = w <;>
      simp [dsu_attach, hb, hx]
  unfold dsu_pot
  apply Finset.sum_le_sum
  intro v _
  rw [hpar]
  by_cases hv : v = l
  · subst hv
    rw [ite_eq_left rfl, hrank' w, hpar_l]
    by_cases hb : bump = true <;> simp [hb] at hrank ⊢ <;> omega
  · rw [ite_eq_right hv, hrank' (d.parent v)]
    by_cases hb : bump = true ∧ d.parent v = w
    · simp [hb]
      have heq : d.rank (d.parent v) = d.rank w := by rw [hb.2]
      omega
    · simp [hb]

/-- 按秩合并两根 `a`（`k` 的分量）与 `b`（`k+1` 的分量），
新 `mx` 取 `mx b`，新 `sz` 取和，等秩时新根秩加一。 -/
def dsu_merge {m : ℕ} (d : Dsu m) (a b : Fin m) : Dsu m :=
  if d.rank a < d.rank b then
    dsu_attach d b a (d.mx b) (d.sz a + d.sz b) false
  else if d.rank b < d.rank a then
    dsu_attach d a b (d.mx b) (d.sz a + d.sz b) false
  else
    dsu_attach d a b (d.mx b) (d.sz a + d.sz b) true

/-- 合并规格：新不变量对 `insert k E`，势不增。 -/
lemma dsu_merge_spec {m : ℕ} {d : Dsu m} {rootOf : Fin m → Fin m}
    {E : Finset (Fin m)} (hinv : DsuInv d rootOf E)
    {k : Fin m} (hk1 : k.val + 1 < m) (hk : k ∉ E)
    {a b : Fin m} (ha : a = rootOf k) (hb : b = rootOf ⟨k.val + 1, hk1⟩)
    (hab : a ≠ b) :
    dsu_inv (dsu_merge d a b) (insert k E) ∧
    dsu_pot (dsu_merge d a b) ≤ dsu_pot d := by
  have hpar_a : d.parent a = a :=
    (hinv.isRoot a).mpr (by rw [ha]; exact hinv.root_self k)
  have hpar_b : d.parent b = b :=
    (hinv.isRoot b).mpr (by rw [hb]; exact hinv.root_self _)
  by_cases hlt : d.rank a < d.rank b
  · simp only [dsu_merge, ite_eq_left hlt]
    exact ⟨⟨_, dsu_attach_inv hinv hk1 hk ha hb (Or.inr rfl) (Or.inl rfl)
        (Ne.symm hab) hlt (fun h => absurd h (by decide))⟩,
      dsu_attach_pot_le hpar_a hlt.le⟩
  · by_cases hlt2 : d.rank b < d.rank a
    · simp only [dsu_merge, ite_eq_right hlt, ite_eq_left hlt2]
      exact ⟨⟨_, dsu_attach_inv hinv hk1 hk ha hb (Or.inl rfl) (Or.inr rfl)
          hab hlt2 (fun h => absurd h (by decide))⟩,
        dsu_attach_pot_le hpar_b hlt2.le⟩
    · have heq : d.rank a = d.rank b := by omega
      simp only [dsu_merge, ite_eq_right hlt, ite_eq_right hlt2]
      refine ⟨⟨_, dsu_attach_inv hinv hk1 hk ha hb (Or.inl rfl) (Or.inr rfl)
          hab ?_ (fun _ => heq)⟩, dsu_attach_pot_le hpar_b ?_⟩
      · show d.rank b < d.rank a + 1; omega
      · show d.rank b ≤ d.rank a + 1; omega

/-- 声明块 `k` 为空：find `k` 与 `k+1` 的根后按秩合并。
成本 = 两次 find 成本 + 4（合并簿记）。`k ∉ E` 是规格假设
（`E` 为 ghost，不进定义）。 -/
def dsu_union_empty {m : ℕ} (d : Dsu m) (k : Fin m)
    (hk1 : k.val + 1 < m) : Dsu m × ℕ :=
  let res1 := dsu_findAux (Nat.log2 m + 1) d k
  let res2 := dsu_findAux (Nat.log2 m + 1) res1.1 ⟨k.val + 1, hk1⟩
  (dsu_merge res2.1 res1.2.2 res2.2.2, res1.2.1 + res2.2.1 + 4)

/-- union 规格：新不变量对 `insert k E`，成本 + 新势 ≤ 旧势 + 8。 -/
theorem dsu_union_empty_spec {m : ℕ} {d : Dsu m} {E : Finset (Fin m)}
    (hinv : dsu_inv d E) {k : Fin m} (hk : k ∉ E)
    (hk1 : k.val + 1 < m) :
    dsu_inv (dsu_union_empty d k hk1).1 (insert k E) ∧
    (dsu_union_empty d k hk1).2 + dsu_pot (dsu_union_empty d k hk1).1 ≤
      dsu_pot d + 8 := by
  obtain ⟨rootOf, hinv⟩ := hinv
  obtain ⟨d1, c1, a, hres1⟩ :
      ∃ d1 c1 a, dsu_findAux (Nat.log2 m + 1) d k = (d1, c1, a) :=
    ⟨_, _, _, rfl⟩
  obtain ⟨d2, c2, b, hres2⟩ :
      ∃ d2 c2 b, dsu_findAux (Nat.log2 m + 1) d1 ⟨k.val + 1, hk1⟩ =
        (d2, c2, b) :=
    ⟨_, _, _, rfl⟩
  have h1 := dsu_findAux_spec (Nat.log2 m + 1) d k hinv (by omega)
  rw [hres1] at h1
  obtain ⟨hinv1, ha, hcost1, -, -, -, -, -⟩ := h1
  dsimp only at hinv1 ha hcost1
  have h2 := dsu_findAux_spec (Nat.log2 m + 1) d1 ⟨k.val + 1, hk1⟩
    hinv1 (by omega)
  rw [hres2] at h2
  obtain ⟨hinv2, hb, hcost2, -, -, -, -, -⟩ := h2
  dsimp only at hinv2 hb hcost2
  have hab : a ≠ b := by
    obtain ⟨ha1, -, ha3⟩ := hinv.mx_succ k
    obtain ⟨hb1, -, -⟩ := hinv.mx_succ ⟨k.val + 1, hk1⟩
    rw [← ha] at ha1 ha3
    rw [← hb] at hb1
    have hmxa : d.mx a = k := by
      apply Fin.ext
      by_contra hne
      exact hk (ha3 k le_rfl (lt_of_le_of_ne ha1 (fun h => hne h.symm)))
    rintro rfl
    rw [hmxa] at hb1
    have hb1' : k.val + 1 ≤ k.val := hb1
    omega
  have hunion : dsu_union_empty d k hk1 = (dsu_merge d2 a b, c1 + c2 + 4) := by
    simp [dsu_union_empty, hres1, hres2]
  rw [hunion]
  obtain ⟨hinv', hpot⟩ := dsu_merge_spec hinv2 hk1 hk ha hb hab
  refine ⟨hinv', ?_⟩
  show c1 + c2 + 4 + dsu_pot (dsu_merge d2 a b) ≤ dsu_pot d + 8
  omega

/-- 操作：find 查询或声明空块 union。 -/
inductive DsuOp (m : ℕ) where
  | find (k : Fin m)
  | union (k : Fin m) (hk1 : k.val + 1 < m)

/-- 单步执行（状态含 `E` 以便跟踪），返回（新状态，成本）。 -/
def dsu_op_step {m : ℕ} (s : Dsu m × Finset (Fin m)) :
    DsuOp m → (Dsu m × Finset (Fin m)) × ℕ
  | .find k =>
      let r := dsu_find s.1 k
      ((r.1, s.2), r.2.1)
  | .union k hk1 =>
      let r := dsu_union_empty s.1 k hk1
      ((r.1, insert k s.2), r.2)

/-- 操作序列合法：每次 union 的块此前未声明空。 -/
def dsu_ops_valid {m : ℕ} : Finset (Fin m) → List (DsuOp m) → Prop
  | _, [] => True
  | E, .find _ :: ops => dsu_ops_valid E ops
  | E, .union k _ :: ops => k ∉ E ∧ dsu_ops_valid (insert k E) ops

/-- 执行操作序列，返回（末状态，总成本）。 -/
def dsu_run {m : ℕ} (s : Dsu m × Finset (Fin m)) :
    List (DsuOp m) → (Dsu m × Finset (Fin m)) × ℕ
  | [] => (s, 0)
  | op :: ops =>
      let r := dsu_op_step s op
      let rest := dsu_run r.1 ops
      (rest.1, r.2 + rest.2)

/-- 摊还总界（原文 §4）：任意合法操作序列总成本 + 末势
≤ 8 · 操作数 + 初始势（单步界望远镜求和）。 -/
theorem dsu_run_spec {m : ℕ} : ∀ (ops : List (DsuOp m)) (d : Dsu m)
    (E : Finset (Fin m)), dsu_inv d E → dsu_ops_valid E ops →
    dsu_inv (dsu_run (d, E) ops).1.1 (dsu_run (d, E) ops).1.2 ∧
    (dsu_run (d, E) ops).2 + dsu_pot (dsu_run (d, E) ops).1.1 ≤
      8 * ops.length + dsu_pot d := by
  intro ops
  induction ops with
  | nil =>
    intro d E hinv _
    exact ⟨hinv, by simp [dsu_run]⟩
  | cons op ops ih =>
    intro d E hinv hvalid
    cases op with
    | find k =>
      obtain ⟨d1, c1, ans, hres⟩ :
          ∃ d1 c1 ans, dsu_find d k = (d1, c1, ans) := ⟨_, _, _, rfl⟩
      have hstep : dsu_run (d, E) (DsuOp.find k :: ops) =
          ((dsu_run (d1, E) ops).1, c1 + (dsu_run (d1, E) ops).2) := by
        simp [dsu_run, dsu_op_step, hres]
      rw [hstep]
      have hfind := dsu_find_spec hinv k
      rw [hres] at hfind
      obtain ⟨hinv1, -, -, -, -, hcost1⟩ := hfind
      dsimp only at hinv1 hcost1
      have hvalid' : dsu_ops_valid E ops := hvalid
      obtain ⟨hinv2, hcost2⟩ := ih d1 E hinv1 hvalid'
      refine ⟨hinv2, ?_⟩
      show c1 + (dsu_run (d1, E) ops).2 +
          dsu_pot (dsu_run (d1, E) ops).1.1 ≤
        8 * (ops.length + 1) + dsu_pot d
      omega
    | union k hk1 =>
      obtain ⟨hk, hvalid'⟩ : k ∉ E ∧ dsu_ops_valid (insert k E) ops :=
        hvalid
      obtain ⟨d1, c1, hres⟩ :
          ∃ d1 c1, dsu_union_empty d k hk1 = (d1, c1) := ⟨_, _, rfl⟩
      have hstep : dsu_run (d, E) (DsuOp.union k hk1 :: ops) =
          ((dsu_run (d1, insert k E) ops).1,
            c1 + (dsu_run (d1, insert k E) ops).2) := by
        simp [dsu_run, dsu_op_step, hres]
      rw [hstep]
      have hunion := dsu_union_empty_spec hinv hk hk1
      rw [hres] at hunion
      obtain ⟨hinv1, hcost1⟩ := hunion
      dsimp only at hinv1 hcost1
      obtain ⟨hinv2, hcost2⟩ := ih d1 (insert k E) hinv1 hvalid'
      refine ⟨hinv2, ?_⟩
      show c1 + (dsu_run (d1, insert k E) ops).2 +
          dsu_pot (dsu_run (d1, insert k E) ops).1.1 ≤
        8 * (ops.length + 1) + dsu_pot d
      omega

/-- 从初始状态出发的总界：总成本 ≤ 8 · 操作数 + m · (log2 m + 1)。 -/
theorem dsu_run_init_spec {m : ℕ} (ops : List (DsuOp m))
    (hvalid : dsu_ops_valid ∅ ops) :
    dsu_inv (dsu_run (dsu_init m, ∅) ops).1.1
        (dsu_run (dsu_init m, ∅) ops).1.2 ∧
    (dsu_run (dsu_init m, ∅) ops).2 ≤
      8 * ops.length + m * (Nat.log2 m + 1) := by
  obtain ⟨hinv, hcost⟩ :=
    dsu_run_spec ops (dsu_init m) ∅ (dsu_init_inv m) hvalid
  refine ⟨hinv, ?_⟩
  rw [dsu_pot_init] at hcost
  omega

end Ta
