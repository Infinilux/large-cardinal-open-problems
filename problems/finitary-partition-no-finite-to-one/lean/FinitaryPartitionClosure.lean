import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# 有限闭包引理（finitary partitions，原文 §2）

原文在 ZF 中证明：若 `fin(A)` Dedekind 有限、存在满射 `p : A → ω`、
且每个 finitary partition 的非单点块之并 power Dedekind 有限，则不存在
finite-to-one 的 `h : [A]² → A`。证明经有限闭包算子 `C`、等价关系
`a ~_s b ↔ C({s,a}) = C({s,b})`、集合 `E_n` 覆盖 `A`，最后得到
单射 `ω → fin(A)` 与 Dedekind 有限性矛盾。

Lean 含选择公理：`A` 无限时 `fin(A)` 必 Dedekind 无限，原文的
Dedekind 有限假设在 Lean 中与前提直接矛盾，照抄即成虚空定理。故按
证明实际用到的强度形式化组合核心：

* 假设 1（`Φ` 迭代稳定）抽为闭包算子 `Fp_Cl` 的存在性：`C` 广延、
  单调、`Φ(C S) = C S`、且为最小闭超集；
* 假设 3 经原文 Theorem 2.4 的推论抽为 `p '' D_s` 有限（`D_s` 为
  `~_s` 非单点类之并）；满射弱化为 `p` 无上界（证明只用此）；
* 结论改为得到单射 `ℕ → Finset A`；在 ZF 中这与假设 1 矛盾，
  即原文引理。

`h` 的 finite-to-one 只用于 `Φ(S)` 有限（`fp_phi_finite`），闭包存在后
核心论证不再需要，故主定理不列此假设（结论更强）。文末给出具体实例
（`A = ℕ`、`h = max`、`p = id`）验证全部假设可实现，非虚空。

未做：§1 引用的 Shen 结果、§3 主定理组装、ZF 无选择性本身。
-/

namespace Fp

variable {A : Type*} [DecidableEq A]

/-- 二元子集 `[A]²` 的元素。 -/
abbrev fp_Pair (A : Type*) := {u : Finset A // u.card = 2}

/-- 原文 `Φ(S) = S ∪ h[[S]²] ∪ ⋃ h⁻¹[S]`（集合版）。 -/
def fp_phi (h : fp_Pair A → A) (S : Finset A) : Set A :=
  ↑S ∪ h '' {u | ↑u.1 ⊆ ↑S} ∪ ⋃ u ∈ h ⁻¹' ↑S, ↑u.1

/-- `h` finite-to-one 时 `Φ(S)` 有限（原文迭代留在 `fin(A)` 内的一步）。 -/
theorem fp_phi_finite {h : fp_Pair A → A}
    (hf : ∀ y, (h ⁻¹' {y}).Finite) (S : Finset A) : (fp_phi h S).Finite := by
  refine (S.finite_toSet.union ?_).union ?_
  · apply Set.Finite.image
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (S.powerset.finite_toSet).subset ?_
    rintro t ⟨u, hu, rfl⟩
    simp only [Finset.coe_powerset]
    exact Finset.coe_subset.mp hu
  · refine Set.Finite.biUnion ?_ fun u _ => u.1.finite_toSet
    have he : h ⁻¹' ↑S = ⋃ y ∈ S, h ⁻¹' {y} := by ext u; simp
    rw [he]
    exact Set.Finite.biUnion S.finite_toSet fun y _ => hf y

/-- 闭包算子：原文 `C(S)` 为 `Φ` 迭代的稳定值、最小有限 `Φ`-闭超集。
此处把其存在性（ZF 中由 `fin(A)` Dedekind 有限保证）列为假设结构。 -/
structure Fp_Cl (h : fp_Pair A → A) where
  /-- 闭包映射。 -/
  C : Finset A → Finset A
  /-- 广延性：`S ⊆ C S`。 -/
  ext : ∀ S, S ⊆ C S
  /-- 单调性。 -/
  mono : Monotone C
  /-- `C S` 是 `Φ`-闭的。 -/
  closed : ∀ S, fp_phi h (C S) = ↑(C S)
  /-- 最小性：含 `S` 的闭集含 `C S`。 -/
  least : ∀ {S U : Finset A}, S ⊆ U → fp_phi h U = ↑U → C S ⊆ U

variable {h : fp_Pair A → A}

/-- 无序对 `{a, b}`（`a ≠ b`）作为 `[A]²` 元素。 -/
def fp_pair {a b : A} (hab : a ≠ b) : fp_Pair A := ⟨{a, b}, Finset.card_pair hab⟩

/-- 闭集对 `h` 前向封闭：`a, b ∈ U` 蕴含 `h({a,b}) ∈ U`。 -/
theorem fp_h_mem {U : Finset A} (hU : fp_phi h U = ↑U)
    {a b : A} (hab : a ≠ b) (ha : a ∈ U) (hb : b ∈ U) : h (fp_pair hab) ∈ U := by
  have hm : h (fp_pair hab) ∈ fp_phi h U := by
    simp only [fp_phi, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    refine Or.inl (Or.inr ⟨fp_pair hab, ?_, rfl⟩)
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  rw [hU] at hm
  exact hm

/-- 闭集对 `h` 逆向封闭：`h({a,b}) ∈ U` 蕴含 `a, b ∈ U`。 -/
theorem fp_mem_of_h_mem {U : Finset A} (hU : fp_phi h U = ↑U)
    {a b : A} (hab : a ≠ b) (hm : h (fp_pair hab) ∈ U) : a ∈ U ∧ b ∈ U := by
  have key : ∀ x ∈ ({a, b} : Finset A), x ∈ U := by
    intro x hx
    have hx' : x ∈ fp_phi h U := by
      simp only [fp_phi, Set.mem_union, Set.mem_iUnion, Set.mem_preimage]
      exact Or.inr ⟨fp_pair hab, hm, Finset.mem_coe.mpr hx⟩
    rw [hU] at hx'
    exact hx'
  exact ⟨key a (by simp), key b (by simp)⟩

/-- `D_s`：`~_s` 非单点类之并，即存在 `b ≠ a` 使 `C({s,b}) = C({s,a})` 的 `a`。
原文中 `~_s` 的类有限、构成 finitary partition；此处只用此刻画。 -/
def fp_D (cl : Fp_Cl h) (s : A) : Set A :=
  {a | ∃ b, b ≠ a ∧ cl.C {s, b} = cl.C {s, a}}

/-- 原文 `E_n = {s | ∀ a, p a ≥ n → s ∈ C({a})}`。 -/
def fp_E (cl : Fp_Cl h) (p : A → ℕ) (n : ℕ) : Set A :=
  {s | ∀ a, n ≤ p a → s ∈ cl.C {a}}

/-- 核心一步（原文 `m_s` 论证）：`p '' D_s` 有限时 `s` 落入某个 `E_m`。
取 `m` 大于 `p s` 与 `p '' D_s` 全部值；`p a ≥ m` 时 `a` 的 `~_s` 类为
单点，而 `b = h({s,a})` 与 `a` 同类（双向闭包包含），故 `b = a`，
再由逆向封闭得 `s ∈ C({a})`。 -/
theorem fp_exists_mem_E (cl : Fp_Cl h) {p : A → ℕ}
    (hD : ∀ s, (p '' fp_D cl s).Finite) (s : A) : ∃ m, s ∈ fp_E cl p m := by
  obtain ⟨m, hms, hmD⟩ : ∃ m, p s < m ∧ ∀ a ∈ fp_D cl s, p a < m := by
    refine ⟨(hD s).toFinset.sup id + p s + 1, by omega, fun a ha => ?_⟩
    have hmem : p a ∈ (hD s).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨a, ha, rfl⟩
    have hle := Finset.le_sup (f := id) hmem
    simp only [id] at hle
    omega
  refine ⟨m, fun a ha => ?_⟩
  have has : s ≠ a := fun e => by rw [← e] at ha; omega
  set b := h (fp_pair has) with hb
  -- 双向包含：`C({s,a}) = C({s,b})`，即 `a ~_s b`
  have hC : cl.C {s, a} = cl.C {s, b} := by
    apply Finset.Subset.antisymm
    · refine cl.least ?_ (cl.closed _)
      refine Finset.insert_subset (cl.ext _ (by simp)) ?_
      rw [Finset.singleton_subset_iff]
      exact (fp_mem_of_h_mem (cl.closed {s, b}) has (by
        rw [hb]; exact cl.ext _ (by simp))).2
    · refine cl.least ?_ (cl.closed _)
      refine Finset.insert_subset (cl.ext _ (by simp)) ?_
      rw [Finset.singleton_subset_iff, hb]
      exact fp_h_mem (cl.closed {s, a}) has (cl.ext _ (by simp)) (cl.ext _ (by simp))
  -- 类为单点迫使 `b = a`
  have hba : b = a := by
    by_contra hne
    have := hmD a ⟨b, hne, hC.symm⟩
    omega
  -- `h({s,a}) = a ∈ C({a})`，逆向封闭给 `s ∈ C({a})`
  exact (fp_mem_of_h_mem (cl.closed {a}) has (by
    rw [← hb, hba]; exact cl.ext _ (by simp))).1

/-- `E_n` 有限：取 `p a ≥ n` 的 `a`（用 `p` 无上界），则 `E_n ⊆ C({a})`。 -/
theorem fp_E_finite (cl : Fp_Cl h) {p : A → ℕ}
    (hp : ∀ n, ∃ a, n ≤ p a) (n : ℕ) : (fp_E cl p n).Finite := by
  obtain ⟨a, ha⟩ := hp n
  exact (cl.C {a}).finite_toSet.subset fun s hs => hs a ha

/-- 主定理（§2 组合核心）：闭包算子存在、`p` 无上界、每 `p '' D_s` 有限、
`A` 无限时，`E_n` 为有限集列覆盖 `A`，必有无穷多个不同项，
给出单射 `ℕ → Finset A`（即 `fin(A)` Dedekind 无限）。 -/
theorem fp_inj_finset [Infinite A] (cl : Fp_Cl h) {p : A → ℕ}
    (hp : ∀ n, ∃ a, n ≤ p a) (hD : ∀ s, (p '' fp_D cl s).Finite) :
    ∃ f : ℕ → Finset A, Function.Injective f := by
  set f : ℕ → Finset A := fun n => (fp_E_finite cl hp n).toFinset with hf
  have hrange : (Set.range f).Infinite := by
    intro hfin
    have hsub : (Set.univ : Set A) ⊆ ⋃ t ∈ Set.range f, ↑t := by
      intro s _
      obtain ⟨m, hm⟩ := fp_exists_mem_E cl hD s
      refine Set.mem_biUnion ⟨m, rfl⟩ ?_
      simp only [hf, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact hm
    exact Set.infinite_univ ((hfin.biUnion fun t _ => t.finite_toSet).subset hsub)
  set e := Set.Infinite.natEmbedding _ hrange with he
  exact ⟨fun n => (e n).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩

/-! ## 非虚空实例：`A = ℕ`，`h({a,b}) = max a b`，`p = id`

`C S = {0, …, max S}`（`S` 空时为 `∅`）满足闭包算子全部公理，
且 `D_s ⊆ {0, …, s}`，故 `p '' D_s` 有限。 -/

/-- 实例的 `h`：取二元集的最大元。 -/
def fp_ex_h : fp_Pair ℕ → ℕ := fun u => u.1.sup id

/-- 实例的闭包：`S` 非空时取 `range (max S + 1)`。 -/
def fp_ex_C (S : Finset ℕ) : Finset ℕ :=
  if S = ∅ then ∅ else Finset.range (S.sup id + 1)

theorem fp_ex_le {S : Finset ℕ} {x : ℕ} (hx : x ∈ fp_ex_C S) : x ≤ S.sup id := by
  unfold fp_ex_C at hx
  split at hx
  · simp at hx
  · rw [Finset.mem_range] at hx; omega

theorem fp_ex_mem {S : Finset ℕ} (hS : S ≠ ∅) {x : ℕ} (hx : x ≤ S.sup id) :
    x ∈ fp_ex_C S := by
  unfold fp_ex_C
  rw [ite_eq_right hS, Finset.mem_range]
  omega

/-- 实例的闭包算子。 -/
def fp_ex_cl : Fp_Cl fp_ex_h where
  C := fp_ex_C
  ext S a ha := by
    refine fp_ex_mem (fun e => by simp [e] at ha) ?_
    have := Finset.le_sup (f := id) ha
    simpa using this
  mono S T hST x hx := by
    by_cases hS : S = ∅
    · simp [fp_ex_C, hS] at hx
    · refine fp_ex_mem (fun e => hS (Finset.eq_empty_of_forall_notMem
        fun a ha => by have hmem := hST ha; simp [e] at hmem)) ?_
      refine le_trans (fp_ex_le hx) ?_
      exact Finset.sup_le fun b hb => by
        have := Finset.le_sup (f := id) (hST hb)
        simpa using this
  closed S := by
    ext x
    constructor
    · intro hx
      simp only [fp_phi, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_preimage] at hx
      rcases hx with (hx | ⟨u, hu, rfl⟩) | ⟨u, hu, hx⟩
      · exact hx
      · -- `x = max u ≤ max S`，且 `u ⊆ C S` 非空迫使 `S` 非空
        have hne : S ≠ ∅ := by
          rintro rfl
          have hempty : u.1 = ∅ := Finset.subset_empty.mp
            (Finset.coe_subset.mp (by simpa [fp_ex_C] using hu))
          have hcard := u.2
          simp [hempty] at hcard
        refine Finset.mem_coe.mpr (fp_ex_mem hne ?_)
        show u.1.sup id ≤ S.sup id
        exact Finset.sup_le fun b hb =>
          fp_ex_le (Finset.mem_coe.mp (hu (Finset.mem_coe.mpr hb)))
      · -- `x ∈ u`，`max u ∈ C S` 给 `x ≤ max u ≤ max S`
        have hne : S ≠ ∅ := by
          rintro rfl
          simp [fp_ex_C] at hu
        refine Finset.mem_coe.mpr (fp_ex_mem hne ?_)
        refine le_trans ?_ (fp_ex_le (Finset.mem_coe.mp hu))
        have := Finset.le_sup (f := id) hx
        simpa [fp_ex_h] using this
    · intro hx
      simp only [fp_phi, Set.mem_union]
      exact Or.inl (Or.inl hx)
  least {S U} hSU hU x hx := by
    by_cases hS : S = ∅
    · simp [fp_ex_C, hS] at hx
    · -- `M = max S ∈ S ⊆ U`；`x < M` 时 `{x, M}` 的像为 `M`，逆向封闭给 `x ∈ U`
      obtain ⟨M, hM, hmax⟩ := S.exists_max_image id (Finset.nonempty_iff_ne_empty.mpr hS)
      have hsup : S.sup id = M :=
        le_antisymm (Finset.sup_le fun b hb => hmax b hb)
          (by simpa using Finset.le_sup (f := id) hM)
      have hxM : x ≤ M := hsup ▸ fp_ex_le hx
      by_cases hxeq : x = M
      · rw [hxeq]; exact hSU hM
      · have hpair : fp_ex_h (fp_pair (show x ≠ M from hxeq)) = M := by
          simp [fp_ex_h, fp_pair, max_eq_right hxM]
        exact (fp_mem_of_h_mem hU hxeq (by rw [hpair]; exact hSU hM)).1

/-- 实例中 `D_s ⊆ range (s+1)`：`a > s` 时 `C({s,a}) = range (a+1)`，
与之相等的 `C({s,b})` 迫使 `b = a`，故 `a` 的类为单点。 -/
theorem fp_ex_D_subset (s : ℕ) : fp_D fp_ex_cl s ⊆ ↑(Finset.range (s + 1)) := by
  intro a ha
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hgt
  obtain ⟨b, hba, hC⟩ := ha
  have hCa : fp_ex_C {s, a} = Finset.range (a + 1) := by
    unfold fp_ex_C
    rw [ite_eq_right (by simp)]
    congr 1
    simp [Finset.sup_insert, max_eq_right (by omega : s ≤ a)]
  have hCb : fp_ex_C {s, b} = Finset.range (max s b + 1) := by
    unfold fp_ex_C
    rw [ite_eq_right (by simp)]
    congr 1
    simp [Finset.sup_insert]
  have heq : max s b + 1 = a + 1 := by
    have hC' : Finset.range (max s b + 1) = Finset.range (a + 1) := by
      rw [← hCb, ← hCa]
      exact hC
    have := congrArg Finset.card hC'
    simpa using this
  have : b = a := by
    have hmax : max s b = a := by omega
    rcases max_choice s b with h | h <;> omega
  exact hba this

/-- 全部假设可实现：主定理非虚空。 -/
theorem fp_example : ∃ (h : fp_Pair ℕ → ℕ) (cl : Fp_Cl h) (p : ℕ → ℕ),
    (∀ n, ∃ a, n ≤ p a) ∧ ∀ s, (p '' fp_D cl s).Finite :=
  ⟨fp_ex_h, fp_ex_cl, id, fun n => ⟨n, le_rfl⟩,
    fun s => ((Finset.range (s + 1)).finite_toSet.subset (fp_ex_D_subset s)).image id⟩

end Fp
