import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Leibniz 双模的反对称核与两种截断张量积（整题）

原文：adjacent-math/leibniz-bimodule-tensors 两篇纸面证明
（Feldvoss–Wagemann, arXiv:2411.01044, Prop. 3.7 后讨论、Remark 4.1、Remark 4.3）。

整题覆盖范围，原文全部结论：
1. 弱双模（只假设 (LLM)、(LML)）的反对称核 `M₀` 在左右作用下不变，
   故为弱子双模（`lbt_anti_invariant`）；右作用像的张成 `M^L` 同样不变
   （原文引用的 Lemma 3.8，`lbt_right_invariant`）。
2. 对角作用使张量积成为弱双模（`lbt_tensor`），不变子空间的商成为弱双模
   （`lbt_quotient`）；`T₀ = M₀⊗N^L + M^L⊗N₀` 不变
   （`lbt_tzero_invariant`），故 `T₀` 截断商是弱双模
   （`lbt_tzero_quotient`），Remark 4.1 的商良定义。
3. 一维交换 Leibniz 代数上两个普通双模的反例：生成元全为零故 `T = 0`，
   而 `M₀ = M^L = N₀ = N^L = im J`、`T₀ = im J ⊗ im J` 一维，
   严格包含 `T ⊊ T₀`，两商维数分别为 4 与 3、互不同构，
   且两模既非对称亦非反对称（`lbt_remark_4_3` 打包全部结论）。
   任意域、任意特征均成立。

弱双模部分实际只用括号的双线性，左 Leibniz 恒等式未用到，与原文一致；
第三条 (MLL) 在弱部分亦未使用。无 sorry、无核心结论留作假设。
-/

namespace Lbt

open scoped TensorProduct

variable {K L M N : Type*} [Field K]
  [AddCommGroup L] [Module K L]
  [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- 弱 Leibniz 双模作用：左作用 `l`、右作用 `r` 与两条弱恒等式
(LLM)、(LML)。括号 `br` 只要求双线性。 -/
structure lbt_Weak (br : L →ₗ[K] L →ₗ[K] L) (M : Type*)
    [AddCommGroup M] [Module K M] where
  l : L →ₗ[K] M →ₗ[K] M
  r : L →ₗ[K] M →ₗ[K] M
  llm : ∀ y x m, l y (l x m) = l (br y x) m + l x (l y m)
  lml : ∀ y x m, l y (r x m) = r (br y x) m + r x (l y m)

variable {br : L →ₗ[K] L →ₗ[K] L} (A : lbt_Weak br M) (B : lbt_Weak br N)

/-- 反对称核 `M₀`：对称作用和 `x·m + m·x` 的张成。 -/
def lbt_anti : Submodule K M :=
  Submodule.span K {m | ∃ x v, m = A.l x v + A.r x v}

/-- 右作用像的张成 `M^L`。 -/
def lbt_right : Submodule K M :=
  Submodule.span K {m | ∃ x v, m = A.r x v}

theorem lbt_anti_gen (x : L) (v : M) : A.l x v + A.r x v ∈ lbt_anti A :=
  Submodule.subset_span ⟨x, v, rfl⟩

theorem lbt_right_gen (x : L) (v : M) : A.r x v ∈ lbt_right A :=
  Submodule.subset_span ⟨x, v, rfl⟩

/-- `M₀` 在左作用下不变：`[ℓ_y, C_x] = C_{yx}`，其中 `C_x = ℓ_x + r_x`。 -/
theorem lbt_anti_left (y : L) {m : M} (hm : m ∈ lbt_anti A) :
    A.l y m ∈ lbt_anti A := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨x, v, rfl⟩ := h
    rw [map_add, A.llm, A.lml]
    have he : A.l (br y x) v + A.l x (A.l y v) +
        (A.r (br y x) v + A.r x (A.l y v)) =
          (A.l (br y x) v + A.r (br y x) v) +
          (A.l x (A.l y v) + A.r x (A.l y v)) := by abel
    rw [he]
    exact (lbt_anti A).add_mem (lbt_anti_gen A _ _) (lbt_anti_gen A _ _)
  | zero => simp
  | add x z _ _ ihx ihz => rw [map_add]; exact (lbt_anti A).add_mem ihx ihz
  | smul c x _ ih => rw [map_smul]; exact (lbt_anti A).smul_mem _ ih

/-- `M₀` 在右作用下不变（原文要害）：`r_y = C_y − ℓ_y`，
`C_y` 的像按定义含于 `M₀`，减去不变的左作用即得。 -/
theorem lbt_anti_right (y : L) {m : M} (hm : m ∈ lbt_anti A) :
    A.r y m ∈ lbt_anti A := by
  have h := (lbt_anti A).sub_mem (lbt_anti_gen A y m) (lbt_anti_left A y hm)
  convert h using 1; abel

/-- Prop. 3.7 后问题的肯定回答：反对称核是弱子双模。 -/
theorem lbt_anti_invariant :
    ∀ y : L, ∀ m ∈ lbt_anti A, A.l y m ∈ lbt_anti A ∧ A.r y m ∈ lbt_anti A :=
  fun y _ hm => ⟨lbt_anti_left A y hm, lbt_anti_right A y hm⟩

/-- `M^L` 在左作用下不变（原文引用的 Lemma 3.8 一半）。 -/
theorem lbt_right_left (y : L) {m : M} (hm : m ∈ lbt_right A) :
    A.l y m ∈ lbt_right A := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨x, v, rfl⟩ := h
    rw [A.lml]
    exact (lbt_right A).add_mem (lbt_right_gen A _ _) (lbt_right_gen A _ _)
  | zero => simp
  | add x z _ _ ihx ihz => rw [map_add]; exact (lbt_right A).add_mem ihx ihz
  | smul c x _ ih => rw [map_smul]; exact (lbt_right A).smul_mem _ ih

/-- `M^L` 在右作用下不变（按定义）。 -/
theorem lbt_right_right (y : L) (m : M) : A.r y m ∈ lbt_right A :=
  lbt_right_gen A y m

/-- `M^L` 是弱子双模。 -/
theorem lbt_right_invariant :
    ∀ y : L, ∀ m ∈ lbt_right A, A.l y m ∈ lbt_right A ∧ A.r y m ∈ lbt_right A :=
  fun y m hm => ⟨lbt_right_left A y hm, lbt_right_right A y m⟩

/-- 纯张量张成的子空间 `P ⊗ Q`（在普通张量积内）。 -/
def lbt_tsub (P : Submodule K M) (Q : Submodule K N) :
    Submodule K (M ⊗[K] N) :=
  Submodule.span K {t | ∃ m ∈ P, ∃ n ∈ Q, t = m ⊗ₜ[K] n}

/-- 对角作用算子 `f ⊗ id + id ⊗ g`。 -/
def lbt_diag (f : M →ₗ[K] M) (g : N →ₗ[K] N) :
    (M ⊗[K] N) →ₗ[K] (M ⊗[K] N) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id g

theorem lbt_diag_tmul (f : M →ₗ[K] M) (g : N →ₗ[K] N) (m : M) (n : N) :
    lbt_diag f g (m ⊗ₜ[K] n) = f m ⊗ₜ[K] n + m ⊗ₜ[K] g n := by
  simp [lbt_diag]

/-- 对角作用在作用参数上线性。 -/
def lbt_diagAct (f : L →ₗ[K] M →ₗ[K] M) (g : L →ₗ[K] N →ₗ[K] N) :
    L →ₗ[K] (M ⊗[K] N) →ₗ[K] (M ⊗[K] N) where
  toFun y := lbt_diag (f y) (g y)
  map_add' y z := by
    simp only [lbt_diag, map_add, TensorProduct.map_add_left,
      TensorProduct.map_add_right]
    abel
  map_smul' c y := by
    simp only [lbt_diag, map_smul, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, RingHom.id_apply, smul_add]

theorem lbt_diagAct_apply (f : L →ₗ[K] M →ₗ[K] M) (g : L →ₗ[K] N →ₗ[K] N)
    (y : L) : lbt_diagAct f g y = lbt_diag (f y) (g y) := rfl

/-- 张量积的对角作用是弱双模作用：纯张量上展开后交叉项相消，
两因子各自的 (LLM)、(LML) 给出结论。 -/
def lbt_tensor : lbt_Weak br (M ⊗[K] N) where
  l := lbt_diagAct A.l B.l
  r := lbt_diagAct A.r B.r
  llm y x t := by
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [lbt_diagAct_apply, map_add, lbt_diag_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      rw [A.llm y x m, B.llm y x n]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
    | add s t ihs iht => simp [map_add, ihs, iht, add_add_add_comm]
  lml y x t := by
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [lbt_diagAct_apply, map_add, lbt_diag_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      rw [A.lml y x m, B.lml y x n]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
    | add s t ihs iht => simp [map_add, ihs, iht, add_add_add_comm]

/-- 不变子空间上的作用下降到商。 -/
def lbt_quotAct (f : L →ₗ[K] M →ₗ[K] M) (P : Submodule K M)
    (h : ∀ y, ∀ m ∈ P, f y m ∈ P) : L →ₗ[K] (M ⧸ P) →ₗ[K] (M ⧸ P) where
  toFun y := P.liftQ ((Submodule.mkQ P).comp (f y)) (by
    intro m hm
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h y m hm)
  map_add' y z := by
    apply LinearMap.ext; intro q
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    simp [map_add]
  map_smul' c y := by
    apply LinearMap.ext; intro q
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    simp [map_smul]

theorem lbt_quotAct_mk (f : L →ₗ[K] M →ₗ[K] M) (P : Submodule K M)
    (h : ∀ y, ∀ m ∈ P, f y m ∈ P) (y : L) (m : M) :
    lbt_quotAct f P h y (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (f y m) := rfl

/-- 不变子空间的商是弱双模。 -/
def lbt_quotient (P : Submodule K M)
    (hl : ∀ y, ∀ m ∈ P, A.l y m ∈ P) (hr : ∀ y, ∀ m ∈ P, A.r y m ∈ P) :
    lbt_Weak br (M ⧸ P) where
  l := lbt_quotAct A.l P hl
  r := lbt_quotAct A.r P hr
  llm y x q := by
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    simp only [Submodule.mkQ_apply, lbt_quotAct_mk, ← Submodule.Quotient.mk_add]
    rw [A.llm]
  lml y x q := by
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    simp only [Submodule.mkQ_apply, lbt_quotAct_mk, ← Submodule.Quotient.mk_add]
    rw [A.lml]

/-- `P ⊗ Q` 在因子分别不变的对角作用下不变。 -/
theorem lbt_tsub_invariant (P : Submodule K M) (Q : Submodule K N)
    (f : M →ₗ[K] M) (g : N →ₗ[K] N)
    (hf : ∀ m ∈ P, f m ∈ P) (hg : ∀ n ∈ Q, g n ∈ Q)
    {t : M ⊗[K] N} (ht : t ∈ lbt_tsub P Q) :
    lbt_diag f g t ∈ lbt_tsub P Q := by
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨m, hm, n, hn, rfl⟩ := h
    rw [lbt_diag_tmul]
    exact (lbt_tsub P Q).add_mem
      (Submodule.subset_span ⟨f m, hf m hm, n, hn, rfl⟩)
      (Submodule.subset_span ⟨m, hm, g n, hg n hn, rfl⟩)
  | zero => simp
  | add x z _ _ ihx ihz => rw [map_add]; exact (lbt_tsub P Q).add_mem ihx ihz
  | smul c x _ ih => rw [map_smul]; exact (lbt_tsub P Q).smul_mem _ ih

/-- 原文的 `T₀ = M₀⊗N^L + M^L⊗N₀`。 -/
def lbt_tzero : Submodule K (M ⊗[K] N) :=
  lbt_tsub (lbt_anti A) (lbt_right B) ⊔ lbt_tsub (lbt_right A) (lbt_anti B)

/-- `T₀` 在对角左右作用下不变：四因子分别由反对称核与 `M^L` 的不变性给出。 -/
theorem lbt_tzero_invariant :
    ∀ y : L, ∀ t ∈ lbt_tzero A B,
      (lbt_tensor A B).l y t ∈ lbt_tzero A B ∧
      (lbt_tensor A B).r y t ∈ lbt_tzero A B := by
  intro y t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ht
  constructor <;> rw [map_add] <;> apply (lbt_tzero A B).add_mem
  · exact Submodule.mem_sup_left (lbt_tsub_invariant _ _ _ _
      (fun _ h => lbt_anti_left A y h) (fun _ h => lbt_right_left B y h) ha)
  · exact Submodule.mem_sup_right (lbt_tsub_invariant _ _ _ _
      (fun _ h => lbt_right_left A y h) (fun _ h => lbt_anti_left B y h) hb)
  · exact Submodule.mem_sup_left (lbt_tsub_invariant _ _ _ _
      (fun _ h => lbt_anti_right A y h) (fun n _ => lbt_right_right B y n) ha)
  · exact Submodule.mem_sup_right (lbt_tsub_invariant _ _ _ _
      (fun m _ => lbt_right_right A y m) (fun _ h => lbt_anti_right B y h) hb)

/-- Remark 4.1 的后果：`T₀` 截断商是弱双模，商良定义。 -/
def lbt_tzero_quotient : lbt_Weak br ((M ⊗[K] N) ⧸ lbt_tzero A B) :=
  lbt_quotient (lbt_tensor A B) (lbt_tzero A B)
    (fun y _ ht => (lbt_tzero_invariant A B y _ ht).1)
    (fun y _ ht => (lbt_tzero_invariant A B y _ ht).2)

/-! ## Remark 4.3 反例：两种截断可以不同

任意域 `K`，一维交换 Leibniz 代数 `L = K`（零括号），
二维空间 `V = K × K` 上秩一算子 `J (a, b) = (b, 0)`，`J² = 0`。
模 `M`：`e·m = 0`、`m·e = Jm`；模 `N`：`e·n = −2Jn`、`n·e = Jn`。 -/

section Counterexample

variable (K : Type*) [Field K]

/-- 二维空间 `V = K × K`。 -/
abbrev lbt_V := K × K

/-- 秩一幂零算子 `J (a, b) = (b, 0)`。 -/
def lbt_J : lbt_V K →ₗ[K] lbt_V K :=
  (LinearMap.inl K K K).comp (LinearMap.snd K K K)

@[simp] theorem lbt_J_apply (v : lbt_V K) : lbt_J K v = (v.2, 0) := rfl

theorem lbt_J_sq (v : lbt_V K) : lbt_J K (lbt_J K v) = 0 := by simp

theorem lbt_J_ne_zero : lbt_J K ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (0, 1)
  simp at this

/-- 一维代数 `L = K` 的零括号；左 Leibniz 恒等式平凡成立。 -/
def lbt_bracket : K →ₗ[K] K →ₗ[K] K := 0

theorem lbt_bracket_leibniz (x y z : K) :
    lbt_bracket K x (lbt_bracket K y z) =
      lbt_bracket K (lbt_bracket K x y) z + lbt_bracket K y (lbt_bracket K x z) := by
  simp [lbt_bracket]

/-- 作用 `x ↦ a·x·J`（双线性延拓）。 -/
def lbt_act (a : K) : K →ₗ[K] lbt_V K →ₗ[K] lbt_V K :=
  LinearMap.toSpanSingleton K (lbt_V K →ₗ[K] lbt_V K) (a • lbt_J K)

@[simp] theorem lbt_act_apply (a x : K) (v : lbt_V K) :
    lbt_act K a x v = (x * a * v.2, 0) := by
  simp [lbt_act, LinearMap.toSpanSingleton, smul_smul, Prod.smul_mk, smul_eq_mul]

/-- 左右作用分别为 `aJ`、`bJ` 的弱双模：一切二重复合是 `J²` 的倍数而为零，
括号为零，故 (LLM)、(LML) 两边皆零。 -/
def lbt_weak (a b : K) : lbt_Weak (lbt_bracket K) (lbt_V K) where
  l := lbt_act K a
  r := lbt_act K b
  llm := by intro y x m; ext <;> simp [lbt_bracket]
  lml := by intro y x m; ext <;> simp [lbt_bracket]

/-- 第三个恒等式 (MLL) 亦成立：两模是普通 Leibniz 双模。 -/
theorem lbt_ordinary (a b : K) (x y : K) (m : lbt_V K) :
    (lbt_weak K a b).r (lbt_bracket K x y) m =
      (lbt_weak K a b).r y ((lbt_weak K a b).r x m) +
      (lbt_weak K a b).l x ((lbt_weak K a b).r y m) := by
  ext <;> simp [lbt_weak, lbt_bracket]

/-- 模 `M`：`e·m = 0`、`m·e = Jm`。 -/
def lbt_M : lbt_Weak (lbt_bracket K) (lbt_V K) := lbt_weak K 0 1

/-- 模 `N`：`e·n = −2Jn`、`n·e = Jn`。 -/
def lbt_N : lbt_Weak (lbt_bracket K) (lbt_V K) := lbt_weak K (-2) 1

/-- 对称双模：`m·x = −x·m`。 -/
def lbt_symmetric (A : lbt_Weak (lbt_bracket K) (lbt_V K)) : Prop :=
  ∀ x m, A.r x m = -A.l x m

/-- 反对称双模：右作用为零。 -/
def lbt_antisymmetric (A : lbt_Weak (lbt_bracket K) (lbt_V K)) : Prop :=
  ∀ x m, A.r x m = 0

/-- 两模既非对称亦非反对称（与 Theorem 4.6 相容的原文断言）。 -/
theorem lbt_neither :
    ¬ lbt_symmetric K (lbt_M K) ∧ ¬ lbt_antisymmetric K (lbt_M K) ∧
    ¬ lbt_symmetric K (lbt_N K) ∧ ¬ lbt_antisymmetric K (lbt_N K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · have := h 1 (0, 1); simp [lbt_M, lbt_weak] at this
  · have := h 1 (0, 1); simp [lbt_M, lbt_weak] at this
  · have := h 1 (0, 1)
    simp only [lbt_N, lbt_weak, lbt_act_apply] at this
    have h1 : (1 : K) = 2 := by
      have := congrArg Prod.fst this; simpa using this
    have : (1 : K) = 0 := by linear_combination -h1
    exact one_ne_zero this
  · have := h 1 (0, 1); simp [lbt_N, lbt_weak] at this

/-- 原文 `T(M,N)` 的生成元。 -/
def lbt_gen (x y : K) (m n : lbt_V K) : lbt_V K ⊗[K] lbt_V K :=
  ((lbt_M K).l x m + (lbt_M K).r x m) ⊗ₜ[K] ((lbt_N K).r y n) +
    ((lbt_M K).r y m) ⊗ₜ[K] ((lbt_N K).l x n + (lbt_N K).r x n)

/-- 生成元全为零：`ab[(Jm)⊗(Jn) + (Jm)⊗(−Jn)] = 0`。 -/
theorem lbt_gen_zero (x y : K) (m n : lbt_V K) : lbt_gen K x y m n = 0 := by
  have hM : (lbt_M K).l x m + (lbt_M K).r x m = x • lbt_J K m := by
    ext <;> simp [lbt_M, lbt_weak, Prod.smul_mk, smul_eq_mul]
  have hN : (lbt_N K).l x n + (lbt_N K).r x n = (-x) • lbt_J K n := by
    ext <;> simp [lbt_N, lbt_weak, Prod.smul_mk, smul_eq_mul]; ring
  have hrM : (lbt_M K).r y m = y • lbt_J K m := by
    ext <;> simp [lbt_M, lbt_weak, Prod.smul_mk, smul_eq_mul]
  have hrN : (lbt_N K).r y n = y • lbt_J K n := by
    ext <;> simp [lbt_N, lbt_weak, Prod.smul_mk, smul_eq_mul]
  rw [lbt_gen, hM, hN, hrM, hrN]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  rw [neg_mul, neg_smul, mul_comm y x, add_neg_cancel]

/-- 弱子双模的稳定性：对角左右作用不变。 -/
def lbt_stable (P : Submodule K (lbt_V K ⊗[K] lbt_V K)) : Prop :=
  ∀ t ∈ P, ∀ x : K,
    (lbt_tensor (lbt_M K) (lbt_N K)).l x t ∈ P ∧
    (lbt_tensor (lbt_M K) (lbt_N K)).r x t ∈ P

/-- `T(M,N)`：含全部生成元的最小弱子双模。 -/
def lbt_T : Submodule K (lbt_V K ⊗[K] lbt_V K) :=
  sInf {P | lbt_stable K P ∧ ∀ x y m n, lbt_gen K x y m n ∈ P}

/-- `T(M,N)` 本身稳定，故其商是弱双模。 -/
theorem lbt_T_stable : lbt_stable K (lbt_T K) := by
  intro t ht x
  rw [lbt_T, Submodule.mem_sInf] at ht
  constructor <;> rw [lbt_T, Submodule.mem_sInf] <;> intro P hP
  · exact (hP.1 t (ht P hP) x).1
  · exact (hP.1 t (ht P hP) x).2

/-- 生成元全零给出 `T(M,N) = 0`。 -/
theorem lbt_T_eq_bot : lbt_T K = ⊥ := by
  apply le_antisymm _ bot_le
  apply sInf_le
  constructor
  · intro t ht x
    have he : t = 0 := by simpa using ht
    simp [he]
  · intro x y m n
    simp [lbt_gen_zero]

/-- `T₀(M,N)`。 -/
def lbt_T0 : Submodule K (lbt_V K ⊗[K] lbt_V K) :=
  lbt_tzero (lbt_M K) (lbt_N K)

/-- `M₀ = M^L = im J`：对称和为 `J`，右作用为 `J`。 -/
theorem lbt_M_anti : lbt_anti (lbt_M K) = LinearMap.range (lbt_J K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    use x • v
    ext <;> simp [lbt_M, lbt_weak, Prod.smul_mk, smul_eq_mul]
  · rintro _ ⟨v, rfl⟩
    have h := lbt_anti_gen (lbt_M K) 1 v
    convert h using 1
    ext <;> simp [lbt_M, lbt_weak]

theorem lbt_M_right : lbt_right (lbt_M K) = LinearMap.range (lbt_J K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    use x • v
    ext <;> simp [lbt_M, lbt_weak, Prod.smul_mk, smul_eq_mul]
  · rintro _ ⟨v, rfl⟩
    have h := lbt_right_gen (lbt_M K) 1 v
    convert h using 1
    ext <;> simp [lbt_M, lbt_weak]

/-- `N₀ = N^L = im J`：对称和为 `−J`（特征 2 亦然），右作用为 `J`。 -/
theorem lbt_N_anti : lbt_anti (lbt_N K) = LinearMap.range (lbt_J K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    use (-x) • v
    ext <;> simp [lbt_N, lbt_weak, Prod.smul_mk, smul_eq_mul] <;> ring
  · rintro _ ⟨v, rfl⟩
    have h := lbt_anti_gen (lbt_N K) (-1) v
    convert h using 1
    ext <;> simp [lbt_N, lbt_weak] <;> ring

theorem lbt_N_right : lbt_right (lbt_N K) = LinearMap.range (lbt_J K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    use x • v
    ext <;> simp [lbt_N, lbt_weak, Prod.smul_mk, smul_eq_mul]
  · rintro _ ⟨v, rfl⟩
    have h := lbt_right_gen (lbt_N K) 1 v
    convert h using 1
    ext <;> simp [lbt_N, lbt_weak]

/-- `im J` 是 `e₁ = (1,0)` 张成的一维空间。 -/
theorem lbt_range_J : LinearMap.range (lbt_J K) = K ∙ (1, 0) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨v.2, by ext <;> simp [Prod.smul_mk, smul_eq_mul]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨(0, 1), by simp⟩

/-- 见证元 `e₁ ⊗ e₁ ≠ 0`。 -/
theorem lbt_witness_ne : ((1, 0) : lbt_V K) ⊗ₜ[K] ((1, 0) : lbt_V K) ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.map (LinearMap.fst K K K)
    (LinearMap.fst K K K)) h
  have hh := congrArg (TensorProduct.lid K K) he
  simp [TensorProduct.map_tmul] at hh

/-- `T₀ = im J ⊗ im J = span {e₁ ⊗ e₁}`。 -/
theorem lbt_T0_eq_span :
    lbt_T0 K = K ∙ (((1, 0) : lbt_V K) ⊗ₜ[K] ((1, 0) : lbt_V K)) := by
  have hsub : lbt_tsub (LinearMap.range (lbt_J K)) (LinearMap.range (lbt_J K)) =
      K ∙ (((1, 0) : lbt_V K) ⊗ₜ[K] ((1, 0) : lbt_V K)) := by
    rw [lbt_range_J]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨m, hm, n, hn, rfl⟩
      rw [Submodule.mem_span_singleton] at hm hn
      obtain ⟨a, rfl⟩ := hm
      obtain ⟨b, rfl⟩ := hn
      refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
      exact (TensorProduct.smul_tmul_smul a b _ _).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span
        ⟨(1, 0), Submodule.mem_span_singleton_self _, (1, 0),
          Submodule.mem_span_singleton_self _, rfl⟩
  rw [lbt_T0, lbt_tzero, lbt_M_anti, lbt_N_right, lbt_M_right, lbt_N_anti,
    hsub, sup_idem]

/-- `T₀` 一维、非零（含特征 2）。 -/
theorem lbt_T0_finrank : Module.finrank K (lbt_T0 K) = 1 := by
  rw [lbt_T0_eq_span]
  exact finrank_span_singleton (lbt_witness_ne K)

/-- 严格包含 `T ⊊ T₀`。 -/
theorem lbt_strict : lbt_T K < lbt_T0 K := by
  rw [lbt_T_eq_bot]
  exact bot_lt_iff_ne_bot.mpr (fun h => by
    have hf := lbt_T0_finrank K
    rw [h, finrank_bot] at hf
    exact one_ne_zero hf.symm)

/-- 两商维数分别为 4 与 3。 -/
theorem lbt_quotient_finranks :
    Module.finrank K ((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T K) = 4 ∧
    Module.finrank K ((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T0 K) = 3 := by
  have hdim : Module.finrank K (lbt_V K ⊗[K] lbt_V K) = 4 := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod]
    simp
  have h1 := (lbt_T K).finrank_quotient_add_finrank
  have h2 := (lbt_T0 K).finrank_quotient_add_finrank
  have hT : Module.finrank K (lbt_T K) = 0 := by
    rw [lbt_T_eq_bot, finrank_bot]
  rw [hT] at h1
  rw [lbt_T0_finrank] at h2
  omega

/-- Remark 4.3 的否定回答（打包）：普通双模、严格包含、商维数 4 与 3
故不同构、两模既非对称亦非反对称，任意域任意特征。 -/
theorem lbt_remark_4_3 :
    lbt_T K < lbt_T0 K ∧
    Module.finrank K ((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T K) = 4 ∧
    Module.finrank K ((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T0 K) = 3 ∧
    ¬ Nonempty (((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T K) ≃ₗ[K]
      ((lbt_V K ⊗[K] lbt_V K) ⧸ lbt_T0 K)) ∧
    ¬ lbt_symmetric K (lbt_M K) ∧ ¬ lbt_antisymmetric K (lbt_M K) ∧
    ¬ lbt_symmetric K (lbt_N K) ∧ ¬ lbt_antisymmetric K (lbt_N K) := by
  obtain ⟨h4, h3⟩ := lbt_quotient_finranks K
  refine ⟨lbt_strict K, h4, h3, ?_, lbt_neither K⟩
  rintro ⟨e⟩
  have h := LinearEquiv.finrank_eq e
  rw [h4, h3] at h
  exact absurd h (by norm_num)

end Counterexample

end Lbt
