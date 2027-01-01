/-
形式化范围：原文 §1 直线分解（整题四文件之一）。V 为自由 F₃-空间（生成元为序列 v ∈ F₃^ω）
模坐标wise多线性关系，即代数无限张量积；X = {1,-1}^ω，E₀ 为终究相等，
Q = X/E₀，直线 L_q = {0, t_x, -t_x}（x ∈ q）。
完全按原文路线：隔离函数 f_x 坐标wise线性、下降为泛函 φ_x，φ_x(t_x) = 1
而在别的线上为零；有限次标量提取给出公式 (1) t_y = (-1)^{|{i : x_i ≠ y_i}|} t_x；
由此 L_q 一维非零、诸线独立且张成 V，即内直和分解 V = ⨁_{q ∈ Q} L_q (2)
（以 iSupIndep 加上确界为 ⊤ 陈述，与 DirectSum.IsInternal 等价，
后者需 Q 上 DecidableEq 的经典实例，故不用）。
f_x 原文乘积公式 ∏_{i : v_i ≠ x_i} v_i/x_i 在 F₃ 中每因子为 ±1，
化为 (-1)^{|{i : x_i ≠ v_i}|}，此处直接以此定义。
§2 典范伴随线、§3 基的构造、§4 Baire 类障碍见 TensorBasisMain，
附录任意有限域推广见 TensorFiniteField + TensorFiniteFieldAppendix，
四文件合为整题完整形式化。
ZF 中的无选择性（Lean 含选择公理，只形式化论证本身；L_q 以 span{t_x}
经商提升定义、不选代表元。cft_f、cft_phi 标 noncomputable 仅因
E₀ 有限性与全称非零条件在 Lean 中不可判定，ZF 中该定义无需选择；
cft_V 的两个实例仅转出商的实例，因 Finsupp 实例本身 noncomputable 而标记）。
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

namespace Cft

/-- 序列集 F^ω，F = F₃ -/
abbrev cft_Seq : Type := ℕ → ZMod 3

/-- 坐标wise多线性关系集：固定其余坐标，第 i 坐标的加性与齐性 -/
def cft_relSet : Set (cft_Seq →₀ ZMod 3) :=
  {u | ∃ v i a b, u = Finsupp.single (Function.update v i (a + b)) 1
      - Finsupp.single (Function.update v i a) 1
      - Finsupp.single (Function.update v i b) 1}
  ∪ {u | ∃ v i c a, u = Finsupp.single (Function.update v i (c * a)) 1
      - c • Finsupp.single (Function.update v i a) 1}

/-- 关系子空间 -/
noncomputable def cft_rel : Submodule (ZMod 3) (cft_Seq →₀ ZMod 3) := Submodule.span _ cft_relSet

/-- 代数无限张量积 V。取为 def 并转出商的实例，
使各处合成的 Module 实例一致（abbrev 时实例 defeq 展开打转）。 -/
def cft_V : Type := (cft_Seq →₀ ZMod 3) ⧸ cft_rel

noncomputable instance : AddCommGroup cft_V :=
  inferInstanceAs (AddCommGroup ((cft_Seq →₀ ZMod 3) ⧸ cft_rel))

noncomputable instance : Module (ZMod 3) cft_V :=
  inferInstanceAs (Module (ZMod 3) ((cft_Seq →₀ ZMod 3) ⧸ cft_rel))

/-- 简单张量 t_v -/
noncomputable def cft_t (v : cft_Seq) : cft_V := cft_rel.mkQ (Finsupp.single v 1)

/-- 第 i 坐标加性 -/
theorem cft_t_update_add (v : cft_Seq) (i : ℕ) (a b : ZMod 3) :
    cft_t (Function.update v i (a + b))
      = cft_t (Function.update v i a) + cft_t (Function.update v i b) := by
  have h : (Finsupp.single (Function.update v i (a + b)) 1
      - Finsupp.single (Function.update v i a) 1
      - Finsupp.single (Function.update v i b) 1) ∈ cft_rel :=
    Submodule.subset_span (Or.inl ⟨v, i, a, b, rfl⟩)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sub] at h
  have h2 := sub_eq_zero.mp h
  rw [sub_eq_iff_eq_add] at h2
  exact h2.trans (add_comm _ _)

/-- 第 i 坐标齐性：标量提取 -/
theorem cft_t_update_smul (v : cft_Seq) (i : ℕ) (c a : ZMod 3) :
    cft_t (Function.update v i (c * a)) = c • cft_t (Function.update v i a) := by
  have h : (Finsupp.single (Function.update v i (c * a)) 1
      - c • Finsupp.single (Function.update v i a) 1) ∈ cft_rel :=
    Submodule.subset_span (Or.inr ⟨v, i, c, a, rfl⟩)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul] at h
  exact sub_eq_zero.mp h

/-- 有零坐标的简单张量为零（标量 0 提取） -/
theorem cft_t_eq_zero_of {v : cft_Seq} {i : ℕ} (h : v i = 0) : cft_t v = 0 := by
  have hv : v = Function.update v i (0 * v i) := by
    funext j
    simp only [Function.update_apply]
    split_ifs with hj
    · subst hj; simp [h]
    · rfl
  rw [hv, cft_t_update_smul, zero_smul]

/-- 翻转一个坐标变号 -/
theorem cft_t_update_neg (v : cft_Seq) (i : ℕ) :
    cft_t (Function.update v i (-v i)) = -cft_t v := by
  have hv : Function.update v i (-v i) = Function.update v i ((-1) * v i) := by simp
  rw [hv, cft_t_update_smul, Function.update_eq_self]
  simp [neg_smul]

/-- 翻转有限集 s 中全部坐标：乘 (-1)^{|s|} -/
theorem cft_t_flip (x : cft_Seq) (s : Finset ℕ) :
    cft_t (fun i => if i ∈ s then -x i else x i) = (-1 : ZMod 3) ^ s.card • cft_t x := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    have hfun : (fun j => if j ∈ insert i s then -x j else x j)
        = Function.update (fun j => if j ∈ s then -x j else x j) i
            (-(fun j => if j ∈ s then -x j else x j) i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self, hi]
      · simp [hj]
    rw [hfun, cft_t_update_neg, ih, mul_smul]
    simp [neg_smul, smul_neg]

/-- 终究相等 E₀ -/
abbrev cft_E0 (x y : cft_Seq) : Prop := {i | x i ≠ y i}.Finite

theorem cft_E0_refl (x : cft_Seq) : cft_E0 x x := by
  show {i | x i ≠ x i}.Finite
  simp

theorem cft_E0_symm {x y : cft_Seq} (h : cft_E0 x y) : cft_E0 y x := by
  have hs : {i | y i ≠ x i} = {i | x i ≠ y i} := by ext i; simp [ne_comm]
  show {i | y i ≠ x i}.Finite
  rw [hs]; exact h

theorem cft_E0_trans {x y z : cft_Seq} (hxy : cft_E0 x y) (hyz : cft_E0 y z) :
    cft_E0 x z := by
  apply Set.Finite.subset (hxy.union hyz)
  intro i hi
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hi ⊢
  by_cases h : x i = y i
  · right; rw [← h]; exact hi
  · left; exact h

/-- 非零序列集 X = {1,-1}^ω -/
abbrev cft_X : Type := {x : cft_Seq // ∀ i, x i ≠ 0}

/-- X 上的 E₀ 等价关系 -/
def cft_setoid : Setoid cft_X where
  r x y := cft_E0 x.1 y.1
  iseqv :=
    { refl := fun x => cft_E0_refl x.1
      symm := fun h => cft_E0_symm h
      trans := fun hxy hyz => cft_E0_trans hxy hyz }

/-- 商集 Q = X/E₀ -/
abbrev cft_Q : Type := Quotient cft_setoid

/-- 商映射 X → Q -/
abbrev cft_mk (x : cft_X) : cft_Q := Quotient.mk (s := cft_setoid) x

/-- 原文公式 (1)：x, y ∈ X 且 x E₀ y 时有限次标量提取给出符号 -/
theorem cft_t_eq_pow_neg {x y : cft_Seq} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (h : cft_E0 x y) :
    cft_t y = (-1 : ZMod 3) ^ {i | x i ≠ y i}.ncard • cft_t x := by
  have hy' : y = fun i => if i ∈ h.toFinset then -x i else x i := by
    funext i
    by_cases hi : x i = y i
    · have hni : i ∉ h.toFinset := by simp [hi]
      simp [hni, hi]
    · have hmi : i ∈ h.toFinset := by simp [hi]
      simp only [hmi, if_true]
      have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → b = -a := by decide
      exact h3 _ _ (hx i) (hy i) hi
  calc cft_t y = cft_t (fun i => if i ∈ h.toFinset then -x i else x i) := congrArg cft_t hy'
    _ = (-1 : ZMod 3) ^ h.toFinset.card • cft_t x := cft_t_flip x _
    _ = (-1 : ZMod 3) ^ {i | x i ≠ y i}.ncard • cft_t x := by
        rw [Set.ncard_eq_toFinset_card _ h]

open scoped Classical in
/-- 隔离函数 f_x：v ∈ X 且 v E₀ x 时为 (-1)^{|{i : x_i ≠ v_i}|}，否则为 0 -/
noncomputable def cft_f (x v : cft_Seq) : ZMod 3 :=
  if (∀ i, v i ≠ 0) ∧ cft_E0 x v then (-1) ^ {i | x i ≠ v i}.ncard else 0

theorem cft_f_of {x v : cft_Seq} (h : (∀ i, v i ≠ 0) ∧ cft_E0 x v) :
    cft_f x v = (-1) ^ {i | x i ≠ v i}.ncard := by
  rw [cft_f, if_pos h]

theorem cft_f_eq_zero_of_not {x v : cft_Seq} (h : ¬((∀ i, v i ≠ 0) ∧ cft_E0 x v)) :
    cft_f x v = 0 := by
  rw [cft_f, if_neg h]

/-- f_x 坐标wise线性：固定其余坐标，第 i 坐标的函数为 a ↦ k·a。
原文论证：其余坐标有零或无穷多处与 x 不同则恒为零；
否则为固定标量乘 a/x_i（含 a = 0）。 -/
theorem cft_f_update (x : cft_Seq) (hx : ∀ i, x i ≠ 0) (v : cft_Seq) (i : ℕ) :
    ∃ k : ZMod 3, ∀ a, cft_f x (Function.update v i a) = k * a := by
  by_cases hbad : (∃ j, j ≠ i ∧ v j = 0) ∨ {j | j ≠ i ∧ x j ≠ v j}.Infinite
  · refine ⟨0, fun a => ?_⟩
    rw [zero_mul]
    apply cft_f_eq_zero_of_not
    rintro ⟨h0, hfin⟩
    cases hbad with
    | inl hbad =>
      obtain ⟨j, hj, hvj⟩ := hbad
      exact h0 j (by rw [Function.update_of_ne hj]; exact hvj)
    | inr hinf =>
      apply hinf
      apply Set.Finite.subset hfin
      intro j hj
      simp only [Set.mem_ofPred_eq] at hj ⊢
      rw [Function.update_of_ne hj.1]; exact hj.2
  · push_neg at hbad
    obtain ⟨hv0, hD⟩ := hbad
    refine ⟨(-1) ^ {j | j ≠ i ∧ x j ≠ v j}.ncard * (x i)⁻¹, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      rw [mul_zero]
      apply cft_f_eq_zero_of_not
      rintro ⟨h0, -⟩
      exact h0 i (Function.update_self i 0 v)
    · have hX : ∀ j, Function.update v i a j ≠ 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; rwa [Function.update_self]
        · rw [Function.update_of_ne hj]; exact hv0 j hj
      have hE : cft_E0 x (Function.update v i a) := by
        apply Set.Finite.subset (hD.insert i)
        intro j hj
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          refine ⟨hji, ?_⟩
          rwa [Function.update_of_ne hji] at hj
      rw [cft_f_of ⟨hX, hE⟩]
      by_cases hai : a = x i
      · have hset : {j | x j ≠ Function.update v i a j} = {j | j ≠ i ∧ x j ≠ v j} := by
          ext j
          simp only [Set.mem_ofPred_eq]
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hai]
          · rw [Function.update_of_ne hji]; simp [hji]
        rw [hset, hai, mul_assoc, inv_mul_cancel₀ (hx i), mul_one]
      · have hset : {j | x j ≠ Function.update v i a j}
            = insert i {j | j ≠ i ∧ x j ≠ v j} := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, Ne.symm hai]
          · rw [Function.update_of_ne hji]; simp [hji]
        have hai' : a = -x i := by
          have h3 : ∀ p q : ZMod 3, p ≠ 0 → q ≠ 0 → p ≠ q → p = -q := by decide
          exact h3 a (x i) ha (hx i) hai
        rw [hset, Set.ncard_insert_of_notMem (by simp) hD, pow_succ, hai']
        have hxi : (x i)⁻¹ * x i = 1 := inv_mul_cancel₀ (hx i)
        linear_combination (-1) ^ {j | j ≠ i ∧ x j ≠ v j}.ncard * hxi

/-- 隔离泛函 φ_x：f_x 坐标wise线性，故下降到商 V -/
noncomputable def cft_phi (x : cft_X) : cft_V →ₗ[ZMod 3] ZMod 3 :=
  cft_rel.liftQ (Finsupp.linearCombination _ (cft_f x.1)) (by
    show Submodule.span (ZMod 3) cft_relSet
      ≤ LinearMap.ker (Finsupp.linearCombination (ZMod 3) (cft_f x.1))
    rw [Submodule.span_le]
    intro u hu
    simp only [cft_relSet, Set.mem_union, Set.mem_ofPred_eq] at hu
    cases hu with
    | inl hu =>
      obtain ⟨v, i, a, b, rfl⟩ := hu
      obtain ⟨k, hk⟩ := cft_f_update x.1 x.2 v i
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        one_smul, one_smul, one_smul, hk, hk, hk]
      ring
    | inr hu =>
      obtain ⟨v, i, c, a, rfl⟩ := hu
      obtain ⟨k, hk⟩ := cft_f_update x.1 x.2 v i
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, smul_eq_mul, hk]
      ring)

theorem cft_phi_t (x : cft_X) (v : cft_Seq) : cft_phi x (cft_t v) = cft_f x.1 v := by
  show cft_rel.liftQ (Finsupp.linearCombination (ZMod 3) (cft_f x.1)) _
      (Submodule.Quotient.mk (Finsupp.single v 1)) = cft_f x.1 v
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- φ_x(t_x) = 1 -/
theorem cft_phi_t_self (x : cft_X) : cft_phi x (cft_t x.1) = 1 := by
  rw [cft_phi_t, cft_f_of ⟨x.2, cft_E0_refl x.1⟩]
  simp

/-- 特别地 t_x ≠ 0 -/
theorem cft_t_ne_zero (x : cft_X) : cft_t x.1 ≠ 0 := by
  intro h
  have h1 := cft_phi_t_self x
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- φ_x 在别的 E₀ 类的简单张量上为零 -/
theorem cft_phi_t_eq_zero {x : cft_X} {v : cft_Seq} (h : ¬cft_E0 x.1 v) :
    cft_phi x (cft_t v) = 0 := by
  rw [cft_phi_t]
  exact cft_f_eq_zero_of_not (fun hh => h hh.2)

/-- 直线 L_q：span{t_x} 经商提升定义，不选代表元；
公式 (1) 给出 t_y = ±t_x，故 span 与代表元无关 -/
noncomputable def cft_line (q : cft_Q) : Submodule (ZMod 3) cft_V :=
  Quotient.lift (s := cft_setoid) (fun x : cft_X => (ZMod 3 ∙ cft_t x.1 : Submodule (ZMod 3) cft_V)) (by
    intro x y hxy
    have hE : cft_E0 x.1 y.1 := hxy
    show ZMod 3 ∙ cft_t x.1 = ZMod 3 ∙ cft_t y.1
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · rw [cft_t_eq_pow_neg y.2 x.2 (cft_E0_symm hE)]
      exact Submodule.smul_mem (ZMod 3 ∙ cft_t y.1)
        ((-1 : ZMod 3) ^ {i | y.1 i ≠ x.1 i}.ncard)
        (Submodule.mem_span_singleton_self (R := ZMod 3) (cft_t y.1))
    · rw [cft_t_eq_pow_neg x.2 y.2 hE]
      exact Submodule.smul_mem (ZMod 3 ∙ cft_t x.1)
        ((-1 : ZMod 3) ^ {i | x.1 i ≠ y.1 i}.ncard)
        (Submodule.mem_span_singleton_self (R := ZMod 3) (cft_t x.1))) q

theorem cft_line_mk (x : cft_X) : cft_line (cft_mk x) = ZMod 3 ∙ cft_t x.1 := rfl

/-- 每条直线一维 -/
theorem cft_line_finrank (q : cft_Q) : Module.finrank (ZMod 3) (cft_line q) = 1 := by
  refine Quotient.inductionOn (s := cft_setoid) q (fun x => ?_)
  rw [cft_line_mk]
  exact finrank_span_singleton (cft_t_ne_zero x)

/-- 直线恰为 {0, t_x, -t_x} -/
theorem cft_line_mk_eq (x : cft_X) :
    (cft_line (cft_mk x) : Set cft_V) = {0, cft_t x.1, -cft_t x.1} := by
  rw [cft_line_mk]
  ext w
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have h3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide
    rcases h3 c with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp [neg_smul]⟩

/-- 诸线独立：φ_x 在其余诸线之并上为零、在 L_{[x]} 上非零 -/
theorem cft_line_iSupIndep : iSupIndep cft_line := by
  intro q
  refine Quotient.inductionOn (s := cft_setoid) q (fun x => ?_)
  rw [disjoint_iff_inf_le]
  intro w hw
  rw [Submodule.mem_inf] at hw
  obtain ⟨hw1, hw2⟩ := hw
  rw [cft_line_mk, Submodule.mem_span_singleton] at hw1
  obtain ⟨c, rfl⟩ := hw1
  have hker : (⨆ r, ⨆ _ : r ≠ cft_mk x, cft_line r) ≤ LinearMap.ker (cft_phi x) := by
    apply iSup_le
    intro r
    apply iSup_le
    intro hr
    revert hr
    refine Quotient.inductionOn (s := cft_setoid) r (fun y hr => ?_)
    rw [cft_line_mk, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    apply cft_phi_t_eq_zero
    intro hE0
    exact hr ((Quotient.eq (r := cft_setoid)).mpr (cft_E0_symm hE0))
  have h0 : cft_phi x (c • cft_t x.1) = 0 := hker hw2
  rw [map_smul, cft_phi_t_self, smul_eq_mul, mul_one] at h0
  simp [h0]

/-- 诸线张成 V：V 由简单张量生成，有零坐标者为零，
其余 t_v 落在自己的线上 -/
theorem cft_line_iSup_eq_top : ⨆ q, cft_line q = ⊤ := by
  rw [eq_top_iff]
  intro w hw
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective cft_rel w
  clear hw
  induction u using Finsupp.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | single_add v a u _ _ ih =>
    have hsingle : cft_rel.mkQ (Finsupp.single v a) = a • cft_t v := by
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single], map_smul]
      rfl
    rw [map_add, hsingle]
    apply Submodule.add_mem _ _ ih
    by_cases h0 : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [cft_t_eq_zero_of hi, smul_zero]
      exact Submodule.zero_mem _
    · push_neg at h0
      apply Submodule.smul_mem
      apply le_iSup cft_line (cft_mk ⟨v, h0⟩)
      rw [cft_line_mk]
      exact Submodule.mem_span_singleton_self (R := ZMod 3) _

/-- 原文 (2)：V = ⨁_{q ∈ Q} L_q，诸线独立且张成全空间 -/
theorem cft_line_decomp : iSupIndep cft_line ∧ ⨆ q, cft_line q = ⊤ :=
  ⟨cft_line_iSupIndep, cft_line_iSup_eq_top⟩

end Cft
