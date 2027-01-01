/-
形式化范围（本文件）：附录「任意有限域」全文 + 主文 §4 所需的一般 Baire 引理。
一般域 F 上重做主文 §1：V 为自由 F-空间（生成元序列 v ∈ F^ω）模坐标wise
多线性关系；X = (Fˣ)^ω，E₀ 终究相等，Q = X/E₀，直线 L_q 一维，
V = ⨁ L_q（隔离泛函 φ_x，公式 (1) t_y = (∏ 比值) • t_x）。
附录构造：行编码、层级 ν、伴随单射 d_r（标记行 + r 重重复数据行）、
深度（父链终止）、偶深度分块、Vandermonde 基 B_q，组装为 V 的基；
以及 m ≥ 2 时简单张量基的 Baire 类障碍。
分块组装经坐标同构 V ≃ (Q →₀ F)（取代表元仅用于验证，B 本身的定义
不选代表元；Lean 含选择公理，只形式化论证本身，与原文 ZF 无选择性
声明的区别同 §1 文件头所述）。
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Tactic

namespace Gf

variable {F : Type*} [Field F]

/-- 序列集 F^ω -/
abbrev gf_Seq (F : Type*) : Type _ := ℕ → F

/-- 坐标wise多线性关系集 -/
def gf_relSet (F : Type*) [Field F] : Set (gf_Seq F →₀ F) :=
  {u | ∃ v i a b, u = Finsupp.single (Function.update v i (a + b)) 1
      - Finsupp.single (Function.update v i a) 1
      - Finsupp.single (Function.update v i b) 1}
  ∪ {u | ∃ v i c a, u = Finsupp.single (Function.update v i (c * a)) 1
      - c • Finsupp.single (Function.update v i a) 1}

/-- 关系子空间 -/
noncomputable def gf_rel (F : Type*) [Field F] : Submodule F (gf_Seq F →₀ F) :=
  Submodule.span F (gf_relSet F)

/-- 代数无限张量积 V_F -/
def gf_V (F : Type*) [Field F] : Type _ := (gf_Seq F →₀ F) ⧸ gf_rel F

noncomputable instance : AddCommGroup (gf_V F) :=
  inferInstanceAs (AddCommGroup ((gf_Seq F →₀ F) ⧸ gf_rel F))

noncomputable instance : Module F (gf_V F) :=
  inferInstanceAs (Module F ((gf_Seq F →₀ F) ⧸ gf_rel F))

/-- 简单张量 t_v -/
noncomputable def gf_t (v : gf_Seq F) : gf_V F := (gf_rel F).mkQ (Finsupp.single v 1)

theorem gf_t_update_add (v : gf_Seq F) (i : ℕ) (a b : F) :
    gf_t (Function.update v i (a + b))
      = gf_t (Function.update v i a) + gf_t (Function.update v i b) := by
  have h : (Finsupp.single (Function.update v i (a + b)) 1
      - Finsupp.single (Function.update v i a) 1
      - Finsupp.single (Function.update v i b) 1) ∈ gf_rel F :=
    Submodule.subset_span (Or.inl ⟨v, i, a, b, rfl⟩)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sub] at h
  have h2 := sub_eq_zero.mp h
  rw [sub_eq_iff_eq_add] at h2
  exact h2.trans (add_comm _ _)

theorem gf_t_update_smul (v : gf_Seq F) (i : ℕ) (c a : F) :
    gf_t (Function.update v i (c * a)) = c • gf_t (Function.update v i a) := by
  have h : (Finsupp.single (Function.update v i (c * a)) 1
      - c • Finsupp.single (Function.update v i a) 1) ∈ gf_rel F :=
    Submodule.subset_span (Or.inr ⟨v, i, c, a, rfl⟩)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul] at h
  exact sub_eq_zero.mp h

/-- 有零坐标的简单张量为零 -/
theorem gf_t_eq_zero_of {v : gf_Seq F} {i : ℕ} (h : v i = 0) : gf_t v = 0 := by
  have hv : v = Function.update v i (0 * v i) := by
    funext j
    simp only [Function.update_apply]
    split_ifs with hj
    · subst hj; simp [h]
    · rfl
  rw [hv, gf_t_update_smul, zero_smul]

/-- 终究相等 E₀ -/
abbrev gf_E0 (x y : gf_Seq F) : Prop := {i | x i ≠ y i}.Finite

theorem gf_E0_refl (x : gf_Seq F) : gf_E0 x x := by simp [gf_E0]

theorem gf_E0_symm {x y : gf_Seq F} (h : gf_E0 x y) : gf_E0 y x := by
  have hs : {i | y i ≠ x i} = {i | x i ≠ y i} := by ext i; simp [ne_comm]
  show {i | y i ≠ x i}.Finite
  rw [hs]; exact h

theorem gf_E0_trans {x y z : gf_Seq F} (hxy : gf_E0 x y) (hyz : gf_E0 y z) :
    gf_E0 x z := by
  apply Set.Finite.subset (hxy.union hyz)
  intro i hi
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hi ⊢
  by_cases h : x i = y i
  · right; rw [← h]; exact hi
  · left; exact h

/-- 非零序列集 X = (Fˣ)^ω -/
abbrev gf_X (F : Type*) [Field F] : Type _ := {x : gf_Seq F // ∀ i, x i ≠ 0}

def gf_setoid (F : Type*) [Field F] : Setoid (gf_X F) where
  r x y := gf_E0 x.1 y.1
  iseqv :=
    { refl := fun x => gf_E0_refl x.1
      symm := fun h => gf_E0_symm h
      trans := fun hxy hyz => gf_E0_trans hxy hyz }

/-- 商集 Q = X/E₀ -/
abbrev gf_Q (F : Type*) [Field F] : Type _ := Quotient (gf_setoid F)

abbrev gf_mk (x : gf_X F) : gf_Q F := Quotient.mk (s := gf_setoid F) x

/-- 公式 (1) 一般形：y 与 x 仅在有限集 s 上可能不同时，
t_y = (∏_{i∈s} y_i/x_i) • t_x（逐坐标标量提取） -/
theorem gf_t_eq_prod {x y : gf_Seq F} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (s : Finset ℕ) (hs : ∀ i ∉ s, y i = x i) :
    gf_t y = (∏ i ∈ s, y i / x i) • gf_t x := by
  induction s using Finset.induction generalizing x with
  | empty =>
    have : y = x := funext fun i => hs i (Finset.notMem_empty i)
    simp [this]
  | insert i s hi ih =>
    set x' := Function.update x i (y i) with hx'
    have hx'0 : ∀ j, x' j ≠ 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [hx', Function.update_self]; exact hy j
      · rw [hx', Function.update_of_ne hj]; exact hx j
    have h1 : gf_t x' = (y i / x i) • gf_t x := by
      have hxi : x' = Function.update x i ((y i / x i) * x i) := by
        rw [hx', div_mul_cancel₀ _ (hx i)]
      rw [hxi, gf_t_update_smul, Function.update_eq_self]
    have h2 : gf_t y = (∏ j ∈ s, y j / x' j) • gf_t x' := by
      apply ih hx'0
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hx', Function.update_self]
      · rw [hx', Function.update_of_ne hji]
        exact hs j (by simp [hj, hji])
    have hprod : (∏ j ∈ s, y j / x' j) = ∏ j ∈ s, y j / x j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [hx', Function.update_of_ne hji]
    rw [h2, hprod, h1, smul_smul, Finset.prod_insert hi, mul_comm]

/-- 公式 (1)：x E₀ y 时 t_y = (∏_{i:x_i≠y_i} y_i/x_i) • t_x -/
theorem gf_t_eq_ratioProd {x y : gf_Seq F} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (h : gf_E0 x y) :
    gf_t y = (∏ i ∈ h.toFinset, y i / x i) • gf_t x := by
  apply gf_t_eq_prod hx hy
  intro i hi
  by_contra hne
  exact hi (by simp [h, Ne.symm hne])

open scoped Classical in
/-- 隔离函数 f_x -/
noncomputable def gf_f (x v : gf_Seq F) : F :=
  if h : (∀ i, v i ≠ 0) ∧ gf_E0 x v then ∏ i ∈ h.2.toFinset, v i / x i else 0

theorem gf_f_of {x v : gf_Seq F} (h : (∀ i, v i ≠ 0) ∧ gf_E0 x v) :
    gf_f x v = ∏ i ∈ h.2.toFinset, v i / x i := dif_pos h

theorem gf_f_eq_zero_of_not {x v : gf_Seq F} (h : ¬((∀ i, v i ≠ 0) ∧ gf_E0 x v)) :
    gf_f x v = 0 := dif_neg h

/-- f_x 坐标wise线性：第 i 坐标的函数为 a ↦ k·a -/
theorem gf_f_update (x : gf_Seq F) (hx : ∀ i, x i ≠ 0) (v : gf_Seq F) (i : ℕ) :
    ∃ k : F, ∀ a, gf_f x (Function.update v i a) = k * a := by
  by_cases hbad : (∃ j, j ≠ i ∧ v j = 0) ∨ {j | j ≠ i ∧ x j ≠ v j}.Infinite
  · refine ⟨0, fun a => ?_⟩
    rw [zero_mul]
    apply gf_f_eq_zero_of_not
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
    refine ⟨(∏ j ∈ hD.toFinset, v j / x j) * (x i)⁻¹, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      rw [mul_zero]
      apply gf_f_eq_zero_of_not
      rintro ⟨h0, -⟩
      exact h0 i (Function.update_self i 0 v)
    · have hX : ∀ j, Function.update v i a j ≠ 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; rwa [Function.update_self]
        · rw [Function.update_of_ne hj]; exact hv0 j hj
      have hE : gf_E0 x (Function.update v i a) := by
        apply Set.Finite.subset (hD.insert i)
        intro j hj
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          refine ⟨hji, ?_⟩
          rwa [Function.update_of_ne hji] at hj
      rw [gf_f_of ⟨hX, hE⟩]
      by_cases hai : a = x i
      · have hset : {j | x j ≠ Function.update v i a j} = {j | j ≠ i ∧ x j ≠ v j} := by
          ext j
          simp only [Set.mem_ofPred_eq]
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hai]
          · rw [Function.update_of_ne hji]; simp [hji]
        have hfin : hE.toFinset = hD.toFinset := by
          ext j
          simp only [Set.Finite.mem_toFinset, hset]
        have hprod : (∏ j ∈ hD.toFinset, Function.update v i a j / x j)
            = ∏ j ∈ hD.toFinset, v j / x j := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := by
            have : j ≠ i ∧ x j ≠ v j := by simpa using hj
            exact this.1
          rw [Function.update_of_ne hji]
        rw [hfin, hprod, hai, mul_assoc, inv_mul_cancel₀ (hx i), mul_one]
      · have hset : {j | x j ≠ Function.update v i a j}
            = insert i {j | j ≠ i ∧ x j ≠ v j} := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, Ne.symm hai]
          · rw [Function.update_of_ne hji]; simp [hji]
        have hfin : hE.toFinset = insert i hD.toFinset := by
          ext j
          simp only [Set.Finite.mem_toFinset, Finset.mem_insert, hset,
            Set.mem_insert_iff]
        have hiD : i ∉ hD.toFinset := by simp
        rw [hfin, Finset.prod_insert hiD, Function.update_self]
        have hprod : (∏ j ∈ hD.toFinset, Function.update v i a j / x j)
            = ∏ j ∈ hD.toFinset, v j / x j := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := by
            have : j ≠ i ∧ x j ≠ v j := by simpa using hj
            exact this.1
          rw [Function.update_of_ne hji]
        rw [hprod]
        field_simp

/-- 隔离泛函 φ_x -/
noncomputable def gf_phi (x : gf_X F) : gf_V F →ₗ[F] F :=
  (gf_rel F).liftQ (Finsupp.linearCombination F (gf_f x.1)) (by
    show Submodule.span F (gf_relSet F)
      ≤ LinearMap.ker (Finsupp.linearCombination F (gf_f x.1))
    rw [Submodule.span_le]
    intro u hu
    simp only [gf_relSet, Set.mem_union, Set.mem_ofPred_eq] at hu
    cases hu with
    | inl hu =>
      obtain ⟨v, i, a, b, rfl⟩ := hu
      obtain ⟨k, hk⟩ := gf_f_update x.1 x.2 v i
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, hk, hk, hk]
      ring
    | inr hu =>
      obtain ⟨v, i, c, a, rfl⟩ := hu
      obtain ⟨k, hk⟩ := gf_f_update x.1 x.2 v i
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, smul_eq_mul, hk]
      ring)

theorem gf_phi_t (x : gf_X F) (v : gf_Seq F) : gf_phi x (gf_t v) = gf_f x.1 v := by
  show (gf_rel F).liftQ (Finsupp.linearCombination F (gf_f x.1)) _
      (Submodule.Quotient.mk (Finsupp.single v 1)) = gf_f x.1 v
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

theorem gf_phi_t_self (x : gf_X F) : gf_phi x (gf_t x.1) = 1 := by
  rw [gf_phi_t, gf_f_of ⟨x.2, gf_E0_refl x.1⟩]
  simp

theorem gf_t_ne_zero (x : gf_X F) : gf_t x.1 ≠ 0 := by
  intro h
  have h1 := gf_phi_t_self x
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem gf_phi_t_eq_zero {x : gf_X F} {v : gf_Seq F} (h : ¬gf_E0 x.1 v) :
    gf_phi x (gf_t v) = 0 := by
  rw [gf_phi_t]
  exact gf_f_eq_zero_of_not (fun hh => h hh.2)

/-- 直线 L_q：span{t_x} 经商提升定义 -/
noncomputable def gf_line (q : gf_Q F) : Submodule F (gf_V F) :=
  Quotient.lift (s := gf_setoid F) (fun x : gf_X F => (F ∙ gf_t x.1 : Submodule F (gf_V F))) (by
    intro x y hxy
    have hE : gf_E0 x.1 y.1 := hxy
    show F ∙ gf_t x.1 = F ∙ gf_t y.1
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · rw [gf_t_eq_ratioProd y.2 x.2 (gf_E0_symm hE)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [gf_t_eq_ratioProd x.2 y.2 hE]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) q

theorem gf_line_mk (x : gf_X F) : gf_line (gf_mk x) = F ∙ gf_t x.1 := rfl

theorem gf_line_finrank (q : gf_Q F) : Module.finrank F (gf_line q) = 1 := by
  refine Quotient.inductionOn (s := gf_setoid F) q (fun x => ?_)
  rw [gf_line_mk]
  exact finrank_span_singleton (gf_t_ne_zero x)

theorem gf_mem_line_mk {x : gf_X F} {u : gf_V F} :
    u ∈ gf_line (gf_mk x) ↔ ∃ c : F, u = c • gf_t x.1 := by
  rw [gf_line_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩

/-- 直线中非零元有简单张量代表：u ∈ L_q, u ≠ 0 ⇒ ∃ x ∈ q, t_x = u -/
theorem gf_exists_rep_of_mem_line {q : gf_Q F} {u : gf_V F}
    (hu : u ∈ gf_line q) (hu0 : u ≠ 0) :
    ∃ x : gf_X F, gf_mk x = q ∧ gf_t x.1 = u := by
  obtain ⟨x0, rfl⟩ := Quotient.exists_rep q
  rw [gf_mem_line_mk] at hu
  obtain ⟨c, rfl⟩ := hu
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hu0
  refine ⟨⟨Function.update x0.1 0 (c * x0.1 0), ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; exact mul_ne_zero hc (x0.2 0)
    · rw [Function.update_of_ne hj]; exact x0.2 j
  · apply Quotient.sound
    show gf_E0 _ x0.1
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro j hj
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
    by_contra hj0
    exact hj (by rw [Function.update_of_ne hj0])
  · show gf_t (Function.update x0.1 0 (c * x0.1 0)) = c • gf_t x0.1
    rw [gf_t_update_smul, Function.update_eq_self]

theorem gf_line_iSupIndep : iSupIndep (gf_line (F := F)) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [disjoint_iff_inf_le]
  intro w hw
  rw [Submodule.mem_inf] at hw
  obtain ⟨hw1, hw2⟩ := hw
  rw [gf_mem_line_mk] at hw1
  obtain ⟨c, rfl⟩ := hw1
  have hker : (⨆ r, ⨆ _ : r ≠ gf_mk x, gf_line r) ≤ LinearMap.ker (gf_phi x) := by
    apply iSup_le
    intro r
    apply iSup_le
    intro hr
    obtain ⟨y, rfl⟩ := Quotient.exists_rep r
    rw [gf_line_mk, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    apply gf_phi_t_eq_zero
    intro hE0
    exact hr ((Quotient.eq (r := gf_setoid F)).mpr (gf_E0_symm hE0))
  have h0 : gf_phi x (c • gf_t x.1) = 0 := hker hw2
  rw [map_smul, gf_phi_t_self, smul_eq_mul, mul_one] at h0
  simp [h0]

theorem gf_line_iSup_eq_top : ⨆ q, gf_line q = (⊤ : Submodule F (gf_V F)) := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (gf_rel F) w
  induction u using Finsupp.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | single_add v a u _ _ ih =>
    have hsingle : (gf_rel F).mkQ (Finsupp.single v a) = a • gf_t v := by
      rw [show Finsupp.single v a = a • Finsupp.single v 1 by
        simp [Finsupp.smul_single], map_smul]
      rfl
    rw [map_add, hsingle]
    apply Submodule.add_mem _ _ (ih Submodule.mem_top)
    by_cases h0 : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [gf_t_eq_zero_of hi, smul_zero]
      exact Submodule.zero_mem _
    · push_neg at h0
      apply Submodule.smul_mem
      apply le_iSup gf_line (gf_mk ⟨v, h0⟩)
      rw [gf_line_mk]
      exact Submodule.mem_span_singleton_self _

/-- 原文 (2) 一般域版：V = ⨁_{q ∈ Q} L_q -/
theorem gf_line_decomp :
    iSupIndep (gf_line (F := F)) ∧ ⨆ q, gf_line q = (⊤ : Submodule F (gf_V F)) :=
  ⟨gf_line_iSupIndep, gf_line_iSup_eq_top⟩

/-- 代表元：Q.out -/
noncomputable abbrev gf_rep (q : gf_Q F) : gf_X F := Quotient.out q

theorem gf_mk_rep (q : gf_Q F) : gf_mk (gf_rep q) = q := Quotient.out_eq' q

/-- 坐标同构 V ≃ (Q →₀ F)，逆映射为 c ↦ Σ c_q • t_{rep q}。
仅用于验证分块基；基集合本身的定义不依赖代表元选取。 -/
noncomputable def gf_coord : gf_V F ≃ₗ[F] (gf_Q F →₀ F) :=
  (LinearEquiv.ofBijective
    (Finsupp.linearCombination F (fun q => gf_t (gf_rep q).1)) (by
    constructor
    · intro l₁ l₂ hl
      ext q
      have hphi : gf_phi (gf_rep q)
          (Finsupp.linearCombination F (fun r => gf_t (gf_rep r).1) l₁) = l₁ q := by
        rw [Finsupp.linearCombination_apply]
        show gf_phi (gf_rep q) (∑ r ∈ l₁.support, l₁ r • gf_t (gf_rep r).1) = l₁ q
        rw [map_sum]
        rw [Finset.sum_eq_single q]
        · rw [map_smul, gf_phi_t_self, smul_eq_mul, mul_one]
        · intro r _ hrq
          rw [map_smul, gf_phi_t_eq_zero, smul_zero]
          intro hE0
          apply hrq
          have : gf_mk (gf_rep r) = gf_mk (gf_rep q) :=
            (Quotient.eq (r := gf_setoid F)).mpr (gf_E0_symm hE0)
          rwa [gf_mk_rep, gf_mk_rep] at this
        · intro hq
          simp [Finsupp.notMem_support_iff.mp hq]
      have hphi2 : gf_phi (gf_rep q)
          (Finsupp.linearCombination F (fun r => gf_t (gf_rep r).1) l₂) = l₂ q := by
        rw [Finsupp.linearCombination_apply]
        show gf_phi (gf_rep q) (∑ r ∈ l₂.support, l₂ r • gf_t (gf_rep r).1) = l₂ q
        rw [map_sum]
        rw [Finset.sum_eq_single q]
        · rw [map_smul, gf_phi_t_self, smul_eq_mul, mul_one]
        · intro r _ hrq
          rw [map_smul, gf_phi_t_eq_zero, smul_zero]
          intro hE0
          apply hrq
          have : gf_mk (gf_rep r) = gf_mk (gf_rep q) :=
            (Quotient.eq (r := gf_setoid F)).mpr (gf_E0_symm hE0)
          rwa [gf_mk_rep, gf_mk_rep] at this
        · intro hq
          simp [Finsupp.notMem_support_iff.mp hq]
      rw [hl] at hphi
      rw [hphi] at hphi2
      exact hphi2
    · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination,
        ← gf_line_iSup_eq_top]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨q, rfl⟩
        apply le_iSup gf_line q
        rw [← gf_mk_rep q, gf_line_mk]
        exact Submodule.mem_span_singleton_self _
      · apply iSup_le
        intro q
        rw [← gf_mk_rep q, gf_line_mk, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨q, rfl⟩)).symm

theorem gf_coord_symm_single (q : gf_Q F) (a : F) :
    gf_coord.symm (Finsupp.single q a) = a • gf_t (gf_rep q).1 := by
  show Finsupp.linearCombination F (fun r => gf_t (gf_rep r).1) (Finsupp.single q a) = _
  rw [Finsupp.linearCombination_single]

/-- 直线中向量坐标为单点支撑 -/
theorem gf_coord_of_mem_line {q : gf_Q F} {u : gf_V F} (hu : u ∈ gf_line q) :
    gf_coord u = Finsupp.single q (gf_coord u q) := by
  have hq' : gf_mk (gf_rep q) = q := gf_mk_rep q
  rw [← hq', gf_mem_line_mk] at hu
  obtain ⟨c, rfl⟩ := hu
  have h1 : gf_coord (c • gf_t (gf_rep q).1) = Finsupp.single q c := by
    apply gf_coord.eq_symm_apply.mp
    rw [gf_coord_symm_single]
  rw [h1]
  simp

theorem gf_coord_apply_eq_zero_of_mem_line {q r : gf_Q F} {u : gf_V F}
    (hu : u ∈ gf_line q) (hr : r ≠ q) : gf_coord u r = 0 := by
  rw [gf_coord_of_mem_line hu]
  simp [Finsupp.single_apply, hr]

theorem gf_coord_apply_ne_zero_of_mem_line {q : gf_Q F} {u : gf_V F}
    (hu : u ∈ gf_line q) (hu0 : u ≠ 0) : gf_coord u q ≠ 0 := by
  intro h
  apply hu0
  apply gf_coord.injective (a₁ := u) (a₂ := 0)
  rw [map_zero, gf_coord_of_mem_line hu, h]
  simp

/-- 分块基引理：指标集按 blockOf 分块，族在每块内支撑、
块内独立且张成块支撑子空间，则全族独立且张成全空间。 -/
theorem gf_block_basis {ι β : Type*} {κ : β → Type*} (blockOf : ι → β)
    (v : (Σ b, κ b) → (ι →₀ F))
    (hsupp : ∀ b k, ((v ⟨b, k⟩).support : Set ι) ⊆ blockOf ⁻¹' {b})
    (hli : ∀ b, LinearIndependent F (fun k => v ⟨b, k⟩))
    (hspan : ∀ b, ∀ f : ι →₀ F, (f.support : Set ι) ⊆ blockOf ⁻¹' {b} →
      f ∈ Submodule.span F (Set.range fun k => v ⟨b, k⟩)) :
    LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤ := by
  classical
  constructor
  · rw [linearIndependent_iff]
    intro l hl
    ext ⟨b, k⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    -- 限制到 b 块的系数
    have hfin : {k | l ⟨b, k⟩ ≠ 0}.Finite := by
      apply Set.Finite.subset
        (Set.Finite.preimage (f := fun k => (⟨b, k⟩ : Σ b, κ b))
          (fun a₁ a₂ h => by simpa using h) l.support.finite_toSet)
      intro k hk
      simp only [Set.mem_preimage, Finset.mem_coe]
      exact Finsupp.mem_support_iff.mpr hk
    set lb : κ b →₀ F := Finsupp.ofSupportFinite (fun k => l ⟨b, k⟩) hfin with hlb
    have hlb_apply : ∀ k, lb k = l ⟨b, k⟩ := fun k => rfl
    have hcomb : Finsupp.linearCombination F (fun k => v ⟨b, k⟩) lb = 0 := by
      ext i
      have htot : (Finsupp.linearCombination F v l) i = 0 := by
        rw [hl]; simp
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_apply] at htot ⊢
      have hvanish : ∀ (b' : β) (k' : κ b'), blockOf i ≠ b' → v ⟨b', k'⟩ i = 0 := by
        intro b' k' hb'
        by_contra hne
        have hmem : i ∈ ((v ⟨b', k'⟩).support : Set ι) :=
          Finsupp.mem_support_iff.mpr hne
        have := hsupp b' k' hmem
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
        exact hb' this
      by_cases hi : blockOf i = b
      · rw [← htot]
        rw [Finsupp.sum, Finsupp.sum]
        symm
        rw [← Finset.sum_subset (s₁ := l.support.filter (fun a => a.1 = b))
          (Finset.filter_subset _ _)]
        · -- filter 和 = lb 和（k ↦ ⟨b,k⟩ 双射）
          apply Finset.sum_bij (fun k _ => (⟨b, k⟩ : Σ b, κ b))
          · intro k hk
            simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hk ⊢
            exact ⟨Finsupp.mem_support_iff.mpr (by
              rw [← hlb_apply k]; exact hk), rfl⟩
          · intro k₁ _ k₂ _ h
            simpa using h
          · intro a ha
            simp only [Finset.mem_filter, Finsupp.mem_support_iff] at ha
            obtain ⟨b', k'⟩ := a
            have hb' : b' = b := ha.2
            subst hb'
            exact ⟨k', by
              simp only [Finsupp.mem_support_iff, hlb_apply]
              exact ha.1, rfl⟩
          · intro k _
            rw [hlb_apply]
            rfl
        · intro a has haf
          simp only [Finset.mem_filter, not_and] at haf
          have hab : a.1 ≠ b := haf has
          obtain ⟨b', k'⟩ := a
          simp only [] at hab
          rw [Finsupp.smul_apply, smul_eq_mul,
            hvanish b' k' (by rw [hi]; exact Ne.symm hab), mul_zero]
      · apply Finsupp.sum_eq_zero
        intro k _
        rw [Finsupp.smul_apply, smul_eq_mul, hvanish b k hi, mul_zero]
    have := (linearIndependent_iff.mp (hli b)) lb hcomb
    have := Finsupp.ext_iff.mp this k
    simpa [hlb_apply] using this
  · rw [eq_top_iff]
    intro f _
    induction f using Finsupp.induction with
    | zero => exact Submodule.zero_mem _
    | single_add i a f _ _ ih =>
      apply Submodule.add_mem _ _ (ih Submodule.mem_top)
      by_cases ha : a = 0
      · rw [ha, Finsupp.single_zero]
        exact Submodule.zero_mem _
      · have hmem := hspan (blockOf i) (Finsupp.single i a) (by
          intro j hj
          have hj' : j ∈ Finsupp.support (Finsupp.single i a) := hj
          have := Finsupp.support_single_subset hj'
          simp only [Finset.mem_singleton] at this
          subst this
          rfl)
        apply Submodule.span_mono _ hmem
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨blockOf i, k⟩, rfl⟩


section Baire

variable [Fintype F] [DiscreteTopology F]

/-- 坐标wise缩放同胚（ε_i ∈ Fˣ） -/
noncomputable def gf_scaleHomeo (eps : ℕ → Fˣ) : gf_X F ≃ₜ gf_X F where
  toFun x := ⟨fun i => (eps i : F) * x.1 i,
    fun i => mul_ne_zero (Units.ne_zero _) (x.2 i)⟩
  invFun x := ⟨fun i => ((eps i)⁻¹ : F) * x.1 i,
    fun i => mul_ne_zero (Units.ne_zero _) (x.2 i)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    show ((eps i)⁻¹ : F) * ((eps i : F) * x.1 i) = x.1 i
    rw [← mul_assoc]
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    show (eps i : F) * (((eps i)⁻¹ : F) * x.1 i) = x.1 i
    rw [← mul_assoc]
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

theorem gf_scaleHomeo_apply (eps : ℕ → Fˣ) (x : gf_X F) (i : ℕ) :
    (gf_scaleHomeo eps x).1 i = (eps i : F) * x.1 i := rfl

/-- X 是 Baire 空间（同胚于 (Fˣ)^ω） -/
theorem gf_X_baireSpace : BaireSpace (gf_X F) := by
  let e : gf_X F ≃ₜ (ℕ → Fˣ) :=
    { toFun := fun x i => Units.mk0 (x.1 i) (x.2 i)
      invFun := fun u => ⟨fun i => (u i : F), fun i => Units.ne_zero _⟩
      left_inv := fun x => rfl
      right_inv := fun u => by
        funext i
        exact Units.ext rfl
      continuous_toFun := by
        apply continuous_pi
        intro i
        exact continuous_of_discreteTopology.comp
          ((continuous_apply i).comp continuous_subtype_val)
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact continuous_of_discreteTopology.comp (continuous_apply i) }
  exact e.symm.isOpenEmbedding.baireSpace

theorem gf_X_nonempty : Nonempty (gf_X F) :=
  ⟨⟨fun _ => 1, fun _ => one_ne_zero⟩⟩

/-- 基本柱集 [s]，s : Fin n → Fˣ -/
def gf_cyl {n : ℕ} (s : Fin n → Fˣ) : Set (gf_X F) :=
  {x | ∀ i : Fin n, x.1 i = (s i : F)}

/-- 非空开集包含一个柱集 -/
theorem gf_exists_cyl_subset {u : Set (gf_X F)} (hu : IsOpen u) (hne : u.Nonempty) :
    ∃ (n : ℕ) (s : Fin n → Fˣ), gf_cyl s ⊆ u := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hUopen, hU⟩ := isOpen_induced_iff.mp hu
  have hxU : x.1 ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := by rw [hU]; exact hx
    exact this
  obtain ⟨I, t, htI, htU⟩ := isOpen_pi_iff.mp hUopen x.1 hxU
  -- 取 n 大于 I 中所有指标
  obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ I, i < n :=
    ⟨I.sup id + 1, fun i hi => by
      have := Finset.le_sup (f := id) hi
      omega⟩
  refine ⟨n, fun i => Units.mk0 (x.1 i) (x.2 i), ?_⟩
  intro y hy
  have hyU : y.1 ∈ U := by
    apply htU
    intro i _
    by_cases hiI : i ∈ I
    · have hxi : x.1 i ∈ t i := (htI i hiI).2
      have hyi : y.1 i = x.1 i := hy ⟨i, hn i hiI⟩
      rw [hyi]
      exact hxi
    · have : t i = Set.univ := by
        by_contra hne'
        exact hiI (by
          by_contra hiI'
          exact hne' ((isOpen_pi_iff.mp hUopen x.1 hxU).choose_spec.choose_spec.1 i hiI').2)
      rw [this]
      exact Set.mem_univ _
  have : y ∈ Subtype.val ⁻¹' U := hyU
  rwa [hU] at this

/-- Baire 引理：P 在有限比值乘积 1 的坐标变化下不变，
且有 Baire 性质，则 P 稀疏或余稀疏 -/
theorem gf_meagre_or_comeagre {P : Set (gf_X F)}
    (hinv : ∀ x y : gf_X F, gf_E0 x.1 y.1 →
      ∀ h : gf_E0 x.1 y.1, (∏ i ∈ h.toFinset, y.1 i / x.1 i) = 1 → (x ∈ P ↔ y ∈ P))
    (hP : BaireMeasurableSet P) :
    IsMeagre P ∨ IsMeagre Pᶜ := by
  obtain ⟨u, huopen, hu⟩ := hP.residualEq_isOpen
  have hmeagre : IsMeagre (P ∆ u) := hu
  by_cases hu0 : u = ∅
  · left
    apply IsMeagre.mono _ hmeagre
    intro x hx
    simp [hu0, hx, Set.symmDiff]
  · right
    obtain ⟨n, s, hs⟩ := gf_exists_cyl_subset huopen (Set.nonempty_iff_ne_empty.mpr hu0)
    have hcyl : ∀ t : Fin n → Fˣ, IsMeagre (gf_cyl t \ P) := by
      intro t
      -- 缩放因子：前 n 坐标 s→t，第 n 坐标补偿
      set eps : ℕ → Fˣ := fun i =>
        if h : i < n then t ⟨i, h⟩ / s ⟨i, h⟩
        else if i = n then ∏ j : Fin n, s j / t j
        else 1 with heps
      have heps_prod : ∏ i ∈ Finset.range (n + 1), (eps i : F) = 1 := by
        rw [Finset.prod_range_succ]
        have h1 : ∏ i ∈ Finset.range n, (eps i : F)
            = ∏ j : Fin n, (t j : F) / (s j : F) := by
          rw [Finset.prod_range]
          apply Finset.prod_congr rfl
          intro j _
          show (eps j.val : F) = _
          rw [heps]
          simp only [dif_pos j.isLt]
          rw [Units.val_div_eq_div_val]
          rfl
        have h2 : (eps n : F) = ∏ j : Fin n, (s j : F) / (t j : F) := by
          show (eps n : F) = _
          rw [heps]
          simp only [dif_neg (by omega : ¬n < n), if_true]
          rw [Units.val_prod_eq_prod_val]
          apply Finset.prod_congr rfl
          intro j _
          rw [Units.val_div_eq_div_val]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro j _
        field_simp
      have hscale_P : ∀ x : gf_X F, gf_scaleHomeo eps x ∈ P ↔ x ∈ P := by
        intro x
        set y := gf_scaleHomeo eps x with hy
        have hE0 : gf_E0 x.1 y.1 := by
          apply Set.Finite.subset (Finset.range (n + 1)).finite_toSet
          intro i hi
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
          by_contra hni
          push_neg at hni
          apply hi
          show x.1 i = (eps i : F) * x.1 i
          have hepsi : eps i = 1 := by
            rw [heps]
            simp only [dif_neg (by omega : ¬i < n), if_neg (by omega : i ≠ n)]
          rw [hepsi]
          simp
        have hratio : (∏ i ∈ hE0.toFinset, y.1 i / x.1 i) = 1 := by
          have hsub : hE0.toFinset ⊆ Finset.range (n + 1) := by
            intro i hi
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
            by_contra hni
            simp only [Finset.mem_range, not_lt] at hni
            apply hi
            show x.1 i = (eps i : F) * x.1 i
            have hepsi : eps i = 1 := by
              rw [heps]
              simp only [dif_neg (by omega : ¬i < n), if_neg (by omega : i ≠ n)]
            rw [hepsi]
            simp
          rw [← heps_prod]
          apply Finset.prod_subset hsub
          · intro i hi _
            show y.1 i / x.1 i = (eps i : F)
            show ((eps i : F) * x.1 i) / x.1 i = (eps i : F)
            rw [mul_div_cancel_right₀ _ (x.2 i)]
          · intro i _ hi
            have hepsi : eps i = 1 := by
              by_contra hne
              apply hi
              simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              show x.1 i ≠ (eps i : F) * x.1 i
              intro heq
              apply hne
              apply Units.ext
              have : (eps i : F) * x.1 i = 1 * x.1 i := by rw [← heq, one_mul]
              exact mul_right_cancel₀ (x.2 i) this
            rw [hepsi]
            simp
        exact (hinv x y hE0 hE0 hratio).symm
      have hscale_cyl : gf_scaleHomeo eps '' gf_cyl s = gf_cyl t := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          intro i
          show (eps i.val : F) * x.1 i.val = (t i : F)
          have hepsi : eps i.val = t i / s i := by
            rw [heps]
            simp only [dif_pos i.isLt]
            rfl
          rw [hepsi, hx i]
          simp [Units.val_div_eq_div_val, div_mul_cancel₀]
        · intro hy
          refine ⟨gf_scaleHomeo eps |>.symm y, ?_, by simp⟩
          intro i
          show ((eps i.val)⁻¹ : F) * y.1 i.val = (s i : F)
          have hepsi : eps i.val = t i / s i := by
            rw [heps]
            simp only [dif_pos i.isLt]
            rfl
          rw [hepsi, hy i]
          simp [Units.val_div_eq_div_val, div_mul_cancel₀]
      have hdiff : gf_cyl t \ P
          = (gf_scaleHomeo eps).symm ⁻¹' (gf_cyl s \ P) := by
        ext y
        simp only [Set.mem_diff, Set.mem_preimage]
        constructor
        · rintro ⟨hy, hyP⟩
          constructor
          · have : y ∈ gf_scaleHomeo eps '' gf_cyl s := by
              rw [hscale_cyl]; exact hy
            obtain ⟨x, hx, hxy⟩ := this
            have : (gf_scaleHomeo eps).symm y = x := by
              rw [← hxy]
              simp
            rw [this]
            exact hx
          · intro hmem
            apply hyP
            have := (hscale_P ((gf_scaleHomeo eps).symm y)).mp
            rw [Homeomorph.apply_symm_apply] at this
            exact this hmem
        · rintro ⟨hy, hyP⟩
          constructor
          · have : gf_scaleHomeo eps ((gf_scaleHomeo eps).symm y) ∈ gf_cyl t := by
              rw [← hscale_cyl]
              exact ⟨_, hy, rfl⟩
            rwa [Homeomorph.apply_symm_apply] at this
          · intro hyP'
            apply hyP
            have := (hscale_P ((gf_scaleHomeo eps).symm y)).mpr
            rw [Homeomorph.apply_symm_apply] at this
            exact this hyP'
      rw [hdiff]
      apply IsMeagre.preimage_of_isOpenMap
        (gf_scaleHomeo eps).symm.continuous (gf_scaleHomeo eps).symm.isOpenMap
      apply IsMeagre.mono _ hmeagre
      intro x hx
      simp only [Set.mem_diff] at hx
      have hxu : x ∈ u := hs hx.1
      simp [Set.symmDiff, hxu, hx.2]
    -- Pᶜ 是有限个柱集差的并
    have hcompl : Pᶜ = ⋃ t : Fin n → Fˣ, (gf_cyl t \ P) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_diff]
      constructor
      · intro hx
        exact ⟨fun i => Units.mk0 (x.1 i) (x.2 i), by
          constructor
          · intro i; rfl
          · exact hx⟩
      · rintro ⟨t, -, hx⟩
        exact hx
    rw [hcompl]
    exact isMeagre_iUnion hcyl


/-- 简单张量基在每条线上至少有一个向量（φ_y 论证） -/
theorem gf_exists_basis_mem_line {ι : Type*} (B : Module.Basis ι F (gf_V F))
    (hsimple : ∀ i, ∃ x : gf_X F, B i = gf_t x.1) (y : gf_X F) :
    ∃ i, B i ∈ gf_line (gf_mk y) := by
  by_contra hcon
  push_neg at hcon
  have hphi : ∀ i, gf_phi y (B i) = 0 := by
    intro i
    obtain ⟨x, hx⟩ := hsimple i
    rw [hx, gf_phi_t]
    apply gf_f_eq_zero_of_not
    rintro ⟨-, hE0⟩
    apply hcon i
    rw [hx]
    have : gf_mk x = gf_mk y :=
      (Quotient.eq (r := gf_setoid F)).mpr (gf_E0_symm hE0)
    rw [← this, gf_line_mk]
    exact Submodule.mem_span_singleton_self _
  have h1 : gf_phi y (gf_t y.1) = 1 := gf_phi_t_self y
  rw [← B.sum_repr (gf_t y.1)] at h1
  rw [Finsupp.sum, map_sum] at h1
  simp [hphi] at h1

/-- 简单张量基的 Baire 障碍（附录，m ≥ 2）：
基全由简单张量组成时，P = {x : t_x ∈ 基} 无 Baire 性质 -/
theorem gf_simple_basis_not_baireMeasurable {ι : Type*}
    (B : Module.Basis ι F (gf_V F))
    (hsimple : ∀ i, ∃ x : gf_X F, B i = gf_t x.1)
    (hlam : ∃ lam : Fˣ, lam ≠ 1) :
    ¬BaireMeasurableSet {x : gf_X F | gf_t x.1 ∈ Set.range B} := by
  obtain ⟨lam, hlam⟩ := hlam
  set P : Set (gf_X F) := {x : gf_X F | gf_t x.1 ∈ Set.range B} with hP
  intro hBaire
  have hinv : ∀ x y : gf_X F, gf_E0 x.1 y.1 →
      ∀ h : gf_E0 x.1 y.1, (∏ i ∈ h.toFinset, y.1 i / x.1 i) = 1 → (x ∈ P ↔ y ∈ P) := by
    intro x y hE0 h hratio
    have ht : gf_t y.1 = gf_t x.1 := by
      rw [gf_t_eq_ratioProd x.2 y.2 h, hratio, one_smul]
    simp only [hP, Set.mem_setOf_eq, ht]
  -- 缩放映射 g：第 0 坐标乘 λ
  set eps : ℕ → Fˣ := Function.update 1 0 lam with heps
  set g := gf_scaleHomeo eps with hg
  have hg_t_gen : ∀ (mu : Fˣ) (x : gf_X F),
      gf_t (gf_scaleHomeo (Function.update 1 0 mu) x).1 = (mu : F) • gf_t x.1 := by
    intro mu x
    have h := gf_t_eq_prod (x := x.1)
      (y := (gf_scaleHomeo (Function.update 1 0 mu) x).1) x.2
      (gf_scaleHomeo (Function.update 1 0 mu) x).2 {0} (by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      show (gf_scaleHomeo (Function.update 1 0 mu) x).1 i = x.1 i
      show ((Function.update 1 0 mu) i : F) * x.1 i = x.1 i
      have h1 : (Function.update 1 0 mu) i = 1 := by
        rw [Function.update_of_ne hi]
        rfl
      rw [h1]
      simp)
    rw [Finset.prod_singleton] at h
    have hdiv : (gf_scaleHomeo (Function.update 1 0 mu) x).1 0 / x.1 0 = (mu : F) := by
      show (((Function.update 1 0 mu) 0 : Fˣ) : F) * x.1 0 / x.1 0 = (mu : F)
      have h1 : (Function.update 1 0 mu) 0 = mu := Function.update_self 0 mu 1
      rw [h1, mul_div_cancel_right₀ _ (x.2 0)]
    rw [hdiv] at h
    exact h
  have hg_t : ∀ x : gf_X F, gf_t (g x).1 = (lam : F) • gf_t x.1 :=
    fun x => hg_t_gen lam x
  have hdisj : Disjoint P (g '' P) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := hy
    obtain ⟨i, hi⟩ := hx
    have hne_ij : i ≠ j := by
      intro hij
      subst hij
      rw [← hi, hg_t] at hj
      have ht0 : gf_t x.1 ≠ 0 := gf_t_ne_zero x
      have : (lam : F) • gf_t x.1 = 1 • gf_t x.1 := by
        rw [one_smul]; exact hj.symm
      have hlam1 : (lam : F) = 1 := by
        by_contra hne
        have : ((lam : F) - 1) • gf_t x.1 = 0 := by
          rw [sub_smul, one_smul, ← this, sub_self]
        exact ht0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne))
      exact hlam (Units.ext hlam1)
    -- 线性相关：B j - λ • B i = 0
    have hli := B.linearIndependent
    rw [linearIndependent_iff'] at hli
    have hsum : ∑ k ∈ ({i, j} : Finset ι),
        (Function.update 0 i (-(lam : F)) |>.update j 1) k • B k = 0 := by
      rw [Finset.sum_pair hne_ij]
      simp only [Function.update_self, Function.update_of_ne hne_ij,
        Function.update_of_ne (Ne.symm hne_ij), Pi.zero_apply]
      rw [← hi, ← hj, hg_t]
      simp
    have := hli {i, j} _ hsum j (by simp)
    simp only [Function.update_self] at this
    exact one_ne_zero this
  have hmeagre_image_gen : ∀ (mu : Fˣ) (s : Set (gf_X F)), IsMeagre s →
      IsMeagre (gf_scaleHomeo (Function.update 1 0 mu) '' s) := by
    intro mu s hs
    set g := gf_scaleHomeo (Function.update 1 0 mu) with hg'
    have : g '' s = g.symm ⁻¹' s := by
      ext y
      simp [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨g.symm y, hy, by simp⟩
    rw [this]
    exact IsMeagre.preimage_of_isOpenMap g.symm.continuous g.symm.isOpenMap hs
  have hmeagre_image : ∀ s : Set (gf_X F), IsMeagre s → IsMeagre (g '' s) :=
    fun s hs => hmeagre_image_gen lam s hs
  have huniv : ¬IsMeagre (Set.univ : Set (gf_X F)) := by
    haveI := gf_X_baireSpace (F := F)
    haveI := gf_X_nonempty (F := F)
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
  cases gf_meagre_or_comeagre hinv hBaire with
  | inl hP_meagre =>
    apply huniv
    -- 有限个平移 g_μ''P 覆盖 X，每个稀疏
    have hcover : (Set.univ : Set (gf_X F))
        = ⋃ mu : Fˣ, gf_scaleHomeo (Function.update 1 0 mu) '' P := by
      ext y
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
      obtain ⟨i, hi⟩ := gf_exists_basis_mem_line B hsimple y
      rw [gf_mem_line_mk] at hi
      obtain ⟨c, hc⟩ := hi
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
        exact B.ne_zero i hc
      refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0),
        (gf_scaleHomeo (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y,
        ?_, by simp⟩
      show gf_t ((gf_scaleHomeo
        (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y).1
        ∈ Set.range B
      have hgy := hg_t_gen (Units.mk0 c⁻¹ (inv_ne_zero hc0))
        ((gf_scaleHomeo (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y)
      rw [Homeomorph.apply_symm_apply] at hgy
      have htx : gf_t ((gf_scaleHomeo
          (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y).1
          = c • gf_t y.1 := by
        have : (c⁻¹ : F) • gf_t ((gf_scaleHomeo
            (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y).1
            = gf_t y.1 := hgy.symm
        calc gf_t ((gf_scaleHomeo
              (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y).1
            = c • ((c⁻¹ : F) • gf_t ((gf_scaleHomeo
              (Function.update 1 0 (Units.mk0 c⁻¹ (inv_ne_zero hc0)))).symm y).1) := by
              rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
          _ = c • gf_t y.1 := by rw [this]
      rw [htx, ← hc]
      exact ⟨i, rfl⟩
    rw [hcover]
    exact isMeagre_iUnion (fun mu => hmeagre_image_gen mu P hP_meagre)
  | inr hPc_meagre =>
    apply huniv
    have h1 : IsMeagre (g '' P)ᶜ := by
      have : (g '' P)ᶜ = g '' Pᶜ := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_image]
        constructor
        · intro hy
          exact ⟨g.symm y, fun hmem => hy ⟨g.symm y, hmem, by simp⟩, by simp⟩
        · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
          have : x = x' := g.injective hxx'
          subst this
          exact hx hx'
      rw [this]
      exact hmeagre_image Pᶜ hPc_meagre
    have hunion : (Set.univ : Set (gf_X F)) = Pᶜ ∪ (g '' P)ᶜ := by
      ext y
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hy : y ∈ P
      · right
        intro hmem
        exact Set.disjoint_left.mp hdisj hy hmem
      · left; exact hy
    rw [hunion]
    exact hPc_meagre.union h1

end Baire


end Gf
