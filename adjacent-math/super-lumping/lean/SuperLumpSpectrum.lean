module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Finset.Slice
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

@[expose] public section
open Matrix Finset MeasureTheory
open scoped BigOperators
namespace SuperLumpSpectrum
universe u v w
variable {A : Type u} [Fintype A] [DecidableEq A]
variable {J : Type v} [Fintype J] [DecidableEq J]
variable {Ω : Type w} [MeasurableSpace Ω]

/-- 在函数空间上用常数 1 及非基点的指示函数作基。 -/
def sl_B : Matrix (Option A) (Option A) ℝ := fun x y => match y with
  | none => 1
  | some a => if x = some a then 1 else 0

def sl_D : Matrix (Option A) (Option A) ℝ := fun x y => match x,y with
  | none,none => 1
  | none,some _ => 0
  | some _,none => -1
  | some a,some b => if a=b then 1 else 0

theorem sl_BD : (sl_B (A:=A)) * sl_D = 1 := by
  ext x y
  cases x <;> cases y <;> simp [sl_B,sl_D,Matrix.mul_apply,Fintype.sum_option,Matrix.one_apply]

theorem sl_DB : (sl_D (A:=A)) * sl_B = 1 := by
  ext x y
  cases x <;> cases y <;> simp [sl_B,sl_D,Matrix.mul_apply,Fintype.sum_option,Matrix.one_apply]

def sl_stoch (M : Matrix (Option A) (Option A) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j,M i j = 1

/-- 商去常数方向的实际矩阵以及同一基下的完整矩阵。 -/
def sl_A (M : Matrix (Option A) (Option A) ℝ) : Matrix A A ℝ :=
  fun a b => M (some a) (some b) - M none (some b)

def sl_C (M : Matrix (Option A) (Option A) ℝ) : Matrix (Option A) (Option A) ℝ :=
  fun x y => match x,y with
    | none,none => 1
    | some _,none => 0
    | none,some b => M none (some b)
    | some a,some b => sl_A M a b

theorem sl_change {M : Matrix (Option A) (Option A) ℝ} (h : sl_stoch M) :
    M * sl_B = sl_B * sl_C M := by
  ext x y; cases y with
  | none =>
    have hh := h.2 x
    cases x <;> simp [sl_B,sl_C,Matrix.mul_apply,Fintype.sum_option] at hh ⊢ <;> linarith
  | some b =>
    cases x <;> simp [sl_B,sl_C,sl_A,Matrix.mul_apply,Fintype.sum_option]

/-- 真正张量幂的矩阵元，以词为坐标。 -/
def sl_tensor (J : Type v) [Fintype J] (M : Matrix A A ℝ) : Matrix (J → A) (J → A) ℝ :=
  fun x y => ∏ i,M (x i) (y i)

omit [DecidableEq A] in
theorem sl_tensor_mul (M N : Matrix A A ℝ) :
    sl_tensor J (M*N) = sl_tensor J M * sl_tensor J N := by
  ext x y
  simp only [sl_tensor,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i a => M (x i) a * N a (y i))

omit [Fintype A] [DecidableEq J] in
theorem sl_tensor_one : sl_tensor J (1 : Matrix A A ℝ) = 1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [sl_tensor]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply,ite_eq_right h]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

noncomputable abbrev sl_mix (J : Type v) [Fintype J] (μ : Measure Ω) (M : Ω → Matrix A A ℝ) :
    Matrix (J → A) (J → A) ℝ :=
  fun x y => ∫ w, sl_tensor J (M w) x y ∂μ

omit [DecidableEq A] in
/-- 行随机性给每个矩阵元和商矩阵元统一的绝对值界。 -/
theorem sl_M_bound {M : Matrix (Option A) (Option A) ℝ} (h : sl_stoch M) (i j : Option A) :
    |M i j| ≤ 1 := by
  rw [abs_of_nonneg (h.1 _ _),← h.2 i]
  exact single_le_sum (fun j _ => h.1 i j) (mem_univ j)

omit [DecidableEq A] in
theorem sl_C_bound {M : Matrix (Option A) (Option A) ℝ} (h : sl_stoch M) (i j : Option A) :
    |sl_C M i j| ≤ 1 := by
  cases i <;> cases j <;> simp only [sl_C,sl_A,abs_one,abs_zero]
  · exact le_rfl
  · exact sl_M_bound h _ _
  · norm_num
  · rename_i a b
    have hi := abs_le.mp (sl_M_bound h (some a) (some b))
    have hj := abs_le.mp (sl_M_bound h none (some b))
    apply abs_le.mpr
    constructor <;> linarith [h.1 (some a) (some b),h.1 none (some b)]

omit [Fintype A] [DecidableEq A] in
theorem sl_C_meas {M : Ω → Matrix (Option A) (Option A) ℝ}
    (h : ∀ i j, Measurable fun w => M w i j) (i j : Option A) :
    Measurable (fun w => sl_C (M w) i j) := by
  cases i <;> cases j
  · exact measurable_const
  · exact h _ _
  · exact measurable_const
  · exact (h _ _).sub (h _ _)

omit [Fintype A] [DecidableEq A] [DecidableEq J] in
theorem sl_tensor_int {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix A A ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j)
    (hb : ∀ w i j, |M w i j| ≤ 1) (x y : J → A) :
    Integrable (fun w => sl_tensor J (M w) x y) μ := by
  refine Integrable.of_bound (by unfold sl_tensor; exact (Finset.measurable_prod _ (fun i _ => hm (x i) (y i))).aestronglyMeasurable) 1 ?_
  filter_upwards with w
  simp only [sl_tensor,Real.norm_eq_abs,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hb w _ _)

/-- 换基和真正的 Bochner 平均可交换，不假定有限支撑混合。 -/
theorem sl_mix_change {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix (Option A) (Option A) ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j) (hs : ∀ w, sl_stoch (M w)) :
    sl_mix J μ M * sl_tensor J sl_B = sl_tensor J sl_B * sl_mix J μ (fun w => sl_C (M w)) := by
  ext x y
  have hI := sl_tensor_int (J:=J) (μ:=μ) hm (fun w => sl_M_bound (hs w))
  have hCI := sl_tensor_int (J:=J) (μ:=μ) (sl_C_meas hm) (fun w => sl_C_bound (hs w))
  calc
    _ = ∫ w, ((sl_tensor J (M w) * sl_tensor J (sl_B (A:=A))) : Matrix (J → Option A) (J → Option A) ℝ) x y ∂μ := by
      simp only [Matrix.mul_apply,sl_mix,← integral_mul_const]
      rw [integral_finsetSum _ (fun a _ => (hI x a).mul_const _)]
    _ = ∫ w, ((sl_tensor J (sl_B (A:=A)) * sl_tensor J (sl_C (M w))) : Matrix (J → Option A) (J → Option A) ℝ) x y ∂μ := by
      congr 1; funext w; rw [← sl_tensor_mul,sl_change (hs w),sl_tensor_mul]
    _ = _ := by
      simp only [Matrix.mul_apply,sl_mix,← integral_const_mul]
      rw [integral_finsetSum _ (fun a _ => (hCI a y).const_mul _)]

theorem sl_charpoly_change {μ : Measure Ω} [IsFiniteMeasure μ] {M : Ω → Matrix (Option A) (Option A) ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j) (hs : ∀ w, sl_stoch (M w)) :
    (sl_mix J μ M).charpoly = (sl_mix J μ (fun w => sl_C (M w))).charpoly := by
  let B := sl_tensor J (sl_B (A:=A))
  let D := sl_tensor J (sl_D (A:=A))
  have hBD : B*D = 1 := by rw [← sl_tensor_mul,sl_BD,sl_tensor_one]
  have hDB : D*B = 1 := by rw [← sl_tensor_mul,sl_DB,sl_tensor_one]
  calc
    _ = (sl_mix J μ M * B * D).charpoly := by rw [mul_assoc,hBD,mul_one]
    _ = (B * sl_mix J μ (fun w => sl_C (M w)) * D).charpoly := by rw [sl_mix_change hm hs]
    _ = _ := by rw [Matrix.charpoly_mul_comm,← mul_assoc,hDB,one_mul]


/-- 支撑集合即张量中非恒定因子的位置。 -/
def sl_support (x : J → Option A) : Finset J := univ.filter (fun i => x i ≠ none)

omit [Fintype A] [DecidableEq A] [DecidableEq J] in
theorem sl_mem_support (x : J → Option A) (i : J) : i ∈ sl_support x ↔ x i ≠ none := by
  simp [sl_support]

noncomputable abbrev sl_block (x : J → Option A) : LinearExtension (Finset J) :=
  toLinearExtension (sl_support x)

omit [Fintype A] [DecidableEq A] [DecidableEq J] in
theorem sl_triangular {μ : Measure Ω} (M : Ω → Matrix (Option A) (Option A) ℝ) :
    (sl_mix J μ (fun w => sl_C (M w))).BlockTriangular (sl_block (A:=A)) := by
  intro x y h
  have hn : ¬ sl_support x ⊆ sl_support y := fun hle =>
    (not_le_of_gt h) (toLinearExtension.monotone hle)
  obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hn
  have hx := (sl_mem_support x i).mp hi
  have hy : y i = none := by by_contra h'; exact hj ((sl_mem_support y i).mpr h')
  change (∫ w, sl_tensor J (sl_C (M w)) x y ∂μ) = 0
  rw [← integral_zero]
  apply integral_congr_ae
  filter_upwards with w
  apply Finset.prod_eq_zero (mem_univ i)
  cases e : x i with
  | none => exact False.elim (hx e)
  | some a => simp [sl_C,hy]

def sl_word (S : Finset J) (x : S → A) : J → Option A :=
  fun i => if h : i ∈ S then some (x ⟨i,h⟩) else none

omit [Fintype A] [DecidableEq A] in
theorem sl_support_word (S : Finset J) (x : S → A) : sl_support (sl_word S x) = S := by
  ext i; rw [sl_mem_support]
  by_cases hi : i∈S <;> simp [sl_word,hi]

/-- 固定支撑的基向量与该支撑上商字母的所有词一一对应。 -/
noncomputable def sl_equiv (S : Finset J) : (S → A) ≃ {x : J → Option A // sl_block x = toLinearExtension S} where
  toFun x := ⟨sl_word S x,sl_support_word S x⟩
  invFun x i := (x.1 i).get (by
    have h : sl_support x.1 = S := x.2
    exact Option.ne_none_iff_isSome.mp ((sl_mem_support x.1 i).mp (h.symm ▸ i.2)))
  left_inv x := by ext i; simp [sl_word,i.2]
  right_inv x := by
    apply Subtype.ext
    funext i
    have h : sl_support x.1 = S := x.2
    by_cases hi : i∈S
    · simp [sl_word,hi]
    · have hn : x.1 i = none := by
        by_contra hn; exact hi (h ▸ (sl_mem_support x.1 i).mpr hn)
      simp [sl_word,hi,hn]

omit [Fintype A] [DecidableEq A] in
theorem sl_block_tensor (M : Matrix (Option A) (Option A) ℝ) (S : Finset J) (x y : S → A) :
    sl_tensor J (sl_C M) (sl_word S x) (sl_word S y) = sl_tensor S (sl_A M) x y := by
  calc
    _ = ∏ i ∈ S, sl_C M (sl_word S x i) (sl_word S y i) := by
      symm; apply Finset.prod_subset (subset_univ _)
      intro i _ hi; simp [sl_word,hi,sl_C]
    _ = _ := by
      rw [← Finset.prod_attach]
      simp [sl_tensor,sl_word,sl_C]

theorem sl_block_charpoly {μ : Measure Ω} (M : Ω → Matrix (Option A) (Option A) ℝ) (S : Finset J) :
    ((sl_mix J μ (fun w => sl_C (M w))).toSquareBlock sl_block (toLinearExtension S)).charpoly =
      (sl_mix S μ (fun w => sl_A (M w))).charpoly := by
  classical
  let e := (sl_equiv (A:=A) S).symm
  have h : Matrix.reindex e e ((sl_mix J μ (fun w => sl_C (M w))).toSquareBlock sl_block (toLinearExtension S)) =
      sl_mix S μ (fun w => sl_A (M w)) := by
    ext x y
    change (∫ w, sl_tensor J (sl_C (M w)) (sl_word S x) (sl_word S y) ∂μ) =
      ∫ w, sl_tensor S (sl_A (M w)) x y ∂μ
    congr 1; funext w; exact sl_block_tensor (M w) S x y
  rw [← Matrix.charpoly_reindex e,h]

/-- 完整链的支撑块谱乘积，不依赖可逆性。 -/
theorem sl_full_support [Nonempty A] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : Ω → Matrix (Option A) (Option A) ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j) (hs : ∀ w, sl_stoch (M w)) :
    (sl_mix J μ M).charpoly = ∏ S : Finset J, (sl_mix S μ (fun w => sl_A (M w))).charpoly := by
  classical
  let _ : Fintype (LinearExtension (Finset J)) := inferInstanceAs (Fintype (Finset J))
  have hsurj : Function.Surjective (sl_block (J:=J) (A:=A)) := by
    intro S
    change Finset J at S
    obtain ⟨a⟩ : Nonempty A := inferInstance
    exact ⟨sl_word S (fun _ => a),sl_support_word S _⟩
  have himg : image (sl_block (J:=J) (A:=A)) univ = univ := image_univ_of_surjective hsurj
  rw [sl_charpoly_change hm hs,(sl_triangular M).charpoly,himg]
  exact Fintype.prod_equiv (Equiv.refl (Finset J)) _ _ (fun S => sl_block_charpoly M S)


/-- 对任意有限坐标重编号，混合张量矩阵的特征多项式不变。 -/
theorem sl_relabel {L : Type v} [Fintype L] [DecidableEq L] (e : J ≃ L)
    (μ : Measure Ω) (M : Ω → Matrix A A ℝ) :
    (sl_mix J μ M).charpoly = (sl_mix L μ M).charpoly := by
  let e' : (J → A) ≃ (L → A) := Equiv.arrowCongr e (Equiv.refl A)
  have h : reindex e' e' (sl_mix J μ M) = sl_mix L μ M := by
    ext x y
    change (∫ w, ∏ j : J, M w (x (e j)) (y (e j)) ∂μ) =
      ∫ w, ∏ j : L, M w (x j) (y j) ∂μ
    congr 1; funext w
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [← Matrix.charpoly_reindex e',h]

/-- 原纸稿式：第 j 个商张量块重复 C(n,j) 次，故计数的是代数重数。 -/
theorem sl_full_spectrum [Nonempty A] (n : ℕ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : Ω → Matrix (Option A) (Option A) ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j) (hs : ∀ w, sl_stoch (M w)) :
    (sl_mix (Fin n) μ M).charpoly =
      ∏ j : Fin (n+1), (sl_mix (Fin j.1) μ (fun w => sl_A (M w))).charpoly ^ n.choose j.1 := by
  classical
  rw [sl_full_support hm hs]
  let g (S : Finset (Fin n)) : Fin (n+1) := ⟨S.card,Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩
  let f (j : Fin (n+1)) := (sl_mix (Fin j.1) μ (fun w => sl_A (M w))).charpoly
  calc
    _ = ∏ S : Finset (Fin n), f (g S) := by
      apply Finset.prod_congr rfl; intro S _
      have e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (by simp))
      exact sl_relabel e μ _
    _ = ∏ j : Fin (n+1), ∏ _ : {S // g S = j}, f j := (Fintype.prod_fiberwise' g f).symm
    _ = _ := by
      apply Finset.prod_congr rfl; intro j _
      have hj : Fintype.card {S // g S = j} = n.choose j.1 := by
        calc
          _ = (univ.powersetCard j.1 : Finset (Finset (Fin n))).card :=
            Fintype.card_of_subtype (p:=fun S => g S=j) _ (by intro S; simp [g,Fin.ext_iff])
          _ = _ := by rw [card_powersetCard,card_univ,Fintype.card_fin]
      simp [hj,f]


omit [DecidableEq A] in
/-- 概率混合得到行随机转移矩阵，并且零阶块为常数特征值 1。 -/
theorem sl_mix_stochastic {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Option A) (Option A) ℝ}
    (hm : ∀ i j, Measurable fun w => M w i j) (hs : ∀ w, sl_stoch (M w)) :
    (∀ x y : J → Option A, 0 ≤ sl_mix J μ M x y) ∧
      (∀ x : J → Option A, ∑ y, sl_mix J μ M x y=1) := by
  refine ⟨fun x y => integral_nonneg (fun w => Finset.prod_nonneg (fun i _ => (hs w).1 _ _)),?_⟩
  intro x
  simp only [sl_mix]
  rw [← integral_finsetSum _ (fun y _ => sl_tensor_int hm (fun w => sl_M_bound (hs w)) x y)]
  have h : (fun w => ∑ y : J → Option A, sl_tensor J (M w) x y) = fun _ => (1:ℝ) := by
    funext w
    change (∑ y : J → Option A, ∏ i, M w (x i) (y i)) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hs w).2 _
  rw [h]
  simp

omit [Fintype A] in
theorem sl_degree_zero {μ : Measure Ω} [IsProbabilityMeasure μ] (M : Ω → Matrix A A ℝ) :
    sl_mix (Fin 0) μ M = 1 := by
  ext x y
  have e : x = y := Subsingleton.elim _ _
  subst y
  simp [sl_mix,sl_tensor]

end SuperLumpSpectrum
